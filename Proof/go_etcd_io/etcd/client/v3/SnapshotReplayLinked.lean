/- The client may replace the physical stream while waiting for the
first frame. A later failure returns to the caller without replay. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotRetryAccessLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotStubLinked
public import Spec.go_etcd_io.etcd.client.v3.waitRetryBackoff
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

/-- A retry keeps the old error for the exhausted branch. Waiting
or replaying can return a different error before any further receive.
Only the replay branch hands out the buffer and the stream field. -/
def retryStep (s : Loc) (replay : IProp GF) (done : GoInterface → IProp GF)
    (again : Bool) (err : GoInterface) : IProp GF :=
  iprop(done err ∗ (if again then
    iprop(replay ∗ retryMu s ∗ (∃ old : GoInterface, s.[serverStreamingRetryingStream,
      go!"ClientStream"] ↦ old) ∗ □ ∀ e : GoInterface, cliOpenErr e -∗ done e)
    else iprop(True)))

theorem serverStreamingRetryingStream.RecvMsg.wp_proofLoop (s c co : Loc)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (m : GoInterface)
    (ready replay : IProp GF) (done : GoInterface → IProp GF)
    (wp_wait : waitRetryBackoff.spec (GF := GF) (hG := hG))
    (wp_GetLogger : Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_zapError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (honce : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ ready }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"receiveMsgAndIndicateRetry")) (Val #m))
      {{ (again : Bool) (err : GoInterface), RET (PairV #again #err);
        levelTok 0 ∗ retryStep s replay done again err }})
    (hreplay : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      levelTok 0 ∗ replay ∗ retryMu s }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"reestablishStreamAndResendBuffer")) (Val #(GoInterface.ok ci)))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ retryMu s ∗
          (retryMu s -∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ st -∗ ready)) ∨
          cliOpenErr err) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
      s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
      s.[serverStreamingRetryingStream, go!"ctx"] ↦□ (GoInterface.ok ci) ∗ ctxOk ci cd ∗
      levelTok 0 ∗ ready }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"RecvMsg")) (Val #m))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗ done err }} := by
  wp_start as ⟨#Hcl, #Hlg, #Ho, #Hco, #Hcf, #Hctx, Hl, Hready⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hco' := Hco
  iunfold retryOptsAt at Hco'
  icases Hco' with ⟨%cov, #Hcov, -⟩
  ihave ⟨-, #Hmax, -, -⟩ := options_fields_ro co cov $$ Hcov
  try wp_auto
  wp_apply honce $$ [$Hpkg $Hl $Hready] as %again %le ⟨Hl, Hstep⟩
  cases again with
  | false =>
    try wp_auto
    iunfold retryStep at Hstep
    icases Hstep with ⟨Hd, -⟩
    iapply HΦ
    iframe Hl Hd
  | true =>
    try wp_auto
    ihave IHL : iprop(∃ (a : w64) (e : GoInterface),
        "attempt" ∷ attempt_ptr ↦ a ∗ "lastErr" ∷ lastErr_ptr ↦ e ∗
        "attemptRetry" ∷ attemptRetry_ptr ↦ true ∗ "Hl" ∷ levelTok 0 ∗
        "Hstep" ∷ retryStep s replay done true e)
        $$ [attempt lastErr attemptRetry Hl Hstep]
    · iexists W64 1, le
      simp only [named]
      iframe
    wp_for IHL
    iunfold retryStep at Hstep
    isimp only [↓reduceIte] at Hstep
    icases Hstep with ⟨Hd, Hr, Hmu, ⟨%old, Hst⟩, #Hfail⟩
    wp_if_destruct
    · wp_apply wp_wait ci cd a co $$ [$Hctx $Hco $Hl] as %werr ⟨Hl, #Hw, -⟩
      cases werr with
      | ok we =>
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hl
        iapply Hfail
        iunfold clientErrOk at Hw
        icases Hw with ⟨%hc, #Hse, #Hcell⟩
        unfold cliOpenErr
        iframe Hse Hcell
        ipureintro; exact ⟨by simp, hc (by simp)⟩
      | nil =>
        try wp_auto
        wp_apply hreplay $$ [$Hpkg $Hl $Hr $Hmu] as %st %err ⟨Hl, Hres⟩
        icases Hres with (⟨%hn, Hmu, Hnext⟩ | #Herr)
        · subst err
          try wp_auto
          wp_apply serverStreamingRetryingStream.setStream.wp_proof s old st $$ [$Hpkg $Hmu $Hst]
            as ⟨Hmu, Hst⟩
          ihave Hready := Hnext $$ Hmu Hst
          try wp_auto
          wp_apply wp_zapError as %f1 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
          isplitr
          · ipureintro; rfl
          iintro %fsl ⟨-, -⟩
          try wp_auto
          wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
          wp_apply wp_Warn lg _ _ $$ []
          · iexact Hlgn
          try wp_auto
          wp_apply honce $$ [$Hpkg $Hl $Hready] as %b %e' ⟨Hl, Hstep⟩
          cases b with
          | false =>
            try wp_auto
            wp_for_post
            iunfold retryStep at Hstep
            icases Hstep with ⟨Hd', -⟩
            iapply HΦ
            iframe Hl Hd'
          | true =>
            try wp_auto
            wp_for_post
            iframe
            simp only [named]
            iexists _, e'
            iframe
        · ihave #He := Herr
          iunfold cliOpenErr at He
          icases He with ⟨%hne, -⟩
          cases err
          case nil => exact absurd rfl hne.1
          try wp_auto
          wp_apply wp_zapError as %f1 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1]
          isplitr
          · ipureintro; rfl
          iintro %fsl ⟨-, -⟩
          try wp_auto
          wp_apply wp_GetLogger c $$ [$Hlg] as %lg #Hlgn
          wp_apply wp_Error lg _ _ $$ []
          · iexact Hlgn
          try wp_auto
          wp_for_post
          iapply HΦ
          iframe Hl
          iapply Hfail $$ Herr
    · iapply HΦ
      iframe Hl Hd

end Perennial.EtcdGrove
