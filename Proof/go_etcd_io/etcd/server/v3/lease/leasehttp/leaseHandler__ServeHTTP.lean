/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/leaseHandler__ServeHTTP.lean`. Lean-first
(#85, 2026-12-04). Takes the net/http boundary's specs (`MaxBytesReader_spec`, `ReqBodyClose_spec`,
`bodyRead_spec`'s typed errors: #85 R4, pending approval) as callee hypotheses.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Renew
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Lookup
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__TTL
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Keys
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Demoted
public import Spec.time.Duration__Seconds
public import Spec.errors.Is
public import Spec.io.ReadAllScratch
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Perennial.Spec.errors.AsType
public import Perennial.Proof.fmt.Results
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

set_option maxHeartbeats 4000000 in
theorem leasehttp.leaseHandler.ServeHTTP.wp_proof
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hBodyRead : http.bodyRead_spec (GF := GF))
    (hMBR : http.MaxBytesReader_spec (GF := GF))
    (hClose : http.ReqBodyClose_spec (GF := GF))
    (hRA : io.ReadAllScratch.spec (GF := GF) (hG := hG))
    (hAsType : errors.AsType.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hKAq : PbCodecOk (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)))
    (hKAp : PbCodecOk (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)))
    (hRenew : lease.lessor.Renew.spec (GF := GF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := GF) (hG := hG))
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := GF) (hG := hG))
    (hKeys : lease.Lease.Keys.spec (GF := GF) (hG := hG))
    (hDem : lease.Lease.Demoted.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro H a γl h wi r R γk rd Hhost Hpath Hproto
  iintro #Hpkg #Hh #HR Hbody Hw Hhd %hfl Htok
  iunfold leasehttp.leaseHandlerOk at Hh
  icases Hh with ⟨%hv, %lp, #Hhv, %Hl, #Hinv, #Hpool, #Hwc, %Hb⟩
  rw [method_unfold (t := go.GoType.PointerType leaseHandler.ty) (m := go!"ServeHTTP")]
  wp_pures
  ihave #HR0 := HR
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP⟩, -, -, #HB, %Hrdnn⟩
  iStructNamed Hhv
  wp_auto
  wp_apply wp_with_defer as %defer defer
  have Hresp : ∀ st w, st ∈ leasehttp.leaseStatuses → ⊢ (H.proto a).resp R γk st w :=
    fun st w hst => (Hproto R Hpath).2.1 γk st w hst
  have Hrh0 : (H.proto a).rhdr R [] := (Hproto R Hpath).2.2.1
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  wp_if_destruct
  · -- a `POST`: `defer r.Body.Close()`, then the body, read whole through `MaxBytesReader`
    ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave #Heof0 := io.eof_of_init $$ Hio
    iunfold errors.newVar at Heof0
    icases Heof0 with ⟨%xe, #Heof, -⟩
    ihave #Hrok := http.bodyReader_readerOk hBodyRead ri R
      (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) $$ [Heof]
    · unfold http.ioEOF; iexact Heof
    ihave #Hrk := io.readerOkOut_of_readerOk _ _ _ $$ Hrok
    ihave #Hro := io.readerOkOut_mono io.keepOut io.scratchOut _ _ _ io.keepOut_scratchOut $$ Hrk
    wp_apply hMBR (GoInterface.ok wi) ri (http.bodyReader (GoInterface.ok ri) R)
        (fun _ e => http.mbErrTree e) (W64 65536) [] $$ [$Hro $Hbody $Hhd]
      as %lr ⟨%S', %HS'b, #Hlr, HS', #Hback⟩
    · iintro !> %r0 %e0 He; iexact He
    have hbnd : ∀ r', S' r' ⊢ ⌜r'.length < 2 ^ 60⌝ := fun r' =>
      (HS'b r').trans (pure_mono (fun h => by
        have : sint.nat (W64 65536) = 65536 := rfl
        omega))
    wp_apply hRA lr S' (fun _ e => http.mbErrTree e) [] _ hbnd $$ [$HS'] as %sl %err ⟨%ys, Hsl, HS', Hres⟩
    · iframe #
    -- the body's reader and the header map back (`Connection: close` set if the limit was hit)
    ihave ⟨%r', %hs', %Hpre', Hbody, Hhd, %Hhs'⟩ := Hback $$ HS'
    have Hrdy : (H.proto a).rhdr R hs' ∧ http.respHdrsOk hs' := by
      rcases Hhs' with rfl | rfl
      · exact ⟨Hrh0, http.respHdrsOk_nil⟩
      · refine ⟨(Hproto R Hpath).2.2.2.2 _ Hrh0, ?_⟩
        exact http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)
    icases Hres with (⟨%Herr, #HEe⟩ | ⟨%Herr, #HEe⟩)
    · sorry
    · -- the read failed: `413` if a `*MaxBytesError` is in the error's tree, else `400`
      cases err with
      | nil => exact absurd rfl Herr.1
      | ok ei =>
      iunfold http.mbErrTree at HEe
      icases HEe with ⟨%Smb, %HSmb, #Htree⟩
      wp_auto
      wp_apply hAsType Smb (GoInterface.ok ei) (T' := Loc) $$ [] as %emb %found -
      · iframe #; ipureintro; exact HSmb
      wp_if_destruct
      · wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      · wp_apply hError H _ a R γk _ (W64 413) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not a `POST`: `405`
    wp_apply hError H _ a R γk _ (W64 405) $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply Hresp; simp [leasehttp.leaseStatuses]
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists []; iframe; ipureintro; exact ⟨Hrh0, http.respHdrsOk_nil⟩
    iframe Htok
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
