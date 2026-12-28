/-
**The apply thread's alarm request, from the server's views** (#89 piece F, 2026-12-24; `srvAlarmRaiseOk`,
`InvAlarmRaise.lean`): `start` has the request path's view, the read side's (for `s.ctx`), the revocation's pools (the
lead-timing reader and the read token `raftRequest` takes, borrowed with the goroutine's tokens) and an id credit, and
`raftRequest`'s spec gives the triple: the request is one the server admits (`reqPropOkM_alarm`: `ACTIVATE` of `NOSPACE`),
and its result is dropped.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvAlarmRaise
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGetProp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.context.LibKeys
public import Proof.context.LibKeysChain
public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvAlarmRaiseOk` from the server's views** (see the file header). -/
theorem srvAlarmRaiseOk_intro (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (mid : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvRevokeBuilt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      srvMemberIDAddr s ↦□ mid ⊢ srvAlarmRaiseOk s := by
  iintro ⟨#Hpkg, #Hreq, #Hrd, #Hrvk, #Hid, #Hmid⟩
  have HT1 : 1 < threadBound GF := threadBound_gt (GF := GF)
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%log₀, #Hlb, -⟩, -, -, -, -, -, -, -,
    -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, #Hcbg⟩⟩
  ihave #Hlib := context.libCtxOk_bgFrom ctx $$ [Hctxp Hcbg]
  · iframe Hctxp Hcbg
  ihave #Hspan := spanCtxOk_bgFrom' ctx $$ [Hctxp Hcbg]
  · iframe Hctxp Hcbg
  ihave #Hst := startTimeOk_of_bgFrom ctx $$ [Hctxp Hcbg]
  · iframe Hctxp Hcbg
  ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk ctx $$ Hlib
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) $$ []
  · iintro !> -; iexact Htk
  iunfold srvAlarmRaiseOk
  iexists GoInterface.ok ctx, mid
  iframe Hctxf Hmid
  iintro !> %p %Φ !> ⟨Hlc, Hirr, HT⟩ HΦ
  imod Hid with Hcred
  imod srvRevokeBuilt_tokBorrow s E HT1 $$ [Hlc HT] with ⟨⟨Hlt, HRD⟩, Hln⟩
  · iframe Hlc HT; iexact Hrvk
  iapply wp_fupd
  wp_apply hRR s E ρ ctx cd tok p (irrAlarm ⟨W32 1, W32 1, mid⟩) (fun _ _ => iprop(True)) iprop(True) log₀ rfl
    (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt HRD Hcred Hirr] as %resp %err ⟨Hlt, HRD, -⟩
  · iframe Hreq Hlt HRD Hcred Hctxi Hlib HtokR Hspan Hst Hirr Hlb
    isplit
    · itrivial
    ihave #Hdz := disarmPropOk_alarm (GF := GF) ρ.kv ⟨W32 1, W32 1, mid⟩ (show (W32 1 : w32) ≠ W32 2 by decide)
    iapply reqPropOkMC_alarm _ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) $$ Hdz
  imod srvRevokeTokLoan_giveBack s E $$ [Hln Hlt HRD] with HT
  · iframe
  imodintro
  iapply HΦ $$ HT

end proof

end EtcdGrove
end Perennial
