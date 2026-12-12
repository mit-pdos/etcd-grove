/-
**The server's `LeaseRevoke` meets the handler's contract, mode-gated** (the lease-expiry plan's X6,
2026-11-04, `notes/lease-expiry-plan.md`): `lessorRevokeOkM ρ.kv.au s E ρ S` (`LeaseOn.lean`) from the
server's `EtcdServer.LeaseRevoke.spec` (`isServerReqM ρ.kv.au`, with the read view), in a cluster that revokes leases (`srvRevokesLeases`: the revocable
lease mode), at a run's resource `S` lending the request path's readers; `ServerLeaseGrant`'s
`lessorGrantOkLive_of_server` mirrored. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.ReqKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseGrant
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The server's `LeaseRevoke` meets the revoke contract** (`lessorRevokeOkM`) in a cluster that
revokes leases (`srvRevokesLeases`), given the run's resource `S` lending the request path's readers
(`EtcdServer.LeaseRevoke.spec`'s), with the auth store's contract (`srvAuthAt`). The request's
`leaseRevokeReqIs` is the spec's `leaseRevokeReqRO`; the header's answer (`leaseHdrAns`): the
revision reached (`leaseRevokedResp`'s `srvRevLb`), the four id fields
from its `txn.respHdrOwn`; the error one the gRPC layer can take (`srvErrIs_of_applyErrIs`).
Mode-gated: the ungated contract (`raftLessorM`'s conjunct, any lease mode) stays an
undischarged premise of the client results. (Auth-lease S3c, decision D6/C5′, 2026-11-15: at the
environment's auth mode, the server's view `isServerReqM E.authOn` and the contract `lessorRevokeOkM
E.authOn`, the client's update passed through and the result at the request context's token.
No-mode N3 m5a, 2026-12-06: at `ρ.kv.au`, with the read view `isServerReadM ρ.kv.au` for the server
spec's disabled-store premise, `isServerReadM_disabledGate`.) -/
theorem lessorRevokeOk_of_server (hLR : EtcdServer.LeaseRevoke.spec (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvRevokesLeases E ρ) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorRevokeOkM ρ.kv.au s E ρ S := by
  iintro ⟨#Hpkg, #Hq, #Hrd, #Hau, #Hcred, #HS⟩
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hrd
  unfold lessorRevokeOkM
  iintro %ci %tok %cd %r %id %Q %n !> %Φ ⟨HSr, #Hn, #Hctx, #Hrun, #HtokC, #Hreq, Hp⟩ HΦ
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrun
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrun
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrun
  ihave ⟨Hlt, HRD, Hback⟩ := HS $$ HSr
  -- the permit at the server's context form (`hdrBoundM_tok`)
  ihave Hp := leaseRevokePermitM_mono ρ.kv.au ρ.raft ρ.kv _ (hdrBoundM true s E tok) id Q
    (fun hm => hdrBoundM_tok s E tok hm) $$ Hp
  wp_apply (hLR s E ρ ci cd tok r id Q n) $$ [Hlt HRD Hp] as %resp %err ⟨Hlt, HRD, Hans⟩
  · iframe # Hlt HRD
    isplitr
    · ipureintro; exact h
    isplitr
    · iunfold leaseRevokeReqRO
      iunfold leaseRevokeReqIs at Hreq
      iexact Hreq
    iexact Hp
  ihave HSr := Hback $$ [Hlt HRD]
  · iframe Hlt HRD
  iapply HΦ
  iframe HSr
  icases Hans with (⟨%He, Hresp, -, #Hfr, Hres⟩ | ⟨%He, #HaE⟩)
  · obtain ⟨rfl, hnn⟩ := He
    isplitr [Hres]
    rotate_left
    · iright
      isplitl [Hres]
      rotate_left
      · iapply leaseCheckFrom_of_authedFrom $$ Hfr
      cases hon : ρ.kv.au
      · iapply leaseRevokeResT_false s E ρ tok id Q $$ Hres
      · iapply leaseRevokeResT_true s E ρ tok id Q $$ Hres
    iunfold leaseRevokedResp at Hresp
    icases Hresp with ⟨%hh, %rv, #Hh, #Hrv, %Hrv0, #Hlb, Hown, #Hhpb, #Hrpb⟩
    iunfold txn.respHdrOwn at Hown
    icases Hown with ⟨%h', #Hh', %Hnn', %c, %mm, %t, %l, Hc, Hm, Ht, Hl⟩
    icombine Hh Hh' gives %Hhh
    subst Hhh
    iunfold leaseRevokeAns
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, hnn⟩
    iframe Hrpb
    iunfold leaseHdrAns
    iexists hh, rv
    iframe Hh Hrv Hlb Hhpb
    isplitl
    · iunfold hdrW
      isplitr
      · ipureintro; exact Hnn'
      iexists c, mm, t, l
      iframe Hc Hm Ht Hl
    ipureintro; exact Hrv0
  · obtain ⟨rfl, hne⟩ := He
    isplitl
    · iunfold leaseRevokeAns
      iright
      iapply srvErrIs_of_applyErrIs _ hne $$ HaE
    ileft; ipureintro; exact hne

end proof

end v3rpc
end EtcdGrove
end Perennial
