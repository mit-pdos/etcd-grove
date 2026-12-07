/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__claimLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a `context.WithTimeout` child of `s.ctx`
(`srvLeadCheckOk`), the deferred `cancel`, the member id, the request's allocation, then `raftRequest`:
the one `sorry`, at that call (blocked on the KV model's claim, ledger 2026-12-06: `apply.rqOk` admits
no `LeasePrimary` request, so `raftRequest`'s spec cannot be applied to it). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__claimLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

set_option maxHeartbeats 2000000 in
theorem EtcdServer.claimLeasePrimary.wp_proof [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG)) :
    EtcdServer.claimLeasePrimary.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr
  wp_start as ⟨#Hq, #Hr, Hltr, HRD, #Hidc, Hlgr⟩
  ihave ⟨%et, %tm, #Het, #Htm⟩ := isServerReqM_cfgTicks _ _ _ _ $$ Hq
  ihave ⟨%id, #Hid⟩ := isServerReqM_memberID _ _ _ _ $$ Hq
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctxi, -⟩⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
  · iframe #
  (try wp_auto)
  wp_apply (hM s id) $$ []
  · iframe #
  (try wp_auto)
  -- `s.raftRequest(ctx, &pb.InternalRaftRequest{LeasePrimary: ...})`: blocked on the KV model's
  -- claim, ledger 2026-12-06
  sorry

end proof

end EtcdGrove
end Perennial
