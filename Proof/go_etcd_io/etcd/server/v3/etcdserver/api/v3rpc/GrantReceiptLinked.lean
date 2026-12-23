/- Discharge the grant RPC with the real request, tracing, and id-generator
proofs while retaining the generation-local observation. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseGrant

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt] [HasExt idIssueExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.wp_LeaseGrantAt [HasExt reflectExt] (G : w64 × w64 → w64 → IProp GF) :
    EtcdServer.LeaseGrant.specAt (hG := hG) G :=
  EtcdServer.LeaseGrant.wp_proofAt G idutil.Generator.wp_Next EtcdServer.wp_requireAuthInfoC
    EtcdServer.wp_raftRequest LeaseGrantRequest.wp_GetTTL traceutil.Tracer.wp_Start
    trace.wp_WithAttributes «attribute».wp_Int64

namespace v3rpc
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem lessorGrantOkReceipt_server [HasExt reflectExt] (G : w64 × w64 → w64 → IProp GF)
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ)
    (R : w64 × w64 → Prop) (hR : ∀ m, R m → ρ.rd.kv.lm = .revocable → m.2 = W64 0) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      (□ ∀ m : w64 × w64, ⌜R m⌝ -∗ grantObserve E ρ G m) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      lessorGrantOkGM ρ.kv.au s E ρ S G R :=
  lessorGrantOkReceipt_of_server G (EtcdServer.wp_LeaseGrantAt G) s E ρ γr S h R hR

end v3rpc
end Perennial.EtcdGrove
