/-
**The auth queries' entry contracts, every callee linked** (#102 item 5): `queryEntryOn.specOf` and `queryEntryCall.spec`
(`QueryEntryCall.lean`), for the queries the auth store has a contract for (`auth.AuthQuery.served`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WarnLendLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthApplyLatestTxn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QueryBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QueryAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- The auth applier's five methods over the base chain, linked. -/
theorem server_query_methods [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    apply.authApplierV3.UserGet.querySpec (GF := GF) (hG := hG) ∧
      apply.authApplierV3.UserList.querySpec (GF := GF) (hG := hG) ∧
      apply.authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG) ∧
      apply.authApplierV3.RoleList.querySpec (GF := GF) (hG := hG) ∧
      apply.authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG) :=
  ⟨apply.authApplierV3.UserGet.wp_proofQuery (apply.applierV3backend.UserGet.wp_proofQuery Perennial.EtcdGrove.apply.applierV3backend.wp_newHeader),
    apply.authApplierV3.UserList.wp_proofQuery (apply.applierV3backend.UserList.wp_proofQuery Perennial.EtcdGrove.apply.applierV3backend.wp_newHeader),
    apply.authApplierV3.RoleGet.wp_proofQuery (apply.applierV3backend.RoleGet.wp_proofQuery Perennial.EtcdGrove.apply.applierV3backend.wp_newHeader),
    apply.authApplierV3.RoleList.wp_proofQuery (apply.applierV3backend.RoleList.wp_proofQuery Perennial.EtcdGrove.apply.applierV3backend.wp_newHeader),
    apply.authApplierV3.AuthStatus.wp_proofQuery (apply.applierV3backend.AuthStatus.wp_proofQuery Perennial.EtcdGrove.apply.applierV3backend.wp_newHeader)⟩

/-- **An auth query's application by the apply thread, from its call**, linked. -/
theorem server_query_entry_call : queryEntryCall.spec (GF := GF) (hG := hG) :=
  apply_query_entry_call (apply.Apply.wp_callL Perennial.EtcdGrove.apply.wp_Apply)

/-- **An auth query's application by the apply thread with auth on**, linked: every query but `RoleGet`, whose
store contract is open (`auth.AuthQuery.served`). -/
theorem server_query_entry_on [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    queryEntryOn.specOf (GF := GF) (hG := hG) (fun q => q.served) :=
  have hD := EtcdGrove.apply.uberApplier.dispatch.wp_callAt (GF := GF) (hG := hG) Perennial.EtcdGrove.apply.errors.wp_Is
    Perennial.EtcdGrove.txn.wp_ApplySecObserve Perennial.EtcdGrove.apply.txn.wp_WarnOfExpensiveRequest
    Perennial.EtcdGrove.apply.txn.wp_WarnOfFailedRequest EtcdGrove.apply.warnLend_law_holds
  have hQ := server_query_methods (GF := GF) (hG := hG)
  apply_query_entry_on (apply.Apply.wp_callL Perennial.EtcdGrove.apply.wp_Apply)
    (apply.uberApplier.Apply.wp_callL hD)
    (apply.authApplierV3.Apply.wp_latest Perennial.EtcdGrove.apply.wp_needAdminPermission)
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2

end proof

end EtcdGrove
end Perennial
