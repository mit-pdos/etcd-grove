/-
`apply.applierV3backend.DowngradeInfoSet` (backend.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.DowngradeInfoSet(r, shouldApplyV3)`**: the cluster's `SetDowngradeInfo` (a critical section, or none). (T10 step 2) No no-lock
fact (`True`): it changes no model the server tracks. (#102 item 10, 2026-12-22) Only for a request that
does not enable a downgrade (`version.dgRecOk`, `SetDowngradeInfo`'s row): the spec and its proof say nothing of one that
does. `dispatch` never gets there, since `rqOk` admits no `DowngradeInfoSet`. -/
abbrev apply.applierV3backend.DowngradeInfoSet.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p r : Loc) (v3 : Bool) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.backendIs E Ch p ∗
      (∃ dm : DowngradeModel, apply.downgradeInfoSetIs r dm ∗
        ⌜version.dgRecOk dm.enabled dm.ver⌝) ∗ E.RW ∗
      apply.mPreV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Q Post }}
    (App (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"DowngradeInfoSet")) (Val #r)) (Val #v3))
  {{ RET #(); apply.mPostV v3 E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) info log Pre Post True }}

end spec

end EtcdGrove
end Perennial
