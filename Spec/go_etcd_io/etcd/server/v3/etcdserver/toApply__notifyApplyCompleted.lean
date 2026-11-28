/-
`(*toApply).notifyApplyCompleted()` (`raft.go`, etcd-io/etcd#22223): the hook, if any, then the
close of `applyCompletedC`, if any. Lean-first (pr-nocrash etcd#22223, 2026-11-28); its vocabulary:
`InvApplyAll.lean`'s `taDoneAt`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`ta.notifyApplyCompleted()`** on a batch whose finishing deposits `R` (`taDoneAt`), with `R`:
the `Ready` path's batch has no hook and closes `applyCompletedC` with `R`. -/
abbrev toApply.notifyApplyCompleted.spec : Prop :=
  ∀ (ta : Loc) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ taDoneAt ta R ∗ R }}
    (App (Val (ta @!! go.GoType.PointerType toApply.ty @!! go!"notifyApplyCompleted")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
