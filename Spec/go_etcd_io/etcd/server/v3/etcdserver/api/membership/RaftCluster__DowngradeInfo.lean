/-
`membership.RaftCluster.DowngradeInfo()` (`cluster.go:799-807`), translated with its body (#85,
2026-12-04: the downgrade handler's read). Proved over the cluster lock's downgrade slot
(`membership.rcDgSlot`, in `rcLockInv` since coordinator-E #85 7398828516 Q1, `notes/specs-only/ledger.md`
2026-12-04). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`c.DowngradeInfo()`** of the cluster `c` (its lock, `isRaftCluster`): a fresh
`*DowngradeInfo`, owned, of some target version and some `Enabled` (`{Enabled: false}` when
`c.downgradeInfo` is nil, else a copy of it, under `c`'s mutex); (#102 item 11, 2026-12-22) an enabled one's target
is one the version monitor may take (`version.targetOk`). -/
abbrev membership.RaftCluster.DowngradeInfo.spec : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"DowngradeInfo"))
      (Val #()))
  {{ (d : Loc), RET #d; ∃ (tv : GoString) (en : Bool),
      d ↦ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗ ⌜en = true → version.targetOk tv⌝ }}

end spec

end EtcdGrove
end Perennial
