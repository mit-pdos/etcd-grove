/-
`(*membership.RaftCluster).Members()` (`cluster.go`: under `c`'s mutex, a clone of each member, sorted by
id) **of a cluster not yet shared** (bootstrap restart S3, 2026-11-30: `bootstrapClusterWithWAL`'s
`ValidateMaxLearnerConfig(cfg.MaxLearners, cl.Members(), false)`, on the cluster `NewCluster` just made,
before any lock invariant exists). Lean-first. The shared cluster's is `RaftCluster__Members.lean`.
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

/-- **`c.Members()` of a cluster not yet shared** (its mutex owned and unlocked, its members map at some
fraction, at most `2^62` members: `sort.Sort`'s bound): a slice of fresh members (owned clones; their
order is not stated), the mutex unlocked again and the members map given back. -/
abbrev membership.RaftCluster.Members.specOwned : Prop :=
  ∀ (c : Loc) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
  GMap.size ms ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q ms mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q ms mem ∗ ∃ ls : List Loc, membership.membersAt sl ls }}

end spec

end EtcdGrove
end Perennial
