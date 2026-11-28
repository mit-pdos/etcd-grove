/-
`membership.RaftCluster.IsLocalMemberLearner` (`cluster.go`: under the lock, the local member's
`IsLearner`, or `false` if the local member is not in the members map). Lean-first (no Rocq
counterpart); D43 M4 (2026-10-26): the fork's fix (`goose-lean-learnerfix`,
`issues/etcd-unary-interceptor-learner-removed.md`): no panic for a removed local member.
etcd-io/etcd#22188 as merged upstream (2026-11-28, branch `pr-nocrash/etcd-22188`): the absent
branch logs `c.lg.Debug(..., c.cid, c.localID)` first, which reads the logger and the cluster id,
which `isRaftClusterG` does not give; the spec is now of the static instance (`isRaftCluster`,
`rcStatic`: the local member in the map), the only one any caller uses, where that branch is
unreachable.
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

/-- `c.IsLocalMemberLearner()` (`c` a cluster, `isRaftCluster`: the static side condition, the
local member in the map) returns some boolean. (Until 2026-11-28 at any side condition,
`isRaftClusterG c RM`: the fork's fix returned `false` without reading anything else;
etcd-io/etcd#22188 first logs with `c.lg` and `c.cid`.) -/
abbrev membership.RaftCluster.IsLocalMemberLearner.spec : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"IsLocalMemberLearner")) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial
