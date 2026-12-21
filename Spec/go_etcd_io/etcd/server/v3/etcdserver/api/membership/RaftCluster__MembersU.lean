/- Lean-first (no Rocq counterpart).
`membership.RaftCluster.Members` (`cluster.go`, `Members()`: under the lock, a `Clone()` of each member of
`c.members`, then `sort.Sort(MembersByID(ms))`, by `ID`) of a cluster with the members' peer URLs `U`
(`isRaftClusterGU`, any side condition): fresh owned clones whose peer URLs are some member's in `U` (the lock
invariant's `memUrlsOk`). #99, helper "http", 2026-12-19: what `EtcdServer.getPeerHashKVs` needs of the peers it
asks (their URLs serve the hashKV protocol). Proved in `Proof/.../membership/RaftCluster__MembersU.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals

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

/-- See the file header. -/
abbrev membership.RaftCluster.Members.specU : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (U : w64 → Option (List GoString)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterGU c RM U }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜∀ p ∈ l, ∃ k, U k = some p.2.peerURLs⌝ }}

end spec

end EtcdGrove
end Perennial
