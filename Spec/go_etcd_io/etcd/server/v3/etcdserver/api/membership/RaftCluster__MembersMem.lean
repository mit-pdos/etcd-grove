/- Lean-first (no Rocq counterpart).
`membership.RaftCluster.Members` (`cluster.go`, `Members()`: under the lock, a `Clone()` of each member of
`c.members`, then `sort.Sort(MembersByID(ms))`, by `ID`) for the holder of the members' other half
(`clusterMem`): the clones carry `mem`'s values, sorted by id (2026-12-11, `notes/specs-only/ledger.md`,
"`bootClusterRows.spec` … the persistent `Members()` contract": the server's `Members()` callers read the
members of the `clusterMem` they hold, in place of the persistent `srvMembersDir`).

Proved (`Proof/.../membership/RaftCluster__MembersMem.lean`) as `MemberIDs.specMem`: the lock invariant's half of
the members map and `clusterMem c mem`'s agree (`memAt_join`), `Clone.specVals` gives each clone's value, and
`MembersByID`'s order is the values' ids, unsigned (`Less.specVals`).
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

/-- **`c.Members()` for the holder of `clusterMem c mem`** (the developer invariant I-M: `Members()` answers
the members the apply thread holds): a slice of fresh members, owned, whose values are `mem`'s, each once
(`memVals`), in ascending order of their ids (`MembersByID`, `cluster.go`), and `clusterMem c mem` back. -/
abbrev membership.RaftCluster.Members.specMem : Prop :=
  ∀ (c : Loc) (mem : GMap w64 apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ∗ membership.clusterMem c mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜membership.memVals mem (l.map Prod.snd) ∧
        (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)⌝ ∗
      membership.clusterMem c mem }}

end spec

end EtcdGrove
end Perennial
