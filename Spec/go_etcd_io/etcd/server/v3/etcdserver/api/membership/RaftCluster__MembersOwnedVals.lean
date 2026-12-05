/-
`(*membership.RaftCluster).Members()` of a cluster not yet shared, **with its clones' values** (#85 imb
leg, 2026-12-04, `notes/bootstrap-imb-leg.md` P1: `getRemotePeerURLs` reads the clones' names and peer
URLs). As `RaftCluster__MembersOwned.lean`, whose post is the values forgotten. Lean-first.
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

/-- **`c.Members()` of a cluster not yet shared, with the clones' values** (its mutex owned and unlocked,
its members map at some fraction, at most `2^62` members: `sort.Sort`'s bound): a slice of fresh
members, owned, whose values are the map's, each once (`memVals`; their order, by id, not stated); the
mutex unlocked again and the members map given back. -/
abbrev membership.RaftCluster.Members.specOwnedVals : Prop :=
  ∀ (c : Loc) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
  GMap.size ms ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q ms mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
  {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q ms mem ∗
      ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
        ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗ ⌜membership.memVals mem (l.map Prod.snd)⌝ }}

end spec

end EtcdGrove
end Perennial
