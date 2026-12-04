/-
`membership.RaftCluster.Member(id)` (`cluster.go` at the etcd pin: under the lock, `c.members[id].Clone()`) of a
cluster not yet shared (its mutex owned and unlocked, its members map at some fraction): `isMemberBootstrapped`'s
`rcl.Member(id)` of the cluster `getClusterFromRemotePeers` builds (`clusterOwned`). #85 imb leg, 2026-12-04
(`notes/bootstrap-imb-leg.md` P2). Lean-first.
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

/-- **`c.Member(id)` of a cluster not yet shared**: `nil` when no member has the id `id`, else a fresh clone
(`memberIs`, owned) of that member, with its id; the mutex unlocked again and the members map given back. -/
abbrev membership.RaftCluster.Member.specOwned : Prop :=
  ∀ (c : Loc) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗ membership.memAt c q ms mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Member")) (Val #id))
  {{ (m : Loc), RET #m; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt c q ms mem ∗
      (⌜m = null ∧ mem !! id = none⌝ ∨
       ∃ mm : apply.MemberM, ⌜mem !! id = some mm⌝ ∗ membership.memberIs m mm.id) }}

end spec

end EtcdGrove
end Perennial
