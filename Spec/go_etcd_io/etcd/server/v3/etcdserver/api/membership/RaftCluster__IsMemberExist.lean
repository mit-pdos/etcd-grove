/-
`membership.RaftCluster.IsMemberExist` (`cluster.go`: under the lock, whether the members map
has an entry for `id`). Lean-first (no Rocq counterpart); 2026-10-26: the server's
`IsMemberExist`, the interceptors' check.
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

/-- `c.IsMemberExist(id)` (`c` a cluster, `isRaftClusterG`) returns whether the members map has an
entry for `id`, of a state of which the side condition says `P` (#84 (ii), 2026-12-05,
`IsIDRemoved.spec`'s form; until then some boolean, over `isRaftCluster`: `spec_static`). -/
abbrev membership.RaftCluster.IsMemberExist.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF)
    (P : w64 → GMap w64 Loc → GMap w64 apply.MemberM → Prop) (id : w64),
  (∀ lid ms mem rm, RM lid ms mem rm ⊢ ⌜P lid ms mem⌝ ∗ RM lid ms mem rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftClusterG c RM }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsMemberExist")) (Val #id))
  {{ (b : Bool), RET #b; ⌜∃ lid ms mem, P lid ms mem ∧ b = (mem !! id).isSome⌝ }}

/-- The static cluster's (`isRaftCluster`): the answer of a state whose local member is in the map
and whose members are voters (`rcStatic`). -/
theorem membership.RaftCluster.IsMemberExist.spec_static
    (h : membership.RaftCluster.IsMemberExist.spec (GF := GF) (hG := hG)) (c : Loc) (id : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"IsMemberExist")) (Val #id))
  {{ (b : Bool), RET #b;
      ⌜∃ (lid : w64) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
        (ms !! lid ≠ none ∧ membership.allVoters mem) ∧ b = (mem !! id).isSome⌝ }} := by
  rw [(membership.isRaftCluster_static c).to_eq]
  exact h c membership.rcStatic (fun lid ms mem => ms !! lid ≠ none ∧ membership.allVoters mem) id
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · exact ⟨H.1, H.2.2⟩
      · exact H)

end spec

end EtcdGrove
end Perennial
