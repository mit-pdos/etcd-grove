/-
`membership.RaftCluster.IsLocalMemberLearner` (`cluster.go`: under the lock, the local member's
`IsLearner`, or `false` if the local member is not in the members map). Lean-first (no Rocq
counterpart); D43 M4 (2026-10-26): the fork's fix (`goose-lean-learnerfix`,
`issues/etcd-unary-interceptor-learner-removed.md`): no panic for a removed local member.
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

/-- `c.IsLocalMemberLearner()` (`c` a cluster, `isRaftClusterG`, at any side condition: the local
member need not be in the map) returns the local member's learner flag (`false` if it is not a member,
`learnerOf`), of a state of which the side condition says `P` (#84 (ii), 2026-12-05,
`IsIDRemoved.spec`'s form; until then some boolean): the static cluster's members are voters,
so `false` there (`spec_static`). -/
abbrev membership.RaftCluster.IsLocalMemberLearner.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF)
    (P : w64 → GMap w64 Loc → GMap w64 apply.MemberM → Prop),
  (∀ lid ms mem rm, RM lid ms mem rm ⊢ ⌜P lid ms mem⌝ ∗ RM lid ms mem rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"IsLocalMemberLearner")) (Val #()))
  {{ (b : Bool), RET #b; ⌜∃ lid ms mem, P lid ms mem ∧ b = membership.learnerOf mem lid⌝ }}

/-- The static cluster's (`isRaftCluster`): its members are voters (`rcStatic`'s `allVoters`), so
`false`. -/
theorem membership.RaftCluster.IsLocalMemberLearner.spec_static
    (h : membership.RaftCluster.IsLocalMemberLearner.spec (GF := GF) (hG := hG)) (c : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"IsLocalMemberLearner")) (Val #()))
  {{ RET #false; True }} := by
  iintro %Φ ⟨Hp, Hrc⟩ HΦ
  ihave ⟨%U, Hrc⟩ := membership.isRaftCluster_staticG c $$ Hrc
  iapply (h c (membership.rcStatic U) (fun _ _ mem => membership.allVoters mem)
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · exact H.2.2
      · exact H)) $$ [Hp Hrc]
  · iframe
  iintro %b %Hb
  obtain ⟨lid, ms, mem, Hv, Hb⟩ := Hb
  rw [membership.learnerOf_allVoters mem lid Hv] at Hb
  subst Hb
  iapply HΦ
  itrivial

end spec

end EtcdGrove
end Perennial
