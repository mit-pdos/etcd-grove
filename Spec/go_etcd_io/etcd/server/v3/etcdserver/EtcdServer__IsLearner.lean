/-
`s.IsLearner()` (`server.go`; names-only, the trust boundary of unit P3b, until D43 M4,
2026-10-26: translated over the cluster's `IsLocalMemberLearner`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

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

/-- `s.IsLearner()` (`s.cluster.IsLocalMemberLearner()`: the local member's `IsLearner`, read
under the cluster's mutex, `isRaftClusterG`) returns the local member's learner flag (`learnerOf`), of
a state of which the side condition says `P` (#84 (ii), 2026-12-05; until then some boolean): `false`
at the static cluster, whose members are voters (`spec_static`). (Until D43 M4, 2026-10-26, given
that the local member is in the members map, `membership.localKept`: `IsLocalMemberLearner`
panicked otherwise; the fork's fix returns `false`.) -/
abbrev EtcdServer.IsLearner.spec : Prop :=
  -- (D43 M4, 2026-10-26) at any side condition of the cluster's lock invariant
  ∀ (s c : Loc) (RM : membership.RcSide GF)
    (P : w64 → GMap w64 Loc → GMap w64 apply.MemberM → Prop),
  (∀ lid ms mem rm, RM lid ms mem rm ⊢ ⌜P lid ms mem⌝ ∗ RM lid ms mem rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ c ∗ membership.isRaftClusterG c RM }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"IsLearner")) (Val #()))
  {{ (b : Bool), RET #b; ⌜∃ lid ms mem, P lid ms mem ∧ b = membership.learnerOf mem lid⌝ }}

/-- The static cluster's (`isRaftCluster`): its members are voters, so `false` (#84 (ii),
2026-12-05; until then some boolean). -/
theorem EtcdServer.IsLearner.spec_static (h : EtcdServer.IsLearner.spec (GF := GF) (hG := hG))
    (s c : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ c ∗ membership.isRaftCluster c }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"IsLearner")) (Val #()))
  {{ RET #false; True }} := by
  iintro %Φ ⟨Hp, Hs, Hrc⟩ HΦ
  ihave ⟨%U, Hrc⟩ := membership.isRaftCluster_staticG c $$ Hrc
  iapply (h s c (membership.rcStatic U) (fun _ _ mem => membership.allVoters mem)
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · exact H.2.2
      · exact H)) $$ [Hp Hs Hrc]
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
