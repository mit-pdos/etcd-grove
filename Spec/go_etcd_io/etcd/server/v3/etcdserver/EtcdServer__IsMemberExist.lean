/-
`s.IsMemberExist(id)` (`server.go`, names-only: the trust boundary of unit P3b). Lean-first (no
Rocq counterpart).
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

/-- `s.IsMemberExist(id)` (`s.cluster.IsMemberExist(id)`: the members map looked up under the
cluster's mutex, `isRaftClusterG`) returns whether `id` is a member, of a state of which the side
condition says `P` (#84 (ii), 2026-12-05; until then some boolean, over `isRaftCluster`:
`spec_static`). -/
abbrev EtcdServer.IsMemberExist.spec : Prop :=
  ∀ (s c : Loc) (RM : membership.RcSide GF)
    (P : w64 → GMap w64 Loc → GMap w64 apply.MemberM → Prop) (id : w64),
  (∀ lid ms mem rm, RM lid ms mem rm ⊢ ⌜P lid ms mem⌝ ∗ RM lid ms mem rm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ c ∗ membership.isRaftClusterG c RM }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"IsMemberExist")) (Val #id))
  {{ (b : Bool), RET #b; ⌜∃ lid ms mem, P lid ms mem ∧ b = (mem !! id).isSome⌝ }}

/-- The static cluster's (`isRaftCluster`): the answer of a state whose local member is in the cluster
(`localIn`: in the map, or (F12 F-1, 2026-12-10, ledger) a boot member of its URL map `U` never removed) and
whose members are voters (`rcStatic`). -/
theorem EtcdServer.IsMemberExist.spec_static
    (h : EtcdServer.IsMemberExist.spec (GF := GF) (hG := hG)) (s c : Loc) (id : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ c ∗ membership.isRaftCluster c }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"IsMemberExist")) (Val #id))
  {{ (b : Bool), RET #b;
      ⌜∃ (U : w64 → Option (List GoString)) (lid : w64) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
        (membership.localIn U lid ms ∅ ∧ membership.allVoters mem) ∧ b = (mem !! id).isSome⌝ }} := by
  iintro %Φ ⟨Hp, Hs, Hrc⟩ HΦ
  ihave ⟨%U, Hrc⟩ := membership.isRaftCluster_staticG c $$ Hrc
  iapply (h s c (membership.rcStatic U)
    (fun lid ms mem => membership.localIn U lid ms ∅ ∧ membership.allVoters mem) id
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · obtain ⟨H1, H2, H3⟩ := H
        subst H2
        exact ⟨H1, H3⟩
      · exact H)) $$ [Hp Hs Hrc]
  · iframe
  iintro %b %Hb
  obtain ⟨lid, ms, mem, H, Hb⟩ := Hb
  iapply HΦ
  ipureintro
  exact ⟨U, lid, ms, mem, H, Hb⟩

end spec

end EtcdGrove
end Perennial
