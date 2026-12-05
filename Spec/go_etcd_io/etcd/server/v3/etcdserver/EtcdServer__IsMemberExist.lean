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

/-- The static cluster's (`isRaftCluster`): the answer of a state whose local member is in the map
and whose members are voters (`rcStatic`). -/
theorem EtcdServer.IsMemberExist.spec_static
    (h : EtcdServer.IsMemberExist.spec (GF := GF) (hG := hG)) (s c : Loc) (id : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ c ∗ membership.isRaftCluster c }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"IsMemberExist")) (Val #id))
  {{ (b : Bool), RET #b;
      ⌜∃ (lid : w64) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
        (ms !! lid ≠ none ∧ membership.allVoters mem) ∧ b = (mem !! id).isSome⌝ }} := by
  rw [(membership.isRaftCluster_static c).to_eq]
  exact h s c membership.rcStatic (fun lid ms mem => ms !! lid ≠ none ∧ membership.allVoters mem) id
    (fun lid ms mem rm => by
      unfold membership.rcStatic
      iintro %H
      isplitr <;> ipureintro
      · exact ⟨H.1, H.2.2⟩
      · exact H)

end spec

end EtcdGrove
end Perennial
