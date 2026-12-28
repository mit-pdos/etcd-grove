/-
**Registering more services keeps the right to serve** (real start-up P10): grpc's service table (`GrpcSvc`) names
what a server serves to the programs of the deployment, and `grpcServes` asks a handler's specification only at the
names the table has. So a service registered under names the table does not have needs no handler specification, and
the table's own entries are served as before. A call is only provable at a name of the address's table
(`isGrpcRpcMd`, the stream analog), so no program of the deployment calls the new names; a client outside it is
outside every theorem. Lean-first (no Rocq counterpart).

(Etcd's own case: `Cluster`, `Maintenance`, health and, with auth off, `Auth` are registered by `v3rpc.Server` and have no
entry in the deployment's table either.)
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- Full names stay jointly distinct when the new ones are distinct and none is registered. -/
theorem grpcNames_append {A : Type} (regs sregs r' sr' : List (GoString × A))
    (h : ((regs ++ sregs).map Prod.fst).Nodup) (h' : ((r' ++ sr').map Prod.fst).Nodup)
    (hd : ∀ x ∈ r' ++ sr', ∀ y ∈ regs ++ sregs, x.1 ≠ y.1) :
    (((regs ++ r') ++ (sregs ++ sr')).map Prod.fst).Nodup := by
  have hp : ((regs ++ r') ++ (sregs ++ sr')).Perm ((regs ++ sregs) ++ (r' ++ sr')) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  refine (hp.map Prod.fst).nodup_iff.2 ?_
  rw [List.map_append, List.nodup_append]
  refine ⟨h, h', ?_⟩
  intro a ha b hb hab
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  exact hd x hx y hy hab.symm

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Registrations under names the table does not have keep the table served.** -/
theorem grpcServes_append (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs r' sr' : List (GoString × GoFunc × GoInterface))
    (hn : ∀ x ∈ r' ++ sr', Svc x.1 = none) :
    grpcServes Svc ics sics regs sregs ⊢ grpcServes Svc ics sics (regs ++ r') (sregs ++ sr') := by
  unfold grpcServes
  iintro #H !> %name %ent %he
  have hr : ∀ x ∈ r', x.1 ≠ name := by
    intro x hx h; have := hn x (List.mem_append_left _ hx); rw [h, he] at this; cases this
  have hsr : ∀ x ∈ sr', x.1 ≠ name := by
    intro x hx h; have := hn x (List.mem_append_right _ hx); rw [h, he] at this; cases this
  have m1 : ∀ mh srv, (name, mh, srv) ∈ regs ++ r' → (name, mh, srv) ∈ regs := by
    intro mh srv h; rcases List.mem_append.1 h with h | h
    · exact h
    · exact absurd rfl (hr _ h)
  have m2 : ∀ mh srv, (name, mh, srv) ∈ sregs ++ sr' → (name, mh, srv) ∈ sregs := by
    intro mh srv h; rcases List.mem_append.1 h with h | h
    · exact h
    · exact absurd rfl (hsr _ h)
  have n1 : name ∉ regs.map Prod.fst → name ∉ (regs ++ r').map Prod.fst := by
    intro h h2; rw [List.map_append] at h2; rcases List.mem_append.1 h2 with h2 | h2
    · exact h h2
    · obtain ⟨x, hx, hxn⟩ := List.mem_map.1 h2; exact hr x hx hxn
  have n2 : name ∉ sregs.map Prod.fst → name ∉ (sregs ++ sr').map Prod.fst := by
    intro h h2; rw [List.map_append] at h2; rcases List.mem_append.1 h2 with h2 | h2
    · exact h h2
    · obtain ⟨x, hx, hxn⟩ := List.mem_map.1 h2; exact hsr x hx hxn
  ispecialize H $$ %name %ent %he
  cases ent <;> unfold grpcServesEnt grpcServesEntOf
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact n2 h
    iintro %mh %srv %hm
    iapply H; ipureintro; exact m1 _ _ hm
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact n1 h
    iintro %mh %srv %hm
    iapply H; ipureintro; exact m2 _ _ hm
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact n1 h
    iintro %mh %srv %hm
    iapply H; ipureintro; exact m2 _ _ hm

end

end EtcdGrove
end Perennial
