/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# A rotation of the members' endpoints (`Rotate`) is of the same members
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section pure
variable [GooseExts]

/-- An element of a rotation is the list's. -/
theorem mem_rotateL {α : Type} [Inhabited α] {xs : List α} {i : Nat} {x : α} (h : x ∈ rotateL xs i) :
    x ∈ xs := by
  unfold rotateL at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have hlen : 0 < xs.length := by have := List.mem_range.1 hj; omega
  have hk : (i + j) % xs.length < xs.length := Nat.mod_lt _ hlen
  first
    | (rw [getElem!_pos xs ((i + j) % xs.length) hk]; exact List.getElem_mem hk)
    | (simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some];
       exact List.getElem_mem hk)
    | simp [hk]

/-- A rotation of plain endpoints is plain. -/
theorem plainEndpoints_rotateL {eps : List GoString} (h : plainEndpoints eps) (c : Nat) :
    plainEndpoints (rotateL eps c) := by
  obtain ⟨hne, hpl⟩ := h
  refine ⟨fun h => ?_, fun ep hep => hpl ep (mem_rotateL hep)⟩
  have := congrArg List.length h
  rw [rotateL_length] at this
  exact hne (List.eq_nil_of_length_eq_zero this)

end pure

section members
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- The members at the endpoints are those at a rotation of them. -/
theorem membersAt_rotateL (eps : List GoString) (Γ : DistView) (c : Nat) :
    membersAt (Gg := Gg) eps Γ ⊢ membersAt (Gg := Gg) (rotateL eps c) Γ := by
  unfold membersAt
  refine intuitionistically_of_intuitionistic.2.trans (BigSepL.bigSepL_intro fun k x hx => ?_)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem_rotateL (List.mem_of_getElem? hx))
  exact intuitionistically_elim.trans (BigSepL.bigSepL_lookup hn)

end members

end etcd_dist
end EtcdGrove
end Perennial
