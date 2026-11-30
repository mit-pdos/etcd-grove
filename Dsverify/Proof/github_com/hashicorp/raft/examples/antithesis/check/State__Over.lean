/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Over`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Over
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

set_option goose.wp.extras false in
theorem State.Over.wp_proof : State.Over.spec (GF := GF) (hG := hG) := by
  intro p s t
  wp_start as #Hs
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  iunfold intsRO at HCurrentTerm
  icases HCurrentTerm with ⟨%ws, #Hws, %Hwv⟩
  ihave %Hsl := ownSlice_len $$ Hws
  wpx
  ihave IH : iprop(∃ (n cv : w64),
      "i" ∷ i_ptr ↦ n ∗ "ct" ∷ ct_ptr ↦ cv ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.CurrentTerm'.len ∧
        ∀ j, j < sint.nat n → sint.Z ws[j]! > sint.Z t⌝) $$ [i ct]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨by word, by word, fun j hj => absurd hj (by simp)⟩
  wp_for IH
  obtain ⟨hn0, hn1, hall⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < ws.length := by rw [Hsl.1]; word
    obtain ⟨x, Hx⟩ : ∃ x, ws[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.CurrentTerm'.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index g.CurrentTerm' (sint.Z n) ws DFrac.discard x hn0 $$ [Hws] as -
    · isplitr
      · iexact Hws
      ipureintro; exact Hx
    wpx
    have hxw : ws[sint.nat n]! = x := by rw [List.getElem!_eq_getElem?_getD, Hx]; rfl
    wp_if_destruct
    · wpx
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hall j hj
      · subst hj; rw [hxw]; word
    · -- not over
      wpx
      wp_for_post
      try wp_auto
      have : s.over (sint.Z t) = false := by
        unfold State.over
        rw [List.all_eq_false]
        refine ⟨sint.Z x, ?_, ?_⟩
        rotate_left
        · simp only [decide_eq_true_eq]; word
        rw [← Hwv]; exact List.mem_map.2 ⟨x, List.mem_of_getElem? Hx, rfl⟩
      rw [this]
      iapply HΦ; ipureintro; trivial
  · wpx
    have hnx : sint.nat n = ws.length := by rw [Hsl.1]; word
    have : s.over (sint.Z t) = true := by
      unfold State.over
      rw [List.all_eq_true]
      intro ct hct
      rw [← Hwv] at hct
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hct
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have := hall j (by rw [hnx]; exact hj)
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
      simp only [decide_eq_true_eq]; exact this
    rw [this]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
