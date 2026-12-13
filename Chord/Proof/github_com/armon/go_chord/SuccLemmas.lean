/- Lean-first (no Rocq counterpart).

Pure lemmas on the successors' shape (`succShape`) and `knownOf`, for the vnode RPCs' proofs
(`localVnode.SkipSuccessor`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__knownSuccessors

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.armon.go_chord

/-- `knownUpTo` over non-nils then nils: the count of the non-nils seen. -/
theorem knownUpTo_split (a b : List Loc) (ha : ∀ p ∈ a, p ≠ null) (hb : ∀ p ∈ b, p = null) :
    ∀ i ≤ (a ++ b).length, knownUpTo (a ++ b) i = Nat.min i a.length := by
  intro i
  induction i with
  | zero => intro _; simp [knownUpTo]
  | succ i ih =>
    intro hi
    simp only [List.length_append] at hi
    unfold knownUpTo
    by_cases hia : i < a.length
    · have h1 : (a ++ b)[i]? = some a[i] := by
        rw [List.getElem?_append_left hia]; simp
      have h2 : a[i] ≠ null := ha _ (List.getElem_mem hia)
      have h3 : ¬ (some a[i] = some null) := by intro h; exact h2 (Option.some.inj h)
      simp only [h1, h3, if_false, Nat.min_def]
      split <;> omega
    · have hib : i - a.length < b.length := by omega
      have h1 : (a ++ b)[i]? = some null := by
        rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hib]
        rw [hb _ (List.getElem_mem hib)]
      simp only [h1, if_true]
      rw [ih (by simp; omega)]
      simp only [Nat.min_def]
      split <;> split <;> omega

theorem knownOf_split (a b : List Loc) (ha : ∀ p ∈ a, p ≠ null) (hb : ∀ p ∈ b, p = null) :
    knownOf (a ++ b) = a.length := by
  unfold knownOf
  rw [knownUpTo_split a b ha hb _ (Nat.le_refl _)]
  simp

/-- `SkipSuccessor`'s update of the 8 successors `a ++ b` (non-nils then nils, the first non-nil):
shifted left by one (`copy(s[0:], s[1:])`), then the last known one (`a.length - 1`) cleared, they
are `a`'s tail then nils. -/
theorem skip_shape (a b : List Loc) (hb : ∀ p ∈ b, p = null) (hlen : (a ++ b).length = 8)
    (hne : a ≠ []) :
    ∃ t : List Loc, ((a ++ b).drop 1 ++ (a ++ b).drop 7).set (a.length - 1) null = a.drop 1 ++ t ∧
      (∀ p ∈ t, p = null) ∧ (a.drop 1 ++ t).length = 8 := by
  have hal : 1 ≤ a.length := by
    cases a with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  simp only [List.length_append] at hlen
  have h1 : (a ++ b).drop 1 = a.drop 1 ++ b := List.drop_append_of_le_length hal
  rw [h1, List.append_assoc, List.set_append_right _ _ (by simp)]
  have h0 : a.length - 1 - (a.drop 1).length = 0 := by simp
  rw [h0]
  cases b with
  | nil =>
    simp only [List.append_nil, List.nil_append] at hlen ⊢
    obtain ⟨x, hx⟩ : ∃ x, a.drop 7 = [x] := by
      match h : a.drop 7 with
      | [] => have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; simp only [List.length_nil] at hlen; omega
      | [x] => exact ⟨x, rfl⟩
      | _ :: _ :: _ => have := congrArg List.length h; simp only [List.length_drop, List.length_cons] at this; simp only [List.length_nil] at hlen; omega
    rw [hx]
    refine ⟨[null], rfl, by simp, by simp; omega⟩
  | cons c b' =>
    simp only [List.length_cons] at hlen
    have hd : ∀ p ∈ (a ++ c :: b').drop 7, p = null := by
      intro p hp
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hp
      exact hb _ (List.mem_of_mem_drop hp)
    refine ⟨null :: (b' ++ (a ++ c :: b').drop 7), by simp, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with h | h | h
      · exact h
      · exact hb _ (List.mem_cons_of_mem _ h)
      · exact hd _ h
    · simp; omega

end github_com.armon.go_chord

end Perennial
