/- Lean-first (no Rocq counterpart).

Lemmas on the successors list for the stabilization steps' writes (`dropFirstSuccessor`'s shift
left, `checkNewSuccessor`'s shift right, `notifySuccessor`'s writes after the first): each keeps
`succShape`, and every entry of the new list stays nil or `ok` (`optPtrs_of_mem`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

/-- A non-nil head: the non-nil part is not empty. -/
theorem succShape_split_head {a b : List Loc} {x : Loc} (hx : (a ++ b).head? = some x) (hxn : x ≠ null)
    (hb : ∀ p ∈ b, p = null) : a ≠ [] := by
  intro ha; subst ha
  cases b with
  | nil => simp at hx
  | cons y ys =>
    simp at hx; subst hx
    exact hxn (hb _ (by simp))

/-- The shift left (`copy(s[0:], s[1:])`, then the last entry nil) of a list with a non-nil head. -/
theorem succShape_shiftLeft (l : List Loc) (x : Loc) (hx : l.head? = some x) (hxn : x ≠ null)
    (h : succShape l) : succShape (l.drop 1 ++ [null]) := by
  rcases h with h | ⟨a, b, rfl, ha, hb⟩
  · rw [hx] at h; cases h; exact absurd rfl hxn
  · have hne := succShape_split_head hx hxn hb
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
    right
    refine ⟨ys, b ++ [null], by simp, fun p hp => ha p (by simp [hp]), ?_⟩
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hb p hp
    · simpa using hp

/-- The shift right with `m` (non-nil) put first (`copy(s[1:], s[:n-1])`, then `s[0] = m`) of a
list with a non-nil head. -/
theorem succShape_shiftRight (l : List Loc) (m : Loc) (k : Nat) (hm : m ≠ null)
    (h : succShape l) (hl : l.head? ≠ some null) : succShape (m :: l.take k) := by
  rcases h with h | ⟨a, b, rfl, ha, hb⟩
  · exact absurd h hl
  · right
    refine ⟨m :: a.take k, b.take (k - a.length), ?_, ?_, ?_⟩
    · simp [List.take_append]
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hm
      · exact ha p (List.mem_of_mem_take hp)
    · intro p hp; exact hb p (List.mem_of_mem_take hp)

/-- `succShape` with at least `i` non-nils when the head is not nil: the invariant of
`notifySuccessor`'s writes. -/
def shapeAt (i : Nat) (l : List Loc) : Prop :=
  l.head? = some null ∨ ∃ a b, l = a ++ b ∧ (∀ p ∈ a, p ≠ null) ∧ (∀ p ∈ b, p = null) ∧ i ≤ a.length

theorem shapeAt_one (l : List Loc) (hl : l ≠ []) (h : succShape l) : shapeAt 1 l := by
  rcases h with h | ⟨a, b, rfl, ha, hb⟩
  · exact Or.inl h
  · by_cases hn : (a ++ b).head? = some null
    · exact Or.inl hn
    · right
      refine ⟨a, b, rfl, ha, hb, ?_⟩
      cases a with
      | cons _ _ => simp
      | nil =>
        exfalso; apply hn
        cases b with
        | nil => simp at hl
        | cons y ys => simp; exact hb y (by simp)


theorem shapeAt_succShape (i : Nat) (l : List Loc) (h : shapeAt i l) : succShape l := by
  rcases h with h | ⟨a, b, rfl, ha, hb, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, rfl, ha, hb⟩

/-- A non-nil write at `j ≥ 1` with at least `j` non-nils before it. -/
theorem shapeAt_set (j : Nat) (l : List Loc) (p : Loc) (hj : 1 ≤ j) (hp : p ≠ null)
    (hjl : j < l.length)
    (h : shapeAt j l) : shapeAt (j + 1) (l.set j p) := by
  rcases h with h | ⟨a, b, rfl, ha, hb, hja⟩
  · left
    cases l with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa using h
  · right
    rcases Nat.lt_or_ge j a.length with hlt | hge
    · refine ⟨a.set j p, b, ?_, ?_, hb, by simp; omega⟩
      · rw [List.set_append_left _ _ hlt]
      · intro q hq
        rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact ha q hq
        · exact hp
    · have hja' : j = a.length := by omega
      subst hja'
      cases b with
      | nil => simp at hjl
      | cons y ys =>
        refine ⟨a ++ [p], ys, ?_, ?_, fun q hq => hb q (by simp [hq]), by simp⟩
        · rw [List.set_append_right _ _ (by omega)]; simp
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact ha q hq
          · simp at hq; subst hq; exact hp

/-- `copy(s[0:], s[1:])` then `s[7] = nil` on 8 entries. -/
theorem shiftLeft_eq (vs : List Loc) (h : vs.length = 8) :
    (List.take 0 vs ++ (List.take (8 - 0) (subslice 1 8 vs) ++ List.drop (8 - 1) (subslice 0 8 vs)) ++
      List.drop 8 vs).set 7 null = vs.drop 1 ++ [null] := by
  match vs, h with
  | [_, _, _, _, _, _, _, _], _ => simp [subslice]

/-- `copy(s[1:], s[:7])` then `s[0] = m` on 8 entries. -/
theorem shiftRight_eq (vs : List Loc) (m : Loc) (h : vs.length = 8) :
    (List.take 1 vs ++ (List.take (8 - 1) (subslice 0 7 vs) ++ List.drop (7 - 0) (subslice 1 8 vs)) ++
      List.drop 8 vs).set 0 m = m :: vs.take 7 := by
  match vs, h with
  | [_, _, _, _, _, _, _, _], _ => simp [subslice]

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- A list whose entries are entries of `l`, nil or `m` is, as `l` is, of nil or `ok` pointers. -/
theorem optPtrs_of_mem (ok : VnodeV → Prop) (l l' : List Loc) (m : Loc)
    (h : ∀ x ∈ l', x ∈ l ∨ x = null ∨ x = m) :
    ([∗list] p ∈ l, optVnodePtr (GF := GF) ok p) ⊢ optVnodePtr ok m -∗
      [∗list] p ∈ l', optVnodePtr ok p := by
  iintro #Hl #Hm
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  rcases h x (List.mem_of_getElem? hx) with hm | rfl | rfl
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hi) $$ Hl
  · iunfold optVnodePtr; ileft; ipureintro; rfl
  · iexact Hm

/-- A successor read under `lv.mu`: nil, or the flag is `true` (its persistent witness). -/
theorem flag_witness (γ : GName) (started : Bool) (succs : List Loc) (s0 : Loc)
    (hst : started = false → ∀ p ∈ succs, p = null) (hs0 : s0 ∈ succs) :
    dghostVar (GF := GF) γ (if started then DFrac.discard else DFrac.own ((1 : Qp).half)) started ⊢
      dghostVar γ (if started then DFrac.discard else DFrac.own ((1 : Qp).half)) started ∗
        (⌜s0 = null⌝ ∨ dghostVar γ DFrac.discard true) := by
  cases started
  · iintro H
    iframe H
    ileft; ipureintro; exact hst rfl s0 hs0
  · simp only [↓reduceIte]
    iintro #H
    iframe H
    try (iright; iexact H)

end iris

end github_com.armon.go_chord

end Perennial
