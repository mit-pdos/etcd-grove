-- The copy for the part `GryffStar/` of `Gryff/Proof/gryff/Proto/TagOrder.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Proto/TagOrder.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

The tag order (`tagLt`, `tagLe`), `rmwTag`, and the frontier (`frontier`): pure lemmas (U4).
The frontier's law (`le_frontier_iff`) rests on quorum intersection over `Fin n` (`qcard_inter`);
the `frontier3_*` lemmas are its instances at three replicas.
-/
module

public import GryffStar.Proof.gryff.Proto.Model

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.proto

theorem tag_eq_iff (a b : PTag) : a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; simp

theorem tagLe_iff (a b : PTag) : tagLe a b ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))) := by
  unfold tagLe tagLt; rw [tag_eq_iff]; omega

theorem tagLt_irrefl (a : PTag) : ¬ tagLt a a := by unfold tagLt; omega

theorem tagLe_refl (a : PTag) : tagLe a a := Or.inr rfl

theorem tagLt_trans {a b c : PTag} : tagLt a b → tagLt b c → tagLt a c := by
  unfold tagLt; omega

theorem tagLe_trans {a b c : PTag} : tagLe a b → tagLe b c → tagLe a c := by
  rw [tagLe_iff, tagLe_iff, tagLe_iff]; omega

theorem tagLt_of_lt_of_le {a b c : PTag} : tagLt a b → tagLe b c → tagLt a c := by
  rw [tagLe_iff]; unfold tagLt; omega

theorem tagLt_of_le_of_lt {a b c : PTag} : tagLe a b → tagLt b c → tagLt a c := by
  rw [tagLe_iff]; unfold tagLt; omega

theorem tagLe_of_lt {a b : PTag} : tagLt a b → tagLe a b := Or.inl

theorem tagLe_antisymm {a b : PTag} : tagLe a b → tagLe b a → a = b := by
  rw [tagLe_iff, tagLe_iff, tag_eq_iff]; omega

theorem tagLt_or_le (a b : PTag) : tagLt a b ∨ tagLe b a := by
  rw [tagLe_iff]; unfold tagLt; omega

theorem not_tagLt_iff (a b : PTag) : ¬ tagLt a b ↔ tagLe b a := by
  rw [tagLe_iff]; unfold tagLt; omega

theorem not_tagLe_iff (a b : PTag) : ¬ tagLe a b ↔ tagLt b a := by
  rw [tagLe_iff]; unfold tagLt; omega

theorem tagLt_asymm {a b : PTag} : tagLt a b → ¬ tagLt b a := by unfold tagLt; omega

theorem tagLt_ne {a b : PTag} : tagLt a b → a ≠ b := fun h e => by subst e; exact tagLt_irrefl a h

/-- `rmwTag` with the standard literal (Model's `+ 1` elaborates through a generic `OfNat`
instance that `omega` does not read). -/
theorem rmwTag_eq (t : PTag) : rmwTag t = (t.1, t.2.1, t.2.2 + 1) := rfl

/-- An RMW's result tag is above the tag it applies to, and no tag is in between. -/
theorem tagLt_rmwTag (t : PTag) : tagLt t (rmwTag t) := by
  obtain ⟨a, b, c⟩ := t; simp only [tagLt, rmwTag_eq, true_and, and_true]; omega

theorem rmwTag_no_between (t x : PTag) : tagLt t x → tagLt x (rmwTag t) → False := by
  obtain ⟨a, b, c⟩ := t; obtain ⟨d, e, f⟩ := x; simp only [tagLt, rmwTag_eq, true_and, and_true]; omega

theorem rmwTag_mono {a b : PTag} : tagLe a b → tagLe (rmwTag a) (rmwTag b) := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  rw [tagLe_iff, tagLe_iff]; simp only [rmwTag_eq, true_and, and_true]; omega

/-! ## max -/

theorem tagMax_le_iff {a b t : PTag} : tagLe (tagMax a b) t ↔ tagLe a t ∧ tagLe b t := by
  unfold tagMax; by_cases h : tagLt a b <;> simp only [h, ite_true, ite_false]
  · exact ⟨fun h' => ⟨tagLe_trans (tagLe_of_lt h) h', h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => ⟨h', tagLe_trans ((not_tagLt_iff _ _).1 h) h'⟩, fun h' => h'.1⟩

theorem le_tagMax_l (a b : PTag) : tagLe a (tagMax a b) := by
  unfold tagMax; by_cases h : tagLt a b <;> simp only [h, ite_true, ite_false]
  · exact tagLe_of_lt h
  · exact tagLe_refl a

theorem le_tagMax_r (a b : PTag) : tagLe b (tagMax a b) := by
  unfold tagMax; by_cases h : tagLt a b <;> simp only [h, ite_true, ite_false]
  · exact tagLe_refl b
  · exact (not_tagLt_iff _ _).1 h

theorem le_tagMax_iff_of {a b t : PTag} (h : tagLe t a ∨ tagLe t b) : tagLe t (tagMax a b) := by
  rcases h with h | h
  · exact tagLe_trans h (le_tagMax_l a b)
  · exact tagLe_trans h (le_tagMax_r a b)

theorem tagMax_mono {a a' b b' : PTag} (ha : tagLe a a') (hb : tagLe b b') :
    tagLe (tagMax a b) (tagMax a' b') :=
  tagMax_le_iff.2 ⟨tagLe_trans ha (le_tagMax_l _ _), tagLe_trans hb (le_tagMax_r _ _)⟩

theorem tagMax_mem (a b : PTag) : tagMax a b = a ∨ tagMax a b = b := by
  unfold tagMax; by_cases h : tagLt a b <;> simp [h]

theorem foldl_tagMax_mem (xs : List PTag) (x : PTag) : xs.foldl tagMax x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h := ih (tagMax x y)
    simp only [List.mem_cons] at h ⊢
    rcases tagMax_mem x y with e | e <;> rw [e] at h ⊢
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact Or.inr h

theorem le_foldl_tagMax (xs : List PTag) (x : PTag) : ∀ y ∈ x :: xs, tagLe y (xs.foldl tagMax x) := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy; subst hy; exact tagLe_refl _
  | cons z zs ih =>
    intro y hy
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact tagLe_trans (le_tagMax_l _ _) (ih _ _ (List.mem_cons_self ..))
    · exact tagLe_trans (le_tagMax_r _ _) (ih _ _ (List.mem_cons_self ..))
    · exact ih _ _ (List.mem_cons_of_mem _ hy)

/-! ## Quorums over `Fin n` -/

theorem qcard_le_length {α : Type} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, ¬ (p x ∧ q x)) :
    l.countP p + l.countP q ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.countP_cons, List.length_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- **Quorum intersection**: two quorums whose sizes sum past `n` share a replica. -/
theorem qcard_inter {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q]
    (h : n < qcard n p + qcard n q) : ∃ i, p i ∧ q i := by
  refine Classical.byContradiction fun hn => ?_
  have := qcard_le_length (fun i => decide (p i)) (fun i => decide (q i)) (List.finRange n)
    (fun x _ hx => hn ⟨x, by simpa using hx⟩)
  unfold qcard at h
  rw [List.length_finRange] at this
  omega

theorem qcard_mono {n : Nat} {p q : Fin n → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i → q i) : qcard n p ≤ qcard n q :=
  List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; exact h x hx

theorem qcard_all {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : ∀ i, p i) : qcard n p = n := by
  unfold qcard; rw [List.countP_eq_length.2 (fun x _ => by simpa using h x), List.length_finRange]

theorem exists_of_qcard_pos {n : Nat} {p : Fin n → Prop} [DecidablePred p] (h : 0 < qcard n p) :
    ∃ i, p i := by
  unfold qcard at h; obtain ⟨i, -, hi⟩ := List.countP_pos_iff.1 h; exact ⟨i, by simpa using hi⟩

theorem qcard_three (p : Fin 3 → Prop) [DecidablePred p] :
    qcard 3 p = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  have e : List.finRange 3 = [0, 1, 2] := by decide
  unfold qcard; rw [e]; simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split <;> split <;> split <;> rfl

/-- Two distinct replicas of three are a majority. -/
theorem two_le_qcard_three {p : Fin 3 → Prop} [DecidablePred p] {w1 w2 : Fin 3} (hne : w1 ≠ w2)
    (h1 : p w1) (h2 : p w2) : 2 ≤ qcard 3 p := by
  rw [qcard_three]
  rcases w1 with ⟨_ | _ | _ | _, hw1⟩ <;> rcases w2 with ⟨_ | _ | _ | _, hw2⟩ <;>
    first | omega | exact absurd rfl hne | (simp_all; done)

theorem two_le_countP {α : Type} (p : α → Bool) {a b : α} (hab : a ≠ b) (ha : p a = true)
    (hb : p b = true) : ∀ {l : List α}, a ∈ l → b ∈ l → 2 ≤ l.countP p
  | [], h, _ => absurd h List.not_mem_nil
  | x :: l, h1, h2 => by
    rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
    · exact absurd (e1.trans e2.symm) hab
    · have := List.countP_pos_iff.2 ⟨b, h2, hb⟩
      rw [List.countP_cons, ← e1, ha]; simp only [if_true]; omega
    · have := List.countP_pos_iff.2 ⟨a, h1, ha⟩
      rw [List.countP_cons, ← e2, hb]; simp only [if_true]; omega
    · have := two_le_countP p hab ha hb h1 h2
      rw [List.countP_cons]; split <;> omega

/-- Two distinct replicas satisfying `p` count two. -/
theorem two_le_qcard {n : Nat} {p : Fin n → Prop} [DecidablePred p] {w1 w2 : Fin n} (hne : w1 ≠ w2)
    (h1 : p w1) (h2 : p w2) : 2 ≤ qcard n p :=
  two_le_countP _ hne (by simpa using h1) (by simpa using h2) (List.mem_finRange w1)
    (List.mem_finRange w2)

/-! ## The frontier -/

/-- Some replica of a set has the least tag in it. -/
theorem exists_min_tag {n : Nat} (st : Fin n → PTag) (p : Fin n → Prop) (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → tagLe (st i) (st j) := by
  have key : ∀ l : List (Fin n), (∃ i ∈ l, p i) →
      ∃ i ∈ l, p i ∧ ∀ j ∈ l, p j → tagLe (st i) (st j) := by
    intro l
    induction l with
    | nil => intro ⟨_, h, _⟩; simp at h
    | cons a l ih =>
      intro ⟨i, hi, hpi⟩
      by_cases hl : ∃ i ∈ l, p i
      · obtain ⟨m, hm, hpm, hmin⟩ := ih hl
        by_cases hpa : p a ∧ tagLt (st a) (st m)
        · refine ⟨a, List.mem_cons_self .., hpa.1, fun j hj hpj => ?_⟩
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact tagLe_refl _
          · exact tagLe_of_lt (tagLt_of_lt_of_le hpa.2 (hmin j hj hpj))
        · refine ⟨m, List.mem_cons_of_mem _ hm, hpm, fun j hj hpj => ?_⟩
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact (not_tagLt_iff _ _).1 (fun hlt => hpa ⟨hpj, hlt⟩)
          · exact hmin j hj hpj
      · have hpa : p a := by
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hi
          · exact hpi
          · exact absurd ⟨i, hi, hpi⟩ hl
        refine ⟨a, List.mem_cons_self .., hpa, fun j hj hpj => ?_⟩
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact tagLe_refl _
        · exact absurd ⟨j, hj, hpj⟩ hl
  obtain ⟨i, hi⟩ := h
  obtain ⟨m, -, hm, hmin⟩ := key (List.finRange n) ⟨i, List.mem_finRange _, hi⟩
  exact ⟨m, hm, fun j hj => hmin j (List.mem_finRange _) hj⟩

theorem exists_frontQual {n : Nat} (hn : 0 < n) (st : Fin n → PTag) : ∃ i, frontQual n st i := by
  obtain ⟨i, -, hi⟩ := exists_min_tag st (fun _ => True) ⟨⟨0, hn⟩, trivial⟩
  refine ⟨i, ?_⟩
  unfold frontQual
  rw [qcard_all (fun j => hi j trivial)]
  omega

theorem frontier_qual {n : Nat} (hn : 0 < n) (st : Fin n → PTag) :
    ∃ i, frontQual n st i ∧ frontier n st = st i := by
  unfold frontier
  generalize hL : ((List.finRange n).filter (fun i => decide (frontQual n st i))).map st = L
  cases L with
  | nil =>
    obtain ⟨i, hi⟩ := exists_frontQual hn st
    have : st i ∈ ((List.finRange n).filter (fun i => decide (frontQual n st i))).map st :=
      List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hi⟩, rfl⟩
    rw [hL] at this; simp at this
  | cons x xs =>
    have hm := foldl_tagMax_mem xs x
    rw [← hL] at hm
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
    exact ⟨i, by simpa using (List.mem_filter.1 hi).2, e.symm⟩

theorem le_frontier_of_qual {n : Nat} {st : Fin n → PTag} {i : Fin n} (hi : frontQual n st i) :
    tagLe (st i) (frontier n st) := by
  unfold frontier
  have hmem : st i ∈ ((List.finRange n).filter (fun i => decide (frontQual n st i))).map st :=
    List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hi⟩, rfl⟩
  generalize ((List.finRange n).filter (fun i => decide (frontQual n st i))).map st = L at hmem ⊢
  cases L with
  | nil => simp at hmem
  | cons x xs => exact le_foldl_tagMax xs x _ hmem

/-- **The frontier's law**: a tag is at most the frontier iff a majority of the replicas reach it. -/
theorem le_frontier_iff {n : Nat} (hn : 0 < n) (st : Fin n → PTag) (t : PTag) :
    tagLe t (frontier n st) ↔ n / 2 + 1 ≤ qcard n (fun i => tagLe t (st i)) := by
  constructor
  · intro ht
    obtain ⟨i, hi, e⟩ := frontier_qual hn st
    rw [e] at ht
    exact Nat.le_trans hi (qcard_mono fun j hj => tagLe_trans ht hj)
  · intro h
    obtain ⟨m, hm, hmin⟩ := exists_min_tag st (fun i => tagLe t (st i))
      (exists_of_qcard_pos (by omega))
    have hq : frontQual n st m := Nat.le_trans h (qcard_mono fun j hj => hmin j hj)
    exact tagLe_trans hm (le_frontier_of_qual hq)

/-- The frontier is one of the tags. -/
theorem frontier_mem {n : Nat} (hn : 0 < n) (st : Fin n → PTag) : ∃ i, frontier n st = st i := by
  obtain ⟨i, -, e⟩ := frontier_qual hn st; exact ⟨i, e⟩

/-- The frontier only grows when the tags grow. -/
theorem frontier_mono {n : Nat} {st st' : Fin n → PTag} (h : ∀ i, tagLe (st i) (st' i)) :
    tagLe (frontier n st) (frontier n st') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tagLe_refl _
  · rw [le_frontier_iff hn]
    exact Nat.le_trans ((le_frontier_iff hn st _).1 (tagLe_refl _))
      (qcard_mono fun i hi => tagLe_trans hi (h i))

/-- If `n - n/2` replicas are at most `t`, so is the frontier (they meet the majority at or above
the frontier). -/
theorem frontier_le_of {n : Nat} (hn : 0 < n) {st : Fin n → PTag} {t : PTag}
    (h : n - n / 2 ≤ qcard n (fun i => tagLe (st i) t)) : tagLe (frontier n st) t := by
  have hF := (le_frontier_iff hn st _).1 (tagLe_refl _)
  obtain ⟨i, h1, h2⟩ := qcard_inter (Nat.lt_of_lt_of_le (by omega) (Nat.add_le_add hF h))
  exact tagLe_trans h1 h2

theorem frontier_const {n : Nat} (hn : 0 < n) (t : PTag) : frontier n (fun _ => t) = t := by
  obtain ⟨i, e⟩ := frontier_mem hn (fun _ => t); exact e

/-! ## At most three replicas: a pair is a majority -/

/-- Two tags at least `t` make the frontier of at most three replicas at least `t`. -/
theorem le_frontier_of_pair {n : Nat} (hn : n ≤ 3) {st : Fin n → PTag} {t : PTag} {w1 w2 : Fin n}
    (hne : w1 ≠ w2) (h1 : tagLe t (st w1)) (h2 : tagLe t (st w2)) : tagLe t (frontier n st) := by
  refine (le_frontier_iff (Fin.pos w1) st t).2 ?_
  have := two_le_qcard (p := fun i => tagLe t (st i)) hne h1 h2
  omega

/-- Two tags at most `t` make the frontier of at most three replicas at most `t`. -/
theorem frontier_le_of_pair {n : Nat} (hn : n ≤ 3) {st : Fin n → PTag} {t : PTag} {w1 w2 : Fin n}
    (hne : w1 ≠ w2) (h1 : tagLe (st w1) t) (h2 : tagLe (st w2) t) : tagLe (frontier n st) t := by
  refine frontier_le_of (Fin.pos w1) ?_
  have := two_le_qcard (p := fun i => tagLe (st i) t) hne h1 h2
  omega

/-! ## Three replicas -/

theorem frontier3_mem (st : Fin 3 → PTag) :
    frontier 3 st = st 0 ∨ frontier 3 st = st 1 ∨ frontier 3 st = st 2 := by
  obtain ⟨⟨i, hi⟩, e⟩ := frontier_mem (by decide) st
  rw [e]
  rcases i with _ | _ | _ | i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

theorem frontier3_mono {st st' : Fin 3 → PTag} (h0 : tagLe (st 0) (st' 0))
    (h1 : tagLe (st 1) (st' 1)) (h2 : tagLe (st 2) (st' 2)) :
    tagLe (frontier 3 st) (frontier 3 st') := by
  apply frontier_mono
  intro ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Two tags at least `t` make the frontier at least `t` (quorum). -/
theorem le_frontier3_of_two {st : Fin 3 → PTag} {t : PTag}
    (h : (tagLe t (st 0) ∧ tagLe t (st 1)) ∨ (tagLe t (st 0) ∧ tagLe t (st 2)) ∨
      (tagLe t (st 1) ∧ tagLe t (st 2))) :
    tagLe t (frontier 3 st) := by
  rw [le_frontier_iff (by decide), qcard_three]
  show 2 ≤ _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ite_true] <;>
    split <;> omega

/-- Two tags at most `t` make the frontier at most `t`. -/
theorem frontier3_le_of_two {st : Fin 3 → PTag} {t : PTag}
    (h : (tagLe (st 0) t ∧ tagLe (st 1) t) ∨ (tagLe (st 0) t ∧ tagLe (st 2) t) ∨
      (tagLe (st 1) t ∧ tagLe (st 2) t)) :
    tagLe (frontier 3 st) t := by
  apply frontier_le_of (by decide)
  rw [qcard_three]
  show 2 ≤ _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ite_true] <;>
    split <;> omega

theorem le_frontier3_of_pair {st : Fin 3 → PTag} {t : PTag} {w1 w2 : Fin 3} (hne : w1 ≠ w2)
    (h1 : tagLe t (st w1)) (h2 : tagLe t (st w2)) : tagLe t (frontier 3 st) :=
  (le_frontier_iff (by decide) st t).2
    (two_le_qcard_three (p := fun i => tagLe t (st i)) hne h1 h2)

theorem frontier3_le_of_pair {st : Fin 3 → PTag} {t : PTag} {w1 w2 : Fin 3} (hne : w1 ≠ w2)
    (h1 : tagLe (st w1) t) (h2 : tagLe (st w2) t) : tagLe (frontier 3 st) t :=
  frontier_le_of (by decide) (two_le_qcard_three (p := fun i => tagLe (st i) t) hne h1 h2)

end Perennial.gryff.proto
