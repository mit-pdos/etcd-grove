/-
Lean-first (no Rocq counterpart).

# Porcupine: a keyed model's history restricted to a key (2026-12-06)

A model is **keyed** (`Keyed M key proj`) when each operation names one key (`key a`; an operation
with none is never allowed), steps from a state's component at that key alone (`proj s k`), and
leaves the other keys' components unchanged: a register per key, as `examples/etcd/dist/leasetiming`'s
`Model()`. Then **a linearizable history's restriction to a key is linearizable**
(`linearizable_restrict`): the restriction of a linearization is one. This is the half of Herlihy and
Wing's locality (1990, Theorem 1) a checker that splits a history by key (porcupine's `Partition`)
needs for its verdict `Illegal` to mean the whole history is not linearizable; the other half (each
part linearizable makes the whole) is not needed here.
-/
module

public import Proof.github_com.anishathalye.porcupine.Theory

@[expose] public section

namespace Perennial
namespace github_com.anishathalye.porcupine
namespace Theory

variable {σ α K τ : Type} [DecidableEq K]

/-- **A keyed model** (see the file header). -/
structure Keyed (M : SeqModel σ α) (key : α → Option K) (proj : σ → K → τ) : Prop where
  nokey : ∀ s a, key a = none → M.step s a = none
  other : ∀ s s' a k k', M.step s a = some s' → key a = some k' → k ≠ k' → proj s' k = proj s k
  same : ∀ s t a k, key a = some k → proj s k = proj t k → ∀ s', M.step s a = some s' →
    ∃ t', M.step t a = some t' ∧ proj t' k = proj s' k

/-- The operations of key `k`. -/
def atKey (key : α → Option K) (k : K) (a : α) : Bool := decide (key a = some k)

/-- **`h` restricted to the key `k`**: its operations of key `k`, in order. -/
def restrict (key : α → Option K) (k : K) (h : List (Op α)) : List (Op α) :=
  h.filter (fun o => atKey key k o.val)

/-! ## Runs -/

theorem run_restrict {M : SeqModel σ α} {key : α → Option K} {proj : σ → K → τ}
    (hK : Keyed M key proj) (k : K) :
    ∀ (l : List α) (s t s' : σ), run M s l = some s' → proj s k = proj t k →
      ∃ t', run M t (l.filter (atKey key k)) = some t' ∧ proj t' k = proj s' k
  | [], s, t, s', hr, hp => by
    simp only [run, Option.some.injEq] at hr
    subst hr
    exact ⟨t, rfl, hp.symm⟩
  | a :: l, s, t, s', hr, hp => by
    simp only [run] at hr
    cases hs : M.step s a with
    | none => rw [hs] at hr; cases hr
    | some s1 =>
      rw [hs] at hr
      cases hk : key a with
      | none => rw [hK.nokey s a hk] at hs; cases hs
      | some k' =>
        by_cases e : k' = k
        · subst e
          obtain ⟨t1, ht1, hp1⟩ := hK.same s t a k' hk hp s1 hs
          obtain ⟨t', hr', hp'⟩ := run_restrict hK k' l s1 t1 s' hr hp1.symm
          refine ⟨t', ?_, hp'⟩
          have ha : atKey key k' a = true := by simp [atKey, hk]
          simp only [List.filter_cons, ha, ↓reduceIte, run, ht1]
          exact hr'
        · have hp1 : proj s1 k = proj s k := hK.other s s1 a k k' hs hk (Ne.symm e)
          obtain ⟨t', hr', hp'⟩ := run_restrict hK k l s1 t s' hr (hp1.trans hp)
          refine ⟨t', ?_, hp'⟩
          have ha : atKey key k a = false := by
            simp only [atKey, hk, Option.some.injEq, decide_eq_false_iff_not]; exact e
          simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
          exact hr'

/-! ## Indices -/

/-- Index `j` of `h`'s position in `restrict key k h` (the operations of key `k` before it). -/
def ridx (key : α → Option K) (k : K) (h : List (Op α)) (j : Nat) : Nat :=
  (h.take j).countP (fun o => atKey key k o.val)

theorem restrict_getElem? (key : α → Option K) (k : K) :
    ∀ (h : List (Op α)) (j : Nat) (o : Op α), h[j]? = some o → atKey key k o.val = true →
      (restrict key k h)[ridx key k h j]? = some o
  | [], j, o, hj, _ => by simp at hj
  | x :: h, 0, o, hj, ho => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp [restrict, ridx, ho]
  | x :: h, j + 1, o, hj, ho => by
    simp only [List.getElem?_cons_succ] at hj
    have ih := restrict_getElem? key k h j o hj ho
    unfold restrict ridx at *
    simp only [List.take_succ_cons, List.countP_cons, List.filter_cons]
    by_cases hx : atKey key k x.val = true
    · simp only [hx, ↓reduceIte, List.getElem?_cons_succ]; exact ih
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih

theorem ridx_surj (key : α → Option K) (k : K) :
    ∀ (h : List (Op α)) (i : Nat), i < (restrict key k h).length →
      ∃ j, j < h.length ∧ ∃ o, h[j]? = some o ∧ atKey key k o.val = true ∧ ridx key k h j = i
  | [], i, hi => by simp [restrict] at hi
  | x :: h, i, hi => by
    unfold restrict at hi
    by_cases hx : atKey key k x.val = true
    · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons] at hi
      cases i with
      | zero => exact ⟨0, by simp, x, rfl, hx, by simp [ridx]⟩
      | succ i =>
        obtain ⟨j, hj, o, ho, hk, he⟩ := ridx_surj key k h i (by unfold restrict; omega)
        refine ⟨j + 1, by simp; omega, o, by simpa using ho, hk, ?_⟩
        unfold ridx at he ⊢
        simp only [List.take_succ_cons, List.countP_cons, hx, ↓reduceIte, he]
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte] at hi
      obtain ⟨j, hj, o, ho, hk, he⟩ := ridx_surj key k h i (by unfold restrict; exact hi)
      refine ⟨j + 1, by simp; omega, o, by simpa using ho, hk, ?_⟩
      unfold ridx at he ⊢
      simp only [List.take_succ_cons, List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, he]

/-- `ridx` is strictly monotone on the operations of key `k`. -/
theorem ridx_lt (key : α → Option K) (k : K) (h : List (Op α)) {a b : Nat} (hab : a < b)
    {o : Op α} (ha : h[a]? = some o) (hk : atKey key k o.val = true) :
    ridx key k h a < ridx key k h b := by
  unfold ridx
  have e : h.take b = h.take a ++ (h.drop a).take (b - a) := by
    have := List.take_add (l := h) (i := a) (j := b - a)
    rw [show a + (b - a) = b by omega] at this
    exact this
  rw [e, List.countP_append]
  have hd : (h.drop a).take (b - a) = o :: (h.drop (a + 1)).take (b - a - 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 ha).1]
    obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.1 ha
    rw [hg, show b - a = (b - a - 1) + 1 by omega, List.take_succ_cons]
    simp
  rw [hd, List.countP_cons, if_pos hk]
  omega

theorem ridx_inj (key : α → Option K) (k : K) (h : List (Op α)) {a b : Nat}
    {oa ob : Op α} (ha : h[a]? = some oa) (hka : atKey key k oa.val = true)
    (hb : h[b]? = some ob) (hkb : atKey key k ob.val = true)
    (e : ridx key k h a = ridx key k h b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := ridx_lt key k h hlt ha hka; omega
  · exact heq
  · have := ridx_lt key k h hgt hb hkb; omega

/-! ## The restriction of a linearization -/

/-- **A linearizable history's restriction to a key is linearizable** (see the file header). -/
theorem linearizable_restrict {M : SeqModel σ α} {key : α → Option K} {proj : σ → K → τ}
    (hK : Keyed M key proj) (k : K) {h : List (Op α)} (hl : Linearizable M h) :
    Linearizable M (restrict key k h) := by
  obtain ⟨π, hnd, hmem, hrun, hpw⟩ := hl
  -- the indices of key `k`, in `π`'s order
  let P : Nat → Bool := fun j => match h[j]? with
    | some o => atKey key k o.val
    | none => false
  have hP : ∀ j, P j = true → ∃ o, h[j]? = some o ∧ atKey key k o.val = true := by
    intro j hj
    simp only [P] at hj
    split at hj
    · exact ⟨_, ‹_›, hj⟩
    · cases hj
  refine ⟨(π.filter P).map (ridx key k h), ?_, ?_, ?_, ?_⟩
  · -- distinct
    unfold List.Nodup
    rw [List.pairwise_map]
    apply (List.Pairwise.filter P hnd).imp_of_mem
    intro a b ha hb hne e
    obtain ⟨oa, hoa, hka⟩ := hP a (List.mem_filter.1 ha).2
    obtain ⟨ob, hob, hkb⟩ := hP b (List.mem_filter.1 hb).2
    exact hne (ridx_inj key k h hoa hka hob hkb e)
  · -- exactly the restriction's indices
    intro i
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨j, ⟨hj, hPj⟩, rfl⟩
      obtain ⟨o, ho, hk⟩ := hP j hPj
      exact ⟨(List.getElem?_eq_some_iff.1 (restrict_getElem? key k h j o ho hk)).1, id⟩
    · rintro ⟨hi, -⟩
      obtain ⟨j, hj, o, ho, hk, rfl⟩ := ridx_surj key k h i hi
      refine ⟨j, ⟨(hmem j).2 ⟨hj, id⟩, ?_⟩, rfl⟩
      simp only [P, ho]; exact hk
  · -- the model runs it
    have hv : vals (restrict key k h) ((π.filter P).map (ridx key k h)) =
        (vals h π).filter (atKey key k) := by
      have hall : ∀ j ∈ π, j < h.length := fun j hj => ((hmem j).1 hj).1
      clear hrun hpw hnd hmem
      induction π with
      | nil => rfl
      | cons j π ih =>
        have hj := hall j (by simp)
        obtain ⟨o, ho⟩ : ∃ o, h[j]? = some o := ⟨h[j], List.getElem?_eq_getElem hj⟩
        have ih' := ih (fun x hx => hall x (by simp [hx]))
        by_cases hk : atKey key k o.val = true
        · have hPj : P j = true := by simp only [P, ho]; exact hk
          simp only [List.filter_cons, hPj, ↓reduceIte, List.map_cons, vals, List.filterMap_cons,
            restrict_getElem? key k h j o ho hk, Option.map_some, ho] at ih' ⊢
          rw [if_pos hk]
          exact congrArg _ ih'
        · have hPj : P j = false := by simp only [P, ho]; simpa using hk
          simp only [List.filter_cons, hPj, Bool.false_eq_true, ↓reduceIte, vals,
            List.filterMap_cons, ho, Option.map_some] at ih' ⊢
          rw [if_neg hk]
          exact ih'
    rw [hv]
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hrun
    obtain ⟨t', ht', -⟩ := run_restrict hK k (vals h π) M.init M.init s' hs' rfl
    rw [ht']; rfl
  · -- real time
    rw [List.pairwise_map]
    apply (List.Pairwise.filter P hpw).imp_of_mem
    intro a b ha hb hn hprec
    apply hn
    obtain ⟨oa, hoa, hka⟩ := hP a (List.mem_filter.1 ha).2
    obtain ⟨ob, hob, hkb⟩ := hP b (List.mem_filter.1 hb).2
    obtain ⟨x, y, hx, hy, hlt⟩ := hprec
    rw [restrict_getElem? key k h b ob hob hkb] at hx
    rw [restrict_getElem? key k h a oa hoa hka] at hy
    cases hx; cases hy
    exact ⟨ob, oa, hob, hoa, hlt⟩

end Theory
end github_com.anishathalye.porcupine
end Perennial
