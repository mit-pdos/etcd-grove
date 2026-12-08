/-
Near-order of a list under a key, the pure vocabulary of the proof that `sort.Sort` (pdqsort) gives
a near-sorted output when its `Less` reads a clock (#90, the proof track `notes/sort-gap-proof.md`).

**Near-sorted within `d`** (`nearW f W d l`): every pair of positions `p < q` that `W` selects holds
`f l[p] ≤ f l[q] + d`. The "misorder" of a list (max over `p < q` of `f l[p] − f l[q]`) is at most
`d` exactly when `nearW f (fun _ _ => True) d l`, so a statement "for every `d`, `nearW … d l →
nearW … d l'`" is "the misorder of `l'` is at most that of `l`". `nearOn f d a b` selects the pairs
in `[a, b)`.

**The swap lemma** (`nearW_swapAdj`, `nearOn_swapAdj`, `nearSorted_swapAdj`): swapping a strictly
inverted adjacent pair (`f l[k+1] < f l[k]`) keeps every near-order whose pair selection does not
tell `k` from `k+1` when seen from a third position: the misorder of the whole list, of any range
containing both positions, and the cross relations a range has with what lies around it. The swap
is a permutation (`swapAdj_perm`). `insertionSort`'s and `partialInsertionSort`'s shifting loops
rest on it.

**Slack accounting** (`gapChain`, `gapSum_le`): the clock intervals `[u, v]` of sequential calls,
inside `[T0, T1]`, have gaps `v − u` summing to at most `T1 − T0`; as a step (`gapStep`), the form
a ghost cursor over the calls takes: spent slack `S ≤ t − T0` at cursor `t`, and a call at
`t ≤ u ≤ v` keeps `S + (v − u) ≤ v − T0`.

Pure: imports nothing but Lean's core.
-/
module

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace sortGap

variable {E : Type}

/-! ## Near-order -/

/-- The pairs `p < q` that `W` selects hold `f l[p] ≤ f l[q] + d`. -/
def nearW (f : E → Int) (W : Nat → Nat → Prop) (d : Int) (l : List E) : Prop :=
  ∀ (p q : Nat) (x y : E), p < q → W p q → l[p]? = some x → l[q]? = some y → f x ≤ f y + d

/-- Near-sorted within `d` on the positions `[a, b)`. -/
def nearOn (f : E → Int) (d : Int) (a b : Nat) (l : List E) : Prop :=
  nearW f (fun p q => a ≤ p ∧ q < b) d l

/-- Near-sorted within `d`: the misorder of the whole list is at most `d`. -/
def nearSorted (f : E → Int) (d : Int) (l : List E) : Prop :=
  nearW f (fun _ _ => True) d l

theorem nearW_mono {f : E → Int} {W W' : Nat → Nat → Prop} {d d' : Int} {l : List E}
    (h : nearW f W d l) (hW : ∀ p q, p < q → W' p q → W p q) (hd : d ≤ d') : nearW f W' d' l := by
  intro p q x y hpq hw hx hy
  have := h p q x y hpq (hW p q hpq hw) hx hy
  omega

theorem nearOn_mono {f : E → Int} {d d' : Int} {a b a' b' : Nat} {l : List E}
    (h : nearOn f d a b l) (ha : a ≤ a') (hb : b' ≤ b) (hd : d ≤ d') : nearOn f d' a' b' l :=
  nearW_mono h (fun _ _ _ hw => ⟨by omega, by omega⟩) hd

theorem nearSorted_nearOn {f : E → Int} {d : Int} {l : List E} (h : nearSorted f d l)
    (a b : Nat) : nearOn f d a b l :=
  nearW_mono h (fun _ _ _ _ => trivial) (Int.le_refl d)

theorem nearOn_nearSorted {f : E → Int} {d : Int} {l : List E} (h : nearOn f d 0 l.length l) :
    nearSorted f d l := by
  intro p q x y hpq _ hx hy
  have hq : q < l.length := by
    rcases Nat.lt_or_ge q l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hy; cases hy
  exact h p q x y hpq ⟨Nat.zero_le _, hq⟩ hx hy

/-- A range of at most one position is near-sorted within any `d`. -/
theorem nearOn_short {f : E → Int} {d : Int} {a b : Nat} {l : List E} (h : b ≤ a + 1) :
    nearOn f d a b l := by
  intro p q x y hpq hw _ _
  omega

/-! ## The swap lemma -/

/-- `l'` is `l` with the positions `k` and `k+1` (holding `x` and `y`) exchanged. -/
def IsSwapAdj (l l' : List E) (k : Nat) (x y : E) : Prop :=
  l[k]? = some x ∧ l[k+1]? = some y ∧ l'[k]? = some y ∧ l'[k+1]? = some x ∧
  ∀ p, p ≠ k → p ≠ k + 1 → l'[p]? = l[p]?

theorem isSwapAdj_set {l : List E} {k : Nat} {x y : E} (hx : l[k]? = some x)
    (hy : l[k+1]? = some y) : IsSwapAdj l ((l.set k y).set (k+1) x) k x y := by
  have hk1 : k + 1 < l.length := by
    rcases Nat.lt_or_ge (k+1) l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  refine ⟨hx, hy, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_self (by simp; omega)]
  · intro p h1 h2
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- As the sorter's `Swap(k+1, k)` leaves the list (`sorterAnySpec`: `Swap(i, j)` is
`(l.set i l[j]).set j l[i]`). -/
theorem isSwapAdj_set' {l : List E} {k : Nat} {x y : E} (hx : l[k]? = some x)
    (hy : l[k+1]? = some y) : IsSwapAdj l ((l.set (k+1) x).set k y) k x y := by
  have := isSwapAdj_set hx hy
  rwa [List.set_comm _ _ (by omega)] at this

/-- The swap of an adjacent pair is a permutation. -/
theorem swapAdj_perm {l : List E} {k : Nat} {x y : E} (hx : l[k]? = some x)
    (hy : l[k+1]? = some y) : l.Perm ((l.set k y).set (k+1) x) := by
  have hk1 : k + 1 < l.length := by
    rcases Nat.lt_or_ge (k+1) l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  have ex : l[k] = x := by rw [List.getElem?_eq_getElem (by omega)] at hx; exact Option.some.inj hx
  have ey : l[k+1] = y := by rw [List.getElem?_eq_getElem hk1] at hy; exact Option.some.inj hy
  have := List.set_set_perm (as := l) (i := k) (j := k+1) (by omega) hk1
  rw [ex, ey] at this
  exact this.symm

/-- **The swap lemma.** Exchanging a strictly inverted adjacent pair (`f y < f x`, `x` at `k`, `y`
at `k+1`) keeps every near-order whose selection `W` does not tell `k` from `k+1` as seen from any
other position. -/
theorem nearW_swapAdj {f : E → Int} {W : Nat → Nat → Prop} {d : Int} {l l' : List E} {k : Nat}
    {x y : E} (hsw : IsSwapAdj l l' k x y) (hlt : f y < f x)
    (hWl : ∀ p, p < k → (W p k ↔ W p (k+1)))
    (hWr : ∀ q, k + 1 < q → (W k q ↔ W (k+1) q))
    (h : nearW f W d l) : nearW f W d l' := by
  obtain ⟨hx, hy, hx', hy', hrest⟩ := hsw
  intro p q a b hpq hw ha hb
  by_cases hpk : p = k
  · subst hpk
    rw [hx'] at ha; cases ha
    by_cases hqk : q = p + 1
    · subst hqk
      rw [hy'] at hb; cases hb
      have := h p (p+1) x y (by omega) hw hx hy
      omega
    · rw [hrest q (by omega) hqk] at hb
      exact h (p+1) q y b (by omega) ((hWr q (by omega)).mp hw) hy hb
  by_cases hpk1 : p = k + 1
  · subst hpk1
    rw [hy'] at ha; cases ha
    rw [hrest q (by omega) (by omega)] at hb
    exact h k q x b (by omega) ((hWr q (by omega)).mpr hw) hx hb
  rw [hrest p hpk hpk1] at ha
  by_cases hqk : q = k
  · subst hqk
    rw [hx'] at hb; cases hb
    exact h p (q+1) a y (by omega) ((hWl p hpq).mp hw) ha hy
  by_cases hqk1 : q = k + 1
  · subst hqk1
    rw [hy'] at hb; cases hb
    exact h p k a x (by omega) ((hWl p (by omega)).mpr hw) ha hx
  rw [hrest q hqk hqk1] at hb
  exact h p q a b hpq hw ha hb

/-- The swap lemma on a range containing both positions. -/
theorem nearOn_swapAdj {f : E → Int} {d : Int} {a b : Nat} {l l' : List E} {k : Nat} {x y : E}
    (hsw : IsSwapAdj l l' k x y) (hlt : f y < f x) (hak : a ≤ k) (hkb : k + 1 < b)
    (h : nearOn f d a b l) : nearOn f d a b l' :=
  nearW_swapAdj hsw hlt (fun p _ => ⟨fun ⟨h1, _⟩ => ⟨h1, hkb⟩, fun ⟨h1, _⟩ => ⟨h1, by omega⟩⟩)
    (fun q _ => ⟨fun ⟨_, h2⟩ => ⟨by omega, h2⟩, fun ⟨_, h2⟩ => ⟨hak, h2⟩⟩) h

/-- The swap lemma on the whole list: the misorder does not increase. -/
theorem nearSorted_swapAdj {f : E → Int} {d : Int} {l l' : List E} {k : Nat} {x y : E}
    (hsw : IsSwapAdj l l' k x y) (hlt : f y < f x) (h : nearSorted f d l) : nearSorted f d l' :=
  nearW_swapAdj hsw hlt (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) h

/-- The swap lemma on the pairs that cross into `[a, b)` from below (`p < a ≤ q < b`: what lies
left of a range against the range, `pdqsort`'s predecessor relation), for a swap inside the range
or wholly below it. -/
theorem nearW_cross_swapAdj {f : E → Int} {d : Int} {a b : Nat} {l l' : List E} {k : Nat}
    {x y : E} (hsw : IsSwapAdj l l' k x y) (hlt : f y < f x) (hk : a ≤ k ∨ k + 1 < a)
    (hkb : k + 1 < b ∨ b ≤ k)
    (h : nearW f (fun p q => p < a ∧ a ≤ q ∧ q < b) d l) :
    nearW f (fun p q => p < a ∧ a ≤ q ∧ q < b) d l' :=
  nearW_swapAdj hsw hlt (fun p _ => by omega) (fun q _ => by omega) h

/-! ## Undone blocks: `pdqsort`'s global invariant

`undoneW U p q`: no interval of `U` (the ranges not yet sorted: `[lo, hi)` pairs, pairwise
disjoint) holds both positions. `nearW f (undoneW U) d L` is `pdqsort`'s invariant: every pair
but those inside one unsorted range is within `d`. **Any** swap of a strictly inverted adjacent
pair keeps it (`nearW_undone_swapAdj`), inside a range, across a range's boundary, or in the sorted
part: so `partialInsertionSort`'s shift loop may cross below its range (`notes/sort-gap-proof.md`). -/

/-- No interval of `U` holds both `p` and `q`. -/
def undoneW (U : List (Nat × Nat)) (p q : Nat) : Prop :=
  ∀ I ∈ U, ¬ (I.1 ≤ p ∧ q < I.2)

/-- The intervals of `U` are pairwise disjoint. -/
def UDisjoint (U : List (Nat × Nat)) : Prop :=
  ∀ I ∈ U, ∀ J ∈ U, ∀ k, I.1 ≤ k → k < I.2 → J.1 ≤ k → k < J.2 → I = J

/-- **The swap lemma for undone blocks.** -/
theorem nearW_undone_swapAdj {f : E → Int} {U : List (Nat × Nat)} {d : Int} {l l' : List E}
    {k : Nat} {x y : E} (hU : UDisjoint U) (hsw : IsSwapAdj l l' k x y) (hlt : f y < f x)
    (hd : 0 ≤ d) (h : nearW f (undoneW U) d l) : nearW f (undoneW U) d l' := by
  by_cases hin : ∃ I ∈ U, I.1 ≤ k ∧ k + 1 < I.2
  · obtain ⟨I, hI, hI1, hI2⟩ := hin
    refine nearW_swapAdj hsw hlt (fun p hp => ⟨fun hw J hJ hc => ?_, fun hw J hJ hc => ?_⟩)
      (fun q hq => ⟨fun hw J hJ hc => ?_, fun hw J hJ hc => ?_⟩) h
    · exact hw J hJ ⟨hc.1, by omega⟩
    · have := hU I hI J hJ k hI1 (by omega) (by omega) (by omega)
      subst this
      exact hw I hI ⟨hc.1, hI2⟩
    · have := hU I hI J hJ (k + 1) (by omega) hI2 (by omega) (by omega)
      subst this
      exact hw I hI ⟨hI1, hc.2⟩
    · exact hw J hJ ⟨by omega, hc.2⟩
  · have hno : ∀ p q, p ≤ k → k + 1 ≤ q → undoneW U p q := by
      intro p q hp hq J hJ hc
      exact hin ⟨J, hJ, by omega, by omega⟩
    obtain ⟨hx, hy, hx', hy', hrest⟩ := hsw
    intro p q a b hpq hw ha hb
    by_cases hpk : p = k
    · subst hpk
      rw [hx'] at ha; cases ha
      by_cases hqk : q = p + 1
      · subst hqk; rw [hy'] at hb; cases hb; omega
      · rw [hrest q (by omega) hqk] at hb
        have := h p q x b (by omega) (hno p q (by omega) (by omega)) hx hb
        omega
    by_cases hpk1 : p = k + 1
    · subst hpk1
      rw [hy'] at ha; cases ha
      rw [hrest q (by omega) (by omega)] at hb
      exact h k q x b (by omega) (hno k q (by omega) (by omega)) hx hb
    rw [hrest p hpk hpk1] at ha
    by_cases hqk : q = k
    · subst hqk
      rw [hx'] at hb; cases hb
      exact h p (q + 1) a y (by omega) (hno p (q + 1) (by omega) (by omega)) ha hy
    by_cases hqk1 : q = k + 1
    · subst hqk1
      rw [hy'] at hb; cases hb
      have := h p (k + 1) a y (by omega) (hno p (k + 1) (by omega) (by omega)) ha hy
      omega
    rw [hrest q hqk hqk1] at hb
    exact h p q a b hpq hw ha hb

/-! ## `insertionSort`'s inner loop

`for j := i; j > a && data.Less(j, j-1); j-- { data.Swap(j, j-1) }`, inserting `z` (at `j`) into
the prefix `[a, i)`, near-sorted within `D`. The invariant (`insInv`): the pairs of `[a, i]` not
involving `j` hold within `D`, and `z` is within `D` of everything after it. A swap answers `true`,
so costs no slack (`insInv_swap`); the stopping `Less` answers `false`, its gap `g` added once
(`insInv_stop`). -/

/-- `insertionSort`'s inner-loop invariant at `j`, inserting into `[a, i]`. -/
def insInv (f : E → Int) (D : Int) (a i j : Nat) (L : List E) : Prop :=
  (∀ p q x y, a ≤ p → p < q → q ≤ i → p ≠ j → q ≠ j → L[p]? = some x → L[q]? = some y →
    f x ≤ f y + D) ∧
  (∀ q x y, j < q → q ≤ i → L[j]? = some x → L[q]? = some y → f x ≤ f y + D)

theorem insInv_init {f : E → Int} {D : Int} {a i : Nat} {L : List E} (h : nearOn f D a i L) :
    insInv f D a i i L :=
  ⟨fun p q x y hap hpq hqi _ hqj hx hy => h p q x y hpq ⟨hap, by omega⟩ hx hy,
   fun q _ _ hjq hqi _ _ => absurd hqi (by omega)⟩

/-- `data.Swap(j, j-1)` after `Less(j, j-1)` answered `true` (`f z < f w`), with `j = k+1`. -/
theorem insInv_swap {f : E → Int} {D : Int} {a i k : Nat} {L L' : List E} {w z : E}
    (hD : 0 ≤ D) (hsw : IsSwapAdj L L' k w z) (hlt : f z < f w) (hak : a ≤ k) (hki : k + 1 ≤ i)
    (h : insInv f D a i (k+1) L) : insInv f D a i k L' := by
  obtain ⟨hw, hz, hz', hw', hrest⟩ := hsw
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro p q x y hap hpq hqi hpk hqk hx hy
    by_cases hp1 : p = k + 1
    · subst hp1
      rw [hw'] at hx; cases hx
      rw [hrest q hqk (by omega)] at hy
      exact h1 k q w y (by omega) (by omega) hqi (by omega) (by omega) hw hy
    rw [hrest p hpk hp1] at hx
    by_cases hq1 : q = k + 1
    · subst hq1
      rw [hw'] at hy; cases hy
      exact h1 p k x w hap (by omega) (by omega) (by omega) (by omega) hx hw
    rw [hrest q hqk hq1] at hy
    exact h1 p q x y hap hpq hqi (by omega) hq1 hx hy
  · intro q x y hkq hqi hx hy
    rw [hz'] at hx; cases hx
    by_cases hq1 : q = k + 1
    · subst hq1
      rw [hw'] at hy; cases hy
      omega
    rw [hrest q (by omega) hq1] at hy
    exact h2 q z y (by omega) hqi hz hy

/-- The loop stops at `j`: at `j = a`, or after `Less(j, j-1)` answered `false` with gap `g`
(`f w ≤ f z + g`, `w` at `j-1`, `z` at `j`). The range `[a, i]` is then near-sorted within
`D + g` (`0 ≤ D`: the slack spent so far). -/
theorem insInv_stop {f : E → Int} {D g : Int} {a i j : Nat} {L : List E} (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hj : a ≤ j) (hji : j ≤ i)
    (hstop : j = a ∨ ∃ w z, L[j-1]? = some w ∧ L[j]? = some z ∧ f w ≤ f z + g)
    (h : insInv f D a i j L) : nearOn f (D + g) a (i+1) L := by
  obtain ⟨h1, h2⟩ := h
  intro p q x y hpq ⟨hap, hqi⟩ hx hy
  by_cases hpj : p = j
  · subst hpj
    have := h2 q x y hpq (by omega) hx hy
    omega
  by_cases hqj : q = j
  · subst hqj
    rcases hstop with rfl | ⟨w, z, hw, hz, hwz⟩
    · omega
    rw [hy] at hz; cases hz
    by_cases hp1 : p = q - 1
    · subst hp1
      rw [hx] at hw; cases hw
      omega
    have := h1 p (q-1) x w hap (by omega) (by omega) hpj (by omega) hx hw
    omega
  have := h1 p q x y hap hpq (by omega) hpj hqj hx hy
  omega

theorem insInv_mono {f : E → Int} {D D' : Int} {a i j : Nat} {L : List E} (hD : D ≤ D')
    (h : insInv f D a i j L) : insInv f D' a i j L :=
  ⟨fun p q x y h1 h2 h3 h4 h5 hx hy => by have := h.1 p q x y h1 h2 h3 h4 h5 hx hy; omega,
   fun q x y h1 h2 hx hy => by have := h.2 q x y h1 h2 hx hy; omega⟩

/-! ## Permutations inside a range

`SwapsOn a b l l'`: `l'` is `l` after swaps of positions in `[a, b)`, each as the sorter's `Swap`
leaves the list (`(l.set i l[j]).set j l[i]`). What lies outside `[a, b)` is unchanged
(`SwapsOn.outside`), every element of the range comes from the range (`SwapsOn.mem`), so a relation
between the range and anything outside it survives (`SwapsOn.forall`, `SwapsOn.nearW_cross`). -/

inductive SwapsOn (a b : Nat) : List E → List E → Prop
  | refl (l : List E) : SwapsOn a b l l
  | step {l l' : List E} (i j : Nat) (x y : E) : SwapsOn a b l l' → a ≤ i → i < b → a ≤ j →
      j < b → l'[i]? = some x → l'[j]? = some y → SwapsOn a b l ((l'.set i y).set j x)

theorem SwapsOn.trans {a b : Nat} {l l' l'' : List E} (h1 : SwapsOn a b l l')
    (h2 : SwapsOn a b l' l'') : SwapsOn a b l l'' := by
  induction h2 with
  | refl => exact h1
  | step i j x y _ hi1 hi2 hj1 hj2 hx hy ih => exact .step i j x y ih hi1 hi2 hj1 hj2 hx hy

theorem SwapsOn.mono {a b a' b' : Nat} {l l' : List E} (h : SwapsOn a b l l') (ha : a' ≤ a)
    (hb : b ≤ b') : SwapsOn a' b' l l' := by
  induction h with
  | refl => exact .refl _
  | step i j x y _ hi1 hi2 hj1 hj2 hx hy ih =>
    exact .step i j x y ih (by omega) (by omega) (by omega) (by omega) hx hy

theorem SwapsOn.single {a b : Nat} {l : List E} (i j : Nat) (x y : E) (hi1 : a ≤ i) (hi2 : i < b)
    (hj1 : a ≤ j) (hj2 : j < b) (hx : l[i]? = some x) (hy : l[j]? = some y) :
    SwapsOn a b l ((l.set i y).set j x) :=
  .step i j x y (.refl l) hi1 hi2 hj1 hj2 hx hy

theorem lt_length_of_some {l : List E} {i : Nat} {x : E} (h : l[i]? = some x) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem SwapsOn.perm {a b : Nat} {l l' : List E} (h : SwapsOn a b l l') : l.Perm l' := by
  induction h with
  | refl => exact List.Perm.refl _
  | @step l1 i j x y _ _ _ _ _ hx hy ih =>
    have hi := lt_length_of_some hx
    have hj := lt_length_of_some hy
    have ex : l1[i] = x := by rw [List.getElem?_eq_getElem hi] at hx; exact Option.some.inj hx
    have ey : l1[j] = y := by rw [List.getElem?_eq_getElem hj] at hy; exact Option.some.inj hy
    have := List.set_set_perm (as := l1) hi hj
    rw [ex, ey] at this
    exact ih.trans this.symm

theorem SwapsOn.length {a b : Nat} {l l' : List E} (h : SwapsOn a b l l') :
    l'.length = l.length :=
  h.perm.length_eq.symm

theorem SwapsOn.outside {a b : Nat} {l l' : List E} (h : SwapsOn a b l l') {p : Nat}
    (hp : p < a ∨ b ≤ p) : l'[p]? = l[p]? := by
  induction h with
  | refl => rfl
  | step i j x y _ hi1 hi2 hj1 hj2 _ _ ih =>
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ih]

theorem SwapsOn.mem {a b : Nat} {l l' : List E} (h : SwapsOn a b l l') {q : Nat} {z : E}
    (hq1 : a ≤ q) (hq2 : q < b) (hz : l'[q]? = some z) :
    ∃ q', a ≤ q' ∧ q' < b ∧ l[q']? = some z := by
  induction h generalizing q z with
  | refl => exact ⟨q, hq1, hq2, hz⟩
  | step i j x y _ hi1 hi2 hj1 hj2 hx hy ih =>
    have hi := lt_length_of_some hx
    by_cases hqj : q = j
    · subst hqj
      rw [List.getElem?_set_self (by simp; exact lt_length_of_some hy)] at hz
      cases hz
      exact ih hi1 hi2 hx
    rw [List.getElem?_set_ne (Ne.symm hqj)] at hz
    by_cases hqi : q = i
    · subst hqi
      rw [List.getElem?_set_self hi] at hz
      cases hz
      exact ih hj1 hj2 hy
    rw [List.getElem?_set_ne (Ne.symm hqi)] at hz
    exact ih hq1 hq2 hz

/-- A property of every element of `[a, b)` survives a permutation inside the range. -/
theorem SwapsOn.forall {a b : Nat} {l l' : List E} (h : SwapsOn a b l l') {P : E → Prop}
    (hP : ∀ q z, a ≤ q → q < b → l[q]? = some z → P z) :
    ∀ q z, a ≤ q → q < b → l'[q]? = some z → P z := by
  intro q z hq1 hq2 hz
  obtain ⟨q', h1, h2, h3⟩ := h.mem hq1 hq2 hz
  exact hP q' z h1 h2 h3

/-- Cross relations survive a permutation inside `[a, b)`: the selected pairs never have both
positions in the range, and the selection does not tell the range's positions apart. -/
theorem SwapsOn.nearW_cross {f : E → Int} {d : Int} {a b : Nat} {l l' : List E}
    (h : SwapsOn a b l l') {W : Nat → Nat → Prop}
    (hW : ∀ p q, p < q → W p q → ¬ (a ≤ p ∧ q < b))
    (hWl : ∀ p q q', p < a → a ≤ q → q < b → a ≤ q' → q' < b → W p q → W p q')
    (hWr : ∀ p p' q, b ≤ q → a ≤ p → p < b → a ≤ p' → p' < b → W p q → W p' q)
    (hl : nearW f W d l) : nearW f W d l' := by
  intro p q x y hpq hw hx hy
  have hnot := hW p q hpq hw
  by_cases hpa : p < a
  · rw [h.outside (Or.inl hpa)] at hx
    by_cases hqr : a ≤ q ∧ q < b
    · obtain ⟨q', h1, h2, h3⟩ := h.mem hqr.1 hqr.2 hy
      exact hl p q' x y (by omega) (hWl p q q' hpa hqr.1 hqr.2 h1 h2 hw) hx h3
    · rw [h.outside (by omega)] at hy
      exact hl p q x y hpq hw hx hy
  · by_cases hpb : b ≤ p
    · rw [h.outside (Or.inr hpb)] at hx
      rw [h.outside (Or.inr (by omega))] at hy
      exact hl p q x y hpq hw hx hy
    · have hqb : b ≤ q := by omega
      rw [h.outside (Or.inr hqb)] at hy
      obtain ⟨p', h1, h2, h3⟩ := h.mem (by omega) (by omega) hx
      exact hl p' q x y (by omega) (hWr p p' q hqb (by omega) (by omega) h1 h2 hw) h3 hy

/-! ## `partition`'s loop

The pivot `P` at `a`; `[a+1, i)` strictly below it (`true` answers of `Less(i, a)`), `(j, b)` at
least `key P − D` (`false` answers of `Less(j, a)`, `D` the slack of the calls so far). -/

/-- `partition`'s invariant. -/
def gpart (key : E → Int) (P : E) (D : Int) (a b i j : Nat) (L : List E) : Prop :=
  L[a]? = some P ∧
  (∀ q z, a + 1 ≤ q → q < i → L[q]? = some z → key z < key P) ∧
  (∀ q z, j < q → q < b → L[q]? = some z → key P ≤ key z + D)

theorem gpart_mono {key : E → Int} {P : E} {D D' : Int} {a b i j : Nat} {L : List E}
    (hD : D ≤ D') (h : gpart key P D a b i j L) : gpart key P D' a b i j L :=
  ⟨h.1, h.2.1, fun q z h1 h2 hz => by have := h.2.2 q z h1 h2 hz; omega⟩

theorem gpart_adv_i {key : E → Int} {P z : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpart key P D a b i j L) (hz : L[i]? = some z) (hlt : key z < key P) :
    gpart key P D a b (i + 1) j L := by
  refine ⟨h.1, fun q w h1 h2 hw => ?_, h.2.2⟩
  by_cases hq : q = i
  · subst hq; rw [hz] at hw; cases hw; exact hlt
  · exact h.2.1 q w h1 (by omega) hw

theorem gpart_adv_j {key : E → Int} {P z : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpart key P D a b i (j + 1) L) (hz : L[j+1]? = some z) (hle : key P ≤ key z + D) :
    gpart key P D a b i j L := by
  refine ⟨h.1, h.2.1, fun q w h1 h2 hw => ?_⟩
  by_cases hq : q = j + 1
  · subst hq; rw [hz] at hw; cases hw; exact hle
  · exact h.2.2 q w (by omega) h2 hw

/-- `Swap(i, j); i++; j--` (`j = j' + 1`), the first loop stopped at `xi` (`key P ≤ key xi + D`),
the second at `xj` (`key xj < key P`). -/
theorem gpart_swap {key : E → Int} {P xi xj : E} {D : Int} {a b i j' : Nat} {L : List E}
    (h : gpart key P D a b i (j' + 1) L) (hai : a + 1 ≤ i) (hij : i ≤ j' + 1)
    (hxi : L[i]? = some xi) (hxj : L[j'+1]? = some xj) (hPi : key P ≤ key xi + D)
    (hjP : key xj < key P) : gpart key P D a b (i + 1) j' ((L.set i xj).set (j'+1) xi) := by
  have hj := lt_length_of_some hxj
  refine ⟨?_, fun q w h1 h2 hw => ?_, fun q w h1 h2 hw => ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h.1
  · by_cases hq : q = j' + 1
    · subst hq
      rw [List.getElem?_set_self (by simp; omega)] at hw; cases hw
      have hii : i = j' + 1 := by omega
      subst hii
      rw [hxi] at hxj; cases hxj; exact hjP
    rw [List.getElem?_set_ne (Ne.symm hq)] at hw
    by_cases hqi : q = i
    · subst hqi
      rw [List.getElem?_set_self (by omega)] at hw; cases hw; exact hjP
    rw [List.getElem?_set_ne (Ne.symm hqi)] at hw
    exact h.2.1 q w h1 (by omega) hw
  · by_cases hq : q = j' + 1
    · subst hq
      rw [List.getElem?_set_self (by simp; omega)] at hw; cases hw; exact hPi
    rw [List.getElem?_set_ne (Ne.symm hq)] at hw
    by_cases hqi : q = i
    · subst hqi
      rw [List.getElem?_set_self (by omega)] at hw; cases hw
      have hii : q = j' + 1 := by omega
      exact absurd hii hq
    rw [List.getElem?_set_ne (Ne.symm hqi)] at hw
    exact h.2.2 q w (by omega) h2 hw

/-- `Swap(j, a); return j`: the pivot at `j`, `[a, j)` strictly below it, `(j, b)` within `D`
above. -/
theorem gpart_finish {key : E → Int} {P xj : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpart key P D a b i j L) (haj : a ≤ j) (hji : j < i) (hxj : L[j]? = some xj) :
    ((L.set j P).set a xj)[j]? = some P ∧
    (∀ q z, a ≤ q → q < j → ((L.set j P).set a xj)[q]? = some z → key z < key P) ∧
    (∀ q z, j < q → q < b → ((L.set j P).set a xj)[q]? = some z → key P ≤ key z + D) := by
  have hj := lt_length_of_some hxj
  have hP := h.1
  refine ⟨?_, fun q z h1 h2 hz => ?_, fun q z h1 h2 hz => ?_⟩
  · by_cases hja : j = a
    · subst hja; rw [List.getElem?_set_self (by simp; omega)]; rw [hP] at hxj; exact hxj.symm
    rw [List.getElem?_set_ne (Ne.symm hja) , List.getElem?_set_self (by omega)]
  · by_cases hqa : q = a
    · subst hqa
      rw [List.getElem?_set_self (by simp; omega)] at hz; cases hz
      exact h.2.1 j _ (by omega) hji hxj
    rw [List.getElem?_set_ne (Ne.symm hqa), List.getElem?_set_ne (by omega)] at hz
    exact h.2.1 q z (by omega) (by omega) hz
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hz
    exact h.2.2 q z h1 h2 hz

/-! ## Slack accounting -/

/-- Sequential calls' clock intervals `[u, v]`, in order, inside `[T0, T1]`: `T0 ≤ u₁ ≤ v₁ ≤ u₂ ≤ …
≤ vₙ ≤ T1`. -/
def gapChain : Int → Int → List (Int × Int) → Prop
  | t0, t1, [] => t0 ≤ t1
  | t0, t1, (u, v) :: cs => t0 ≤ u ∧ u ≤ v ∧ gapChain v t1 cs

/-- The calls' total gap `Σ (v − u)`. -/
def gapSum : List (Int × Int) → Int
  | [] => 0
  | (u, v) :: cs => (v - u) + gapSum cs

/-- Disjoint call intervals inside `[T0, T1]` have gaps summing to at most `T1 − T0`. -/
theorem gapSum_le : ∀ {t0 t1 : Int} {cs : List (Int × Int)}, gapChain t0 t1 cs →
    gapSum cs ≤ t1 - t0
  | _, _, [], h => by simp only [gapChain] at h; simp only [gapSum]; omega
  | _, _, (u, v) :: cs, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have := gapSum_le h3
    simp only [gapSum]
    omega

theorem gapSum_nonneg : ∀ {t0 t1 : Int} {cs : List (Int × Int)}, gapChain t0 t1 cs →
    0 ≤ gapSum cs
  | _, _, [], _ => by simp [gapSum]
  | _, _, (u, v) :: cs, h => by
    obtain ⟨_, h2, h3⟩ := h
    have := gapSum_nonneg h3
    simp only [gapSum]
    omega

/-- The gaps of some of the calls (a chain of distinct calls, a sublist) sum to at most all the
calls' gaps. -/
theorem gapSum_sublist {cs cs' : List (Int × Int)} (hs : cs'.Sublist cs)
    (hnn : ∀ c ∈ cs, c.1 ≤ c.2) : gapSum cs' ≤ gapSum cs := by
  induction hs with
  | slnil => exact Int.le_refl _
  | cons c _ ih =>
    obtain ⟨u, v⟩ := c
    have := hnn (u, v) (List.mem_cons_self ..)
    have := ih (fun c hc => hnn c (List.mem_cons_of_mem _ hc))
    simp only [gapSum] at *
    omega
  | cons_cons c _ ih =>
    obtain ⟨u, v⟩ := c
    have := ih (fun c hc => hnn c (List.mem_cons_of_mem _ hc))
    simp only [gapSum] at *
    omega

theorem gapChain_mem_le {t0 t1 : Int} : ∀ {cs : List (Int × Int)}, gapChain t0 t1 cs →
    ∀ c ∈ cs, c.1 ≤ c.2 := by
  intro cs
  induction cs generalizing t0 with
  | nil => intro _ c hc; cases hc
  | cons c cs ih =>
    obtain ⟨u, v⟩ := c
    intro h c' hc'
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact h2
    · exact ih h3 c' hc'

/-- The step form, for a ghost cursor `t` over the calls: slack `S` spent so far within the time
elapsed (`S ≤ t − T0`), a call at `t ≤ u ≤ v` keeps it so with the cursor at `v`. -/
theorem gapStep {T0 t u v S : Int} (hS : S ≤ t - T0) (htu : t ≤ u) (huv : u ≤ v) :
    S + (v - u) ≤ v - T0 ∧ t ≤ v := by
  omega

/-! ## `partitionEqual`'s loop

The pivot `P` at `a`; `[a+1, i)` at most `D` above it, `key ≤ key P + D` (`false` answers of
`Less(a, i)`), `(j, b)` strictly above it (`true` answers of `Less(a, j)`). -/

/-- `partitionEqual`'s invariant. -/
def gpeq (key : E → Int) (P : E) (D : Int) (a b i j : Nat) (L : List E) : Prop :=
  L[a]? = some P ∧
  (∀ q z, a + 1 ≤ q → q < i → L[q]? = some z → key z ≤ key P + D) ∧
  (∀ q z, j < q → q < b → L[q]? = some z → key P < key z)

theorem gpeq_mono {key : E → Int} {P : E} {D D' : Int} {a b i j : Nat} {L : List E}
    (hD : D ≤ D') (h : gpeq key P D a b i j L) : gpeq key P D' a b i j L :=
  ⟨h.1, fun q z h1 h2 hz => by have := h.2.1 q z h1 h2 hz; omega, h.2.2⟩

theorem gpeq_adv_i {key : E → Int} {P z : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpeq key P D a b i j L) (hz : L[i]? = some z) (hle : key z ≤ key P + D) :
    gpeq key P D a b (i + 1) j L := by
  refine ⟨h.1, fun q w h1 h2 hw => ?_, h.2.2⟩
  by_cases hq : q = i
  · subst hq; rw [hz] at hw; cases hw; exact hle
  · exact h.2.1 q w h1 (by omega) hw

theorem gpeq_adv_j {key : E → Int} {P z : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpeq key P D a b i (j + 1) L) (hz : L[j+1]? = some z) (hlt : key P < key z) :
    gpeq key P D a b i j L := by
  refine ⟨h.1, h.2.1, fun q w h1 h2 hw => ?_⟩
  by_cases hq : q = j + 1
  · subst hq; rw [hz] at hw; cases hw; exact hlt
  · exact h.2.2 q w (by omega) h2 hw

theorem gpeq_swap {key : E → Int} {P xi xj : E} {D : Int} {a b i j' : Nat} {L : List E}
    (h : gpeq key P D a b i (j' + 1) L) (hai : a + 1 ≤ i) (hij : i ≤ j' + 1)
    (hxi : L[i]? = some xi) (hxj : L[j'+1]? = some xj) (hPi : key P < key xi)
    (hjP : key xj ≤ key P + D) : gpeq key P D a b (i + 1) j' ((L.set i xj).set (j'+1) xi) := by
  have hj := lt_length_of_some hxj
  refine ⟨?_, fun q w h1 h2 hw => ?_, fun q w h1 h2 hw => ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h.1
  · by_cases hq : q = j' + 1
    · subst hq
      rw [List.getElem?_set_self (by simp; omega)] at hw; cases hw
      have hii : i = j' + 1 := by omega
      subst hii
      rw [hxi] at hxj; cases hxj; exact hjP
    rw [List.getElem?_set_ne (Ne.symm hq)] at hw
    by_cases hqi : q = i
    · subst hqi
      rw [List.getElem?_set_self (by omega)] at hw; cases hw; exact hjP
    rw [List.getElem?_set_ne (Ne.symm hqi)] at hw
    exact h.2.1 q w h1 (by omega) hw
  · by_cases hq : q = j' + 1
    · subst hq
      rw [List.getElem?_set_self (by simp; omega)] at hw; cases hw; exact hPi
    rw [List.getElem?_set_ne (Ne.symm hq)] at hw
    by_cases hqi : q = i
    · subst hqi
      rw [List.getElem?_set_self (by omega)] at hw; cases hw
      exact absurd (show q = j' + 1 by omega) hq
    rw [List.getElem?_set_ne (Ne.symm hqi)] at hw
    exact h.2.2 q w (by omega) h2 hw

theorem gpeq_finish {key : E → Int} {P : E} {D : Int} {a b i j : Nat} {L : List E}
    (h : gpeq key P D a b i j L) (hD : 0 ≤ D) (hji : j < i) :
    (∀ q z, a ≤ q → q < i → L[q]? = some z → key z ≤ key P + D) ∧
    (∀ q z, i ≤ q → q < b → L[q]? = some z → key P < key z) := by
  refine ⟨fun q z h1 h2 hz => ?_, fun q z h1 h2 hz => h.2.2 q z (by omega) h2 hz⟩
  by_cases hq : q = a
  · subst hq; rw [h.1] at hz; cases hz; omega
  · exact h.2.1 q z (by omega) h2 hz

/-! ## Composing local helper posts into the global invariant -/

theorem nearW_undone_mono {f : E → Int} {U : List (Nat × Nat)} {d d' : Int} {l : List E}
    (h : nearW f (undoneW U) d l) (hd : d ≤ d') : nearW f (undoneW U) d' l :=
  nearW_mono h (fun _ _ _ hw => hw) hd

/-- (i) A permutation inside an unsorted range `[a, b) ∈ U` keeps the global invariant. -/
theorem nearW_undone_swapsOn {f : E → Int} {U : List (Nat × Nat)} {d : Int} {a b : Nat}
    {l l' : List E} (hU : UDisjoint U) (hab : (a, b) ∈ U) (hsw : SwapsOn a b l l')
    (h : nearW f (undoneW U) d l) : nearW f (undoneW U) d l' := by
  refine hsw.nearW_cross (fun p q _ hw hc => hw (a, b) hab hc) ?_ ?_ h
  · intro p q q' hp hq1 hq2 hq1' hq2' _ J hJ hc
    have := hU J hJ (a, b) hab q' (by omega) hc.2 hq1' hq2'
    subst this
    simp at hc; omega
  · intro p p' q hq hp1 hp2 hp1' hp2' _ J hJ hc
    have := hU J hJ (a, b) hab p' hc.1 (by omega) hp1' hp2'
    subst this
    simp at hc; omega

/-- (ii) A sorted range leaves `U`. -/
theorem nearW_undone_done {f : E → Int} {U : List (Nat × Nat)} {d : Int} {a b : Nat}
    {l : List E} (h : nearW f (undoneW ((a, b) :: U)) d l) (hs : nearOn f d a b l) :
    nearW f (undoneW U) d l := by
  intro p q x y hpq hw hx hy
  by_cases hin : a ≤ p ∧ q < b
  · exact hs p q x y hpq hin hx hy
  · refine h p q x y hpq ?_ hx hy
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact hin
    · exact hw I hI

/-- (ii) `partition`'s post splits `[a, b)` into `[a, mid)` and `[mid+1, b)` around the pivot. -/
theorem nearW_undone_split {f : E → Int} {U : List (Nat × Nat)} {d : Int} {a b mid : Nat}
    {l : List E} {P : E} (hd : 0 ≤ d) (h : nearW f (undoneW ((a, b) :: U)) d l)
    (hm1 : a ≤ mid) (hm2 : mid < b) (hP : l[mid]? = some P)
    (hlt : ∀ q z, a ≤ q → q < mid → l[q]? = some z → f z < f P)
    (hge : ∀ q z, mid < q → q < b → l[q]? = some z → f P ≤ f z + d) :
    nearW f (undoneW ((a, mid) :: (mid + 1, b) :: U)) d l := by
  intro p q x y hpq hw hx hy
  by_cases hin : a ≤ p ∧ q < b
  · have hn1 := hw (a, mid) (by simp)
    have hn2 := hw (mid + 1, b) (by simp)
    simp only at hn1 hn2
    by_cases hqm : q = mid
    · subst hqm; rw [hP] at hy; cases hy
      have := hlt p x hin.1 hpq hx; omega
    by_cases hpm : p = mid
    · subst hpm; rw [hP] at hx; cases hx
      exact hge q y hpq hin.2 hy
    · have h1 := hlt p x hin.1 (by omega) hx
      have h2 := hge q y (by omega) hin.2 hy
      omega
  · refine h p q x y hpq ?_ hx hy
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact hin
    · exact hw I (by simp [hI])

/-! ## `partialInsertionSort`'s steps (the design of `notes/sort-gap-proof.md`) -/

/-- `Swap(i, i-1)` after `Less(i, i-1)` answered `true` (`i = k+1`): the smaller `s` at `k` is
inserted into `[a, k+1]` (`insertionSort`'s inner-loop invariant). -/
theorem pis_swap_init {f : E → Int} {D : Int} {a k : Nat} {L L' : List E} {w s : E}
    (hD : 0 ≤ D) (hnear : nearOn f D a (k + 1) L) (hsw : IsSwapAdj L L' k w s)
    (hlt : f s < f w) : insInv f D a (k + 1) k L' := by
  obtain ⟨hw, hs, hs', hw', hrest⟩ := hsw
  refine ⟨fun p q x y hap hpq hqi hpk hqk hx hy => ?_, fun q x y hkq hqi hx hy => ?_⟩
  · rw [hrest p hpk (by omega)] at hx
    by_cases hq1 : q = k + 1
    · subst hq1; rw [hw'] at hy; cases hy
      exact hnear p k x _ (by omega) ⟨hap, by omega⟩ hx hw
    · rw [hrest q hqk hq1] at hy
      exact hnear p q x y hpq ⟨hap, by omega⟩ hx hy
  · have hq : q = k + 1 := by omega
    subst hq
    rw [hs'] at hx; cases hx; rw [hw'] at hy; cases hy
    omega

/-- The left shift crosses below `a` (`a = k+1`, `Less(a, a-1)` answered `true`): `w0` from `a-1`
enters at `a`, within the slack below the prefix by the global pairs across the range boundary. -/
theorem pis_cross {f : E → Int} {U : List (Nat × Nat)} {D : Int} {k i b : Nat} {L L' : List E}
    {w0 s : E} (hU : UDisjoint ((k + 1, b) :: U)) (hib : i < b)
    (hG : nearW f (undoneW ((k + 1, b) :: U)) D L) (hins : insInv f D (k + 1) i (k + 1) L)
    (hsw : IsSwapAdj L L' k w0 s) : nearOn f D (k + 1) (i + 1) L' := by
  obtain ⟨hw, hs, hs', hw', hrest⟩ := hsw
  intro p q x y hpq ⟨hap, hqi⟩ hx hy
  rw [hrest q (by omega) (by omega)] at hy
  by_cases hp : p = k + 1
  · subst hp; rw [hw'] at hx; cases hx
    refine hG k q _ y (by omega) ?_ hw hy
    intro I hI hc
    have := hU I hI (k + 1, b) (by simp) q (by omega) (by omega) (by simp; omega) (by simp; omega)
    subst this
    simp at hc; omega
  · rw [hrest p (by omega) hp] at hx
    exact hins.1 p q x y hap hpq (by omega) hp (by omega) hx hy

/-- A swap outside `[a, c)` keeps it near-sorted. -/
theorem nearOn_swap_outside {f : E → Int} {D : Int} {a c k : Nat} {L L' : List E} {x y : E}
    (h : nearOn f D a c L) (hsw : IsSwapAdj L L' k x y) (hk : k + 1 < a ∨ c ≤ k) :
    nearOn f D a c L' := by
  obtain ⟨_, _, _, _, hrest⟩ := hsw
  intro p q u v hpq hw hu hv
  rw [hrest p (by omega) (by omega)] at hu
  rw [hrest q (by omega) (by omega)] at hv
  exact h p q u v hpq hw hu hv

/-! ## `Sort`: the start and the end of `pdqsort` -/

/-- At the start the whole list is the one unsorted range. -/
theorem nearW_undone_whole {f : E → Int} {d : Int} {n : Nat} {l : List E} (hn : l.length ≤ n) :
    nearW f (undoneW [(0, n)]) d l := by
  intro p q x y _ hw _ hy
  have h := hw (0, n) (by simp)
  simp only at h
  have := lt_length_of_some hy
  omega

/-- At the end no range is left. -/
theorem nearSorted_of_undone_nil {f : E → Int} {d : Int} {l : List E}
    (h : nearW f (undoneW []) d l) : nearSorted f d l :=
  nearW_mono h (fun _ _ _ _ I hI => by simp at hI) (Int.le_refl _)

/-- A list of at most one element is sorted. -/
theorem nearSorted_short {f : E → Int} {d : Int} {l : List E} (h : l.length ≤ 1) :
    nearSorted f d l := by
  intro p q x y hpq _ hx hy
  have h1 := lt_length_of_some hy
  omega

/-! ## `pdqsort`'s loop: the current range apart from `U` -/

/-- No range of `U` meets `[a, b)`. -/
def USep (a b : Nat) (U : List (Nat × Nat)) : Prop :=
  ∀ J ∈ U, ∀ k, a ≤ k → k < b → J.1 ≤ k → k < J.2 → False

theorem UDisjoint_cons {a b : Nat} {U : List (Nat × Nat)} (hU : UDisjoint U) (hs : USep a b U) :
    UDisjoint ((a, b) :: U) := by
  intro I hI J hJ k h1 h2 h3 h4
  rcases List.mem_cons.mp hI with rfl | hI <;> rcases List.mem_cons.mp hJ with rfl | hJ
  · rfl
  · exact (hs J hJ k h1 h2 h3 h4).elim
  · exact (hs I hI k h3 h4 h1 h2).elim
  · exact hU I hI J hJ k h1 h2 h3 h4

theorem USep_sub {a b a' b' : Nat} {U : List (Nat × Nat)} (hs : USep a b U) (ha : a ≤ a')
    (hb : b' ≤ b) : USep a' b' U :=
  fun J hJ k h1 h2 h3 h4 => hs J hJ k (by omega) (by omega) h3 h4

theorem USep_cons {a b c d : Nat} {U : List (Nat × Nat)} (hs : USep a b U) (hcd : b ≤ c ∨ d ≤ a) :
    USep a b ((c, d) :: U) := by
  intro J hJ k h1 h2 h3 h4
  rcases List.mem_cons.mp hJ with rfl | hJ
  · simp at h3 h4; omega
  · exact hs J hJ k h1 h2 h3 h4

theorem nearW_undone_comm {f : E → Int} {I J : Nat × Nat} {U : List (Nat × Nat)} {d : Int}
    {l : List E} (h : nearW f (undoneW (I :: J :: U)) d l) :
    nearW f (undoneW (J :: I :: U)) d l :=
  nearW_mono h (fun _ _ _ hw K hK => hw K (by
    rcases List.mem_cons.mp hK with rfl | hK
    · simp
    rcases List.mem_cons.mp hK with rfl | hK
    · simp
    · simp [hK])) (Int.le_refl _)

/-- `pdqsort`'s `partitionEqual` step: `Less(a-1, pivot)` answered `false` (`P` within `g` below
`w = L[a-1]`), then `partitionEqual` (`[a, mid)` within `e` above `P`, `[mid, b)` above it):
`[a, mid)` is done. The pairs inside it go through `w`, which the global invariant puts within
`D` below all of `[a, b)`: `D + g + e`, the slack of disjoint stretches of the clock. -/
theorem nearW_undone_peq {f : E → Int} {U : List (Nat × Nat)} {D g e : Int} {a b mid : Nat}
    {L L' : List E} {w P : E} (hU : UDisjoint U) (hs : USep (a + 1) b U) (hD : 0 ≤ D)
    (hg : 0 ≤ g) (he : 0 ≤ e)
    (h : nearW f (undoneW ((a + 1, b) :: U)) D L) (hw : L[a]? = some w)
    (hPw : f P ≤ f w + g) (hsw : SwapsOn (a + 1) b L L')
    (_hm1 : a + 1 ≤ mid) (_hm2 : mid ≤ b)
    (hle : ∀ q z, a + 1 ≤ q → q < mid → L'[q]? = some z → f z ≤ f P + e)
    (hgt : ∀ q z, mid ≤ q → q < b → L'[q]? = some z → f P < f z) :
    nearW f (undoneW ((mid, b) :: U)) (D + g + e) L' := by
  have hU' := UDisjoint_cons hU hs
  have h' : nearW f (undoneW ((a + 1, b) :: U)) (D + g + e) L' :=
    nearW_undone_swapsOn hU' (by simp) hsw (nearW_undone_mono h (by omega))
  have hlow : ∀ q z, a + 1 ≤ q → q < b → L'[q]? = some z → f w ≤ f z + D := by
    refine hsw.forall (P := fun z => f w ≤ f z + D) (fun q z h1 h2 hz => ?_)
    refine h a q w z (by omega) ?_ hw hz
    intro I hI hc
    rcases List.mem_cons.mp hI with rfl | hI
    · simp at hc; omega
    · exact hs I hI q h1 h2 (by omega) hc.2
  intro p q x y hpq hW hx hy
  by_cases hin : a + 1 ≤ p ∧ q < b
  · by_cases hpm : p < mid
    · have h1 := hle p x hin.1 hpm hx
      by_cases hqm : q < mid
      · have h2 := hlow q y (by omega) hin.2 hy
        omega
      · have h2 := hgt q y (by omega) hin.2 hy
        omega
    · exact absurd ⟨by omega, hin.2⟩ (hW (mid, b) (by simp))
  · refine h' p q x y hpq ?_ hx hy
    intro I hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact hin
    · exact hW I (by simp [hI])

/-- An order-free helper on the current range, the clock from `t` to `t1`. -/
theorem pdq_range {f : E → Int} {U : List (Nat × Nat)} {a b : Nat} {L L' : List E}
    {T0 t t1 : Int} (hU : UDisjoint U) (hs : USep a b U)
    (h : nearW f (undoneW ((a, b) :: U)) (t - T0) L) (hsw : SwapsOn a b L L') (ht : t ≤ t1) :
    nearW f (undoneW ((a, b) :: U)) (t1 - T0) L' :=
  nearW_undone_swapsOn (UDisjoint_cons hU hs) (by simp) hsw (nearW_undone_mono h (by omega))

/-- `insertionSort` or `heapSort` on the current range: it is done. -/
theorem pdq_done {f : E → Int} {U : List (Nat × Nat)} {a b : Nat} {L L' : List E}
    {T0 t t1 : Int} (hU : UDisjoint U) (hs : USep a b U) (hT : T0 ≤ t)
    (h : nearW f (undoneW ((a, b) :: U)) (t - T0) L) (hsw : SwapsOn a b L L') (ht : t ≤ t1)
    (hn : nearOn f (t1 - t) a b L') : nearW f (undoneW U) (t1 - T0) L' :=
  nearW_undone_done (pdq_range hU hs h hsw ht) (nearOn_mono hn (Nat.le_refl _) (Nat.le_refl _)
    (by omega))

/-- `partition` on the current range: it splits around the pivot. -/
theorem pdq_split {f : E → Int} {U : List (Nat × Nat)} {a b mid : Nat} {L L' : List E} {P : E}
    {T0 t t1 : Int} (hU : UDisjoint U) (hs : USep a b U) (hT : T0 ≤ t)
    (h : nearW f (undoneW ((a, b) :: U)) (t - T0) L) (hsw : SwapsOn a b L L') (ht : t ≤ t1)
    (hm1 : a ≤ mid) (hm2 : mid < b) (hP : L'[mid]? = some P)
    (hlt : ∀ q z, a ≤ q → q < mid → L'[q]? = some z → f z < f P)
    (hge : ∀ q z, mid < q → q < b → L'[q]? = some z → f P ≤ f z + (t1 - t)) :
    nearW f (undoneW ((a, mid) :: (mid + 1, b) :: U)) (t1 - T0) L' :=
  nearW_undone_split (by omega) (pdq_range hU hs h hsw ht) hm1 hm2 hP hlt
    (fun q z h1 h2 hz => by have := hge q z h1 h2 hz; omega)

/-- `partialInsertionSort`'s global state at clock `t`: permuted inside `[0, b)`, `pdqsort`'s
invariant within `t − T0`. -/
def pisG (f : E → Int) (U : List (Nat × Nat)) (a b : Nat) (l : List E) (T0 t0 t : Int)
    (L : List E) : Prop :=
  t0 ≤ t ∧ SwapsOn 0 b l L ∧ nearW f (undoneW ((a, b) :: U)) (t - T0) L

theorem pisG_mono {f : E → Int} {U : List (Nat × Nat)} {a b : Nat} {l L : List E}
    {T0 t0 t t' : Int} (h : pisG f U a b l T0 t0 t L) (ht : t ≤ t') : pisG f U a b l T0 t0 t' L :=
  ⟨by have := h.1; omega, h.2.1, nearW_undone_mono h.2.2 (by omega)⟩

/-- The sorter's `Swap(k+1, k)` of a strictly inverted pair keeps the global state. -/
theorem pisG_swap {f : E → Int} {U : List (Nat × Nat)} {a b : Nat} {l L : List E}
    {T0 t0 t : Int} {k : Nat} {x y : E} (h : pisG f U a b l T0 t0 t L)
    (hU : UDisjoint ((a, b) :: U)) (hT : T0 ≤ t0) (hkb : k + 1 < b) (hx : L[k]? = some x)
    (hy : L[k+1]? = some y) (hlt : f y < f x) :
    pisG f U a b l T0 t0 t ((L.set (k + 1) x).set k y) :=
  ⟨h.1, h.2.1.step (k + 1) k y x (Nat.zero_le _) hkb (Nat.zero_le _) (by omega) hy hx,
   nearW_undone_swapAdj hU (isSwapAdj_set' hx hy) hlt (by have := h.1; omega) h.2.2⟩

end sortGap
end EtcdGrove
end Perennial
