/-
`heapSort`/`siftDown`'s near-order, pure (#90, `notes/sort-gap-proof.md`). Nodes are offsets from
`first`, the children of `n` are `2n+1` and `2n+2` (`Desc p c`: `c` is a proper descendant of `p`).

**The heap within `D`** (`heapOn key D first lo hi ex L`): every node `p ≥ lo` not excluded by `ex`
is within `D` above each of its descendants below `hi`: ancestor-descendant pairs, not only
parent-child ones, so that reading the heap out chains nothing. `siftDown` keeps it with the
current root excluded (`sift_swap`) and ends it (`sift_stop`, `sift_leaf`); its sibling choice and
its stopping `Less` add their gaps `g1`, `g2` to the slack `Dh` at the start of the iteration.
`heapSort`'s read-out state is `extState` (`ext_*`).
-/
module

public import Proof.sort.NearOrder

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace sortGap

variable {E : Type}

/-- `c` is a proper descendant of `p` in the heap (children `2n+1`, `2n+2`). -/
inductive Desc : Nat → Nat → Prop
  | one {p c : Nat} : (c = 2 * p + 1 ∨ c = 2 * p + 2) → Desc p c
  | step {p q c : Nat} : (q = 2 * p + 1 ∨ q = 2 * p + 2) → Desc q c → Desc p c

theorem Desc.lt {p c : Nat} (h : Desc p c) : p < c := by
  induction h with
  | one h => omega
  | step h _ ih => omega

/-- The ancestors of a child of `r` are `r` and the ancestors of `r`. -/
theorem Desc.parent {p c r : Nat} (h : Desc p c) (hc : c = 2 * r + 1 ∨ c = 2 * r + 2) :
    p = r ∨ Desc p r := by
  induction h with
  | one h => left; omega
  | step hq _ ih =>
    rcases ih hc with rfl | h'
    · exact Or.inr (.one hq)
    · exact Or.inr (.step hq h')

theorem Desc.snoc {p q c : Nat} (h : Desc p q) (hc : c = 2 * q + 1 ∨ c = 2 * q + 2) :
    Desc p c := by
  induction h with
  | one h => exact .step h (.one hc)
  | step h _ ih => exact .step h (ih hc)

/-- Every node but the root descends from the root. -/
theorem desc_root : ∀ (n : Nat), 0 < n → Desc 0 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hc : n = 2 * ((n - 1) / 2) + 1 ∨ n = 2 * ((n - 1) / 2) + 2 := by omega
    by_cases h0 : (n - 1) / 2 = 0
    · exact .one (by omega)
    · exact (ih ((n - 1) / 2) (by omega) (by omega)).snoc hc

/-- The heap within `D` on `[lo, hi)` (offsets from `first`), but for the ancestors `ex` excludes. -/
def heapOn (key : E → Int) (D : Int) (first lo hi : Nat) (ex : Nat → Prop) (L : List E) : Prop :=
  ∀ p c x y, lo ≤ p → Desc p c → c < hi → ¬ ex p → L[first + p]? = some x →
    L[first + c]? = some y → key y ≤ key x + D

theorem heapOn_D {key : E → Int} {D D' : Int} {first lo hi : Nat} {ex : Nat → Prop}
    {L : List E} (h : heapOn key D first lo hi ex L) (hD : D ≤ D') : heapOn key D' first lo hi ex L :=
  fun p c x y h1 h2 h3 h4 hx hy => by have := h p c x y h1 h2 h3 h4 hx hy; omega

/-- The leaves of `[0, hi)`: from `(hi − 1) / 2 + 1` on, no node has a child below `hi`. -/
theorem heapOn_leaves {key : E → Int} {D : Int} {first lo hi : Nat} {ex : Nat → Prop}
    {L : List E} (hlo : (hi - 1) / 2 + 1 ≤ lo) : heapOn key D first lo hi ex L := by
  intro p c x y h1 h2 h3 _ _ _
  have := h2.lt
  cases h2 with
  | one h => omega
  | step h h' => have := h'.lt; omega

/-- `heapify`'s step: the subtrees from `i+1` on are heaps, so `siftDown(i, hi)`'s pre holds. -/
theorem heapOn_lower {key : E → Int} {D : Int} {first i hi : Nat} {L : List E}
    (h : heapOn key D first (i + 1) hi (fun _ => False) L) :
    heapOn key D first i hi (· = i) L :=
  fun p c x y h1 h2 h3 h4 hx hy => h p c x y (by simp at h4; omega) h2 h3 (fun h => h) hx hy

theorem heapOn_upper {key : E → Int} {D : Int} {first i hi : Nat} {L : List E}
    (h : heapOn key D first i hi (fun _ => False) L) :
    heapOn key D first (i + 1) hi (fun _ => False) L :=
  fun p c x y h1 h2 h3 h4 hx hy => h p c x y (by omega) h2 h3 h4 hx hy

/-- `siftDown` stops at a leaf (`2r+1 ≥ hi`). -/
theorem sift_leaf {key : E → Int} {D : Int} {first lo hi r : Nat} {L : List E}
    (h : heapOn key D first lo hi (· = r) L) (hr : hi ≤ 2 * r + 1) :
    heapOn key D first lo hi (fun _ => False) L := by
  intro p c x y h1 h2 h3 _ hx hy
  by_cases hp : p = r
  · subst hp
    have := h2.lt
    cases h2 with
    | one h => omega
    | step h h' => have := h'.lt; omega
  · exact h p c x y h1 h2 h3 hp hx hy

/-- The sibling choice of `siftDown`: `c` a child of `r` below `hi`, the other child (if below `hi`)
within `g1` below it. -/
def siftChoice (key : E → Int) (g1 : Int) (first hi r c : Nat) (L : List E) : Prop :=
  (c = 2 * r + 1 ∨ c = 2 * r + 2) ∧ c < hi ∧
  ∀ s y z, (s = 2 * r + 1 ∨ s = 2 * r + 2) → s ≠ c → s < hi → L[first + s]? = some y →
    L[first + c]? = some z → key y ≤ key z + g1

/-- The descendants of `r` below `hi`, through the chosen child `c` (`z`): within `Dh + g1` of `z`. -/
theorem sift_below {key : E → Int} {Dh g1 : Int} {first lo hi r c d : Nat} {L : List E} {z y : E}
    (h : heapOn key Dh first lo hi (· = r) L) (hlo : lo ≤ r) (hch : siftChoice key g1 first hi r c L)
    (hz : L[first + c]? = some z) (hd : Desc r d) (hdh : d < hi) (hy : L[first + d]? = some y)
    (hDh : 0 ≤ Dh) (hg1 : 0 ≤ g1) : d = c ∨ key y ≤ key z + (Dh + g1) := by
  obtain ⟨hc, hchi, hsib⟩ := hch
  have hinv : d = 2 * r + 1 ∨ d = 2 * r + 2 ∨ ∃ s, (s = 2 * r + 1 ∨ s = 2 * r + 2) ∧ Desc s d := by
    cases hd with
    | one h => omega
    | step h h' => exact Or.inr (Or.inr ⟨_, h, h'⟩)
  rcases hinv with hd1 | hd1 | ⟨s, hs, hsd⟩
  all_goals first
    | (by_cases hdc : d = c
       · exact Or.inl hdc
       right
       have := hsib d y z (by omega) hdc hdh hy hz
       omega)
    | skip
  by_cases hsc : s = c
  · subst hsc
    right
    have := h s d z y (by omega) hsd hdh (by omega) hz hy
    omega
  · right
    have hslt := hsd.lt
    have hs' : s < L.length - first := by
      have := lt_length_of_some hy; omega
    obtain ⟨w, hw⟩ : ∃ w, L[first + s]? = some w :=
      ⟨L[first + s]'(by omega), List.getElem?_eq_getElem _⟩
    have h1 := h s d w y (by omega) hsd hdh (by omega) hw hy
    have h2 := hsib s w z hs hsc (by omega) hw hz
    omega

/-- `siftDown` stops: `!Less(r, c)` answered `false` with gap `g2` (`key z ≤ key x + g2`). -/
theorem sift_stop {key : E → Int} {Dh g1 g2 : Int} {first lo hi r c : Nat} {L : List E} {x z : E}
    (h : heapOn key Dh first lo hi (· = r) L) (hlo : lo ≤ r)
    (hch : siftChoice key g1 first hi r c L) (hx : L[first + r]? = some x)
    (hz : L[first + c]? = some z) (hzx : key z ≤ key x + g2) (hDh : 0 ≤ Dh) (hg1 : 0 ≤ g1)
    (hg2 : 0 ≤ g2) : heapOn key (Dh + g1 + g2) first lo hi (fun _ => False) L := by
  intro p d X Y h1 h2 h3 _ hX hY
  by_cases hp : p = r
  · subst hp
    rw [hx] at hX; cases hX
    rcases sift_below h hlo hch hz h2 h3 hY hDh hg1 with hdc | hle
    · subst hdc; rw [hz] at hY; cases hY; omega
    · omega
  · have := h p d X Y h1 h2 h3 hp hX hY; omega

/-- `siftDown` swaps the root `x` with the chosen child `z` (`Less(r, c)` answered `true`:
`key x < key z`); the root moves to `c`. -/
theorem sift_swap {key : E → Int} {Dh g1 : Int} {first lo hi r c : Nat} {L : List E} {x z : E}
    (h : heapOn key Dh first lo hi (· = r) L) (hlo : lo ≤ r)
    (hch : siftChoice key g1 first hi r c L) (hx : L[first + r]? = some x)
    (hz : L[first + c]? = some z) (hxz : key x < key z) (hDh : 0 ≤ Dh) (hg1 : 0 ≤ g1) :
    heapOn key (Dh + g1) first lo hi (· = c)
      ((L.set (first + r) z).set (first + c) x) := by
  have hc := hch.1
  have hlen := lt_length_of_some hz
  intro p d X Y h1 h2 h3 hpc hX hY
  have hpd := h2.lt
  -- the new list at `first + q`
  have hget : ∀ q, ((L.set (first + r) z).set (first + c) x)[first + q]? =
      if q = c then some x else if q = r then some z else L[first + q]? := by
    intro q
    by_cases hq : q = c
    · subst hq; rw [List.getElem?_set_self (by simp; omega)]; simp
    · rw [List.getElem?_set_ne (by omega)]
      by_cases hqr : q = r
      · subst hqr; rw [List.getElem?_set_self (by omega)]; simp [hq]
      · rw [List.getElem?_set_ne (by omega)]; simp [hq, hqr]
  rw [hget] at hX hY
  simp only [hpc, ↓reduceIte] at hX
  by_cases hpr : p = r
  · subst hpr
    simp only [↓reduceIte] at hX; cases hX
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hY; cases hY; omega
    · have hdr : d ≠ p := by omega
      simp only [hdc, hdr, ↓reduceIte] at hY
      rcases sift_below h hlo hch hz h2 h3 hY hDh hg1 with h' | h'
      · exact absurd h' hdc
      · exact h'
  · simp only [hpr, ↓reduceIte] at hX
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hY; cases hY
      rcases h2.parent hc with h' | h'
      · exact absurd h' hpr
      · have := h p r X _ h1 h' (by omega) hpr hX hx; omega
    · by_cases hdr : d = r
      · subst hdr; simp only [hdc, ↓reduceIte] at hY; cases hY
        have := h p c X _ h1 (h2.snoc hc) hch.2.1 hpr hX hz; omega
      · simp only [hdc, hdr, ↓reduceIte] at hY
        have := h p d X Y h1 h2 h3 hpr hX hY; omega

/-! ## `heapSort`'s read-out -/

/-- The read-out with `n` elements left in the heap `[0, n)`: the heap within `D`, the sorted
suffix `[n, hi)` near-sorted within `D`, and the heap within `D` below the suffix. -/
def extState (key : E → Int) (D : Int) (first n hi : Nat) (L : List E) : Prop :=
  heapOn key D first 0 n (fun _ => False) L ∧ nearOn key D (first + n) (first + hi) L ∧
  ∀ p q x y, p < n → n ≤ q → q < hi → L[first + p]? = some x → L[first + q]? = some y →
    key x ≤ key y + D

theorem extState_mono {key : E → Int} {D D' : Int} {first n hi : Nat} {L : List E}
    (h : extState key D first n hi L) (hD : D ≤ D') : extState key D' first n hi L :=
  ⟨heapOn_D h.1 hD, nearOn_mono h.2.1 (Nat.le_refl _) (Nat.le_refl _) hD,
   fun p q x y h1 h2 h3 hx hy => by have := h.2.2 p q x y h1 h2 h3 hx hy; omega⟩

theorem extState_init {key : E → Int} {D : Int} {first hi : Nat} {L : List E}
    (h : heapOn key D first 0 hi (fun _ => False) L) : extState key D first hi hi L :=
  ⟨h, nearOn_short (by omega), fun _ _ _ _ _ h2 h3 _ _ => absurd h3 (by omega)⟩

theorem extState_done {key : E → Int} {D : Int} {first hi : Nat} {L : List E}
    (h : extState key D first 0 hi L) : nearOn key D first (first + hi) L := by
  have := h.2.1; simpa using this

/-- `Swap(first, first+n)`: the root `R` to the suffix; `siftDown(0, n)`'s pre on the swapped
list. -/
theorem extState_swap_pre {key : E → Int} {D : Int} {first n hi : Nat} {L : List E} {R w : E}
    (h : extState key D first (n + 1) hi L) (_hR : L[first]? = some R)
    (hw : L[first + n]? = some w) :
    heapOn key D first 0 n (· = 0) ((L.set first w).set (first + n) R) := by
  have hlen := lt_length_of_some hw
  intro p c x y _ h2 h3 h4 hx hy
  have hpc := h2.lt
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hx hy
  exact h.1 p c x y (Nat.zero_le _) h2 (by omega) (fun h => h) hx hy

/-- After `siftDown(0, n)` (a permutation of `[first, first+n)`, the heap within `D'`), the state
with `n` left. -/
theorem extState_step {key : E → Int} {D D' : Int} {first n hi : Nat} {L L2 : List E} {R w : E}
    (h : extState key D first (n + 1) hi L) (hR : L[first]? = some R)
    (hw : L[first + n]? = some w) (hn : n < hi)
    (hsw : SwapsOn first (first + n) ((L.set first w).set (first + n) R) L2)
    (hheap : heapOn key D' first 0 n (fun _ => False) L2) (hD : D ≤ D') (hD0 : 0 ≤ D) :
    extState key D' first n hi L2 := by
  have hlen := lt_length_of_some hw
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = (L.set first w).set (first + n) R := ⟨_, rfl⟩
  rw [← hL1] at hsw
  have hL1q : ∀ q, (q < first ∨ first + n < q) → L1[q]? = L[q]? := by
    intro q hq
    rw [hL1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hL1n : L1[first + n]? = some R := by
    rw [hL1, List.getElem?_set_self (by simp; omega)]
  -- the outside of `[first, first+n)` in `L2` is `L1`'s
  have hout : ∀ q, n ≤ q → L2[first + q]? = L1[first + q]? :=
    fun q hq => hsw.outside (Or.inr (by omega))
  -- every element of the heap region of `L2` was in `[0, n]` of `L`
  have hfrom : ∀ p x, p < n → L2[first + p]? = some x → ∃ p', p' ≤ n ∧ L[first + p']? = some x := by
    intro p x hp hx
    obtain ⟨q', h1, h2, h3⟩ := hsw.mem (by omega) (by omega) hx
    by_cases hq0 : q' = first
    · subst hq0
      rw [hL1, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at h3
      exact ⟨n, Nat.le_refl _, by rw [hw]; exact h3⟩
    · rw [hL1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h3
      exact ⟨q' - first, by omega, by rw [show first + (q' - first) = q' by omega]; exact h3⟩
  refine ⟨hheap, ?_, ?_⟩
  · intro p q x y hpq ⟨hp1, hq1⟩ hx hy
    rw [show q = first + (q - first) by omega, hout _ (by omega)] at hy
    rw [show p = first + (p - first) by omega, hout _ (by omega)] at hx
    by_cases hpn : p - first = n
    · rw [hpn, hL1n] at hx; cases hx
      rw [show first + (q - first) = q by omega, hL1q q (by omega)] at hy
      have := h.2.2 0 (q - first) R y (by omega) (by omega) (by omega) (by simpa using hR)
        (by rw [show first + (q - first) = q by omega]; exact hy)
      omega
    · rw [show first + (p - first) = p by omega, hL1q p (by omega)] at hx
      rw [show first + (q - first) = q by omega, hL1q q (by omega)] at hy
      have := h.2.1 p q x y hpq ⟨by omega, hq1⟩ hx hy
      omega
  · intro p q x y hp hq1 hq2 hx hy
    obtain ⟨p', hp', hx'⟩ := hfrom p x hp hx
    rw [hout q hq1] at hy
    by_cases hqn : q = n
    · subst hqn
      rw [hL1n] at hy; cases hy
      by_cases hp0 : p' = 0
      · subst hp0; simp at hx'; rw [hR] at hx'; cases hx'; omega
      · have := h.1 0 p' _ x (Nat.le_refl _) (desc_root p' (by omega)) (by omega) (fun h => h)
          (by simpa using hR) hx'
        omega
    · rw [hL1q _ (by omega)] at hy
      have := h.2.2 p' q x y (by omega) (by omega) hq2 hx' hy
      omega

end sortGap
end EtcdGrove
end Perennial
