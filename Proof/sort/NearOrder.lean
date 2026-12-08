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

end sortGap
end EtcdGrove
end Perennial
