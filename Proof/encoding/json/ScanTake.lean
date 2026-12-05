/-
The scanner reads no further than it needs (for the encoding/json model's slice route,
`unmarshalSlice`): a scan with `eof` that is Done at `m` is Done at `m` on the first `m` bytes alone
(`scanL_take`). So an element of a valid array, cut out as `data[k:end]` by `unmarshalSlice`, is
itself one valid JSON value. Pure.

- `strL_take_idx`, `expL_take`, ..., `numL_take` (on `bs.drop j` at index `j`, as `StrSteps` and
  `NumSteps` state the helpers' steps), `litL_take`, `scalarL_take`: a helper Done at `p` gives the
  same on the first `p` (or more) bytes; a number that ends exactly at the cut needs `eof`;
- `goL_lo`: a Done run ends after its first byte;
- `goL_take`, `scanL_take`: the same for the scanner's loop with `eof`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ScanSplit
public import Net.Proof.models_lab.jsoncodec.Scan.StrSteps
public import Net.Proof.models_lab.jsoncodec.Scan.NumSteps

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace JsonScan

open Perennial

/-! ## Lists -/

theorem tk_lt : ∀ (l : List w8) (n k : Nat), k < n → (l.take n)[k]? = l[k]?
  | [], n, k, _ => by simp
  | a :: l, 0, k, h => by omega
  | a :: l, n + 1, 0, _ => by simp
  | a :: l, n + 1, k + 1, h => by simp [tk_lt l n k (by omega)]

theorem drop_take' : ∀ (l : List w8) (m k : Nat), (l.take m).drop k = (l.drop k).take (m - k)
  | [], m, k => by simp
  | a :: l, 0, k => by simp
  | a :: l, m + 1, 0 => by simp
  | a :: l, m + 1, k + 1 => by simp [drop_take' l m k]

theorem drop_drop' : ∀ (l : List w8) (a b : Nat), (l.drop a).drop b = l.drop (a + b)
  | l, 0, b => by simp
  | [], a + 1, b => by simp
  | x :: l, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [List.drop_succ_cons]
    exact drop_drop' l a b

theorem takeWhile_take' (p : w8 → Bool) : ∀ (l : List w8) (m : Nat),
    (l.take m).takeWhile p = (l.takeWhile p).take m
  | [], m => by simp
  | a :: l, 0 => by simp
  | a :: l, m + 1 => by
    by_cases h : p a = true
    · simp [List.takeWhile_cons, h, takeWhile_take' p l m]
    · simp [List.takeWhile_cons, h]

theorem get_of_drop {c : w8} {r : List w8} : ∀ (bs : List w8) (j : Nat), bs.drop j = c :: r →
    bs[j]? = some c
  | [], j, h => by simp at h
  | a :: l, 0, h => by simp at h; simp [h.1]
  | a :: l, j + 1, h => by
    simp only [List.drop_succ_cons] at h
    simpa using get_of_drop l j h

theorem lt_of_get {bs : List w8} {k : Nat} {x : w8} (h : bs[k]? = some x) : k < bs.length := by
  rcases Nat.lt_or_ge k bs.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem pair_eq {x : Nat × Nat} {j : Nat} (h1 : x.1 = 0) (h2 : x.2 = j) : (0, j) = x :=
  Prod.ext h1.symm h2.symm

/-! ## Strings -/

theorem hexR_lo : ∀ (k : Nat) (cs : List w8) (i : Nat), i ≤ (hexR k cs i).2
  | 0, cs, i => by simp only [hexR]; exact (strL_bd cs i).1
  | k + 1, [], i => by simp [hexR]
  | k + 1, h :: r, i => by
    simp only [hexR]
    split
    · simp
    · exact Nat.le_trans (by omega) (hexR_lo k r (i + 1))

theorem strhex_take : ∀ L : Nat,
    (∀ (bs : List w8) (n j : Nat), bs.length - j ≤ L → (strL (bs.drop j) j).1 = 0 →
      (strL (bs.drop j) j).2 ≤ n → strL ((bs.take n).drop j) j = strL (bs.drop j) j) ∧
    (∀ (k : Nat) (bs : List w8) (n j : Nat), bs.length - j ≤ L →
      (hexR k (bs.drop j) j).1 = 0 → (hexR k (bs.drop j) j).2 ≤ n →
      hexR k ((bs.take n).drop j) j = hexR k (bs.drop j) j) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    have S : ∀ (bs : List w8) (n j : Nat), bs.length - j ≤ L → (strL (bs.drop j) j).1 = 0 →
        (strL (bs.drop j) j).2 ≤ n → strL ((bs.take n).drop j) j = strL (bs.drop j) j := by
      intro bs n j hL h hp
      have hb := strL_bd (bs.drop j) j
      rcases h0 : bs[j]? with _ | c
      · rw [strL_end bs j (by simpa using h0)] at h; simp at h
      have hjl := lt_of_get h0
      have hjn : j < n := by have := hb.2.2 h; omega
      have t0 : (bs.take n)[j]? = some c := by rw [tk_lt bs n j hjn]; exact h0
      by_cases hq : c = 34#8
      · subst hq; rw [strL_q _ _ h0, strL_q _ _ t0]
      by_cases hc : c < 32#8
      · rw [strL_ctl _ _ c h0 hq hc] at h; simp at h
      by_cases hbs : c = 92#8
      · subst hbs
        rcases h1 : bs[j + 1]? with _ | e
        · rw [strL_bs_end _ _ h0 (by simpa using h1)] at h; simp at h
        have hj1 := lt_of_get h1
        by_cases hu : e = 117#8
        · subst hu
          rw [strL_u _ _ h0 h1] at h hp ⊢
          have hlo := hexR_lo 4 (bs.drop (j + 2)) (j + 2)
          have t1 : (bs.take n)[j + 1]? = some 117#8 := by
            rw [tk_lt bs n (j + 1) (by omega)]; exact h1
          rw [strL_u _ _ t0 t1]
          exact (ih (bs.length - (j + 2)) (by omega)).2 4 bs n (j + 2) (Nat.le_refl _) h hp
        · by_cases he : escB e = true
          · rw [strL_esc _ _ e h0 h1 hu he] at h hp ⊢
            have hb2 := strL_bd (bs.drop (j + 2)) (j + 2)
            have t1 : (bs.take n)[j + 1]? = some e := by
              rw [tk_lt bs n (j + 1) (by have := hb2.2.2 h; omega)]; exact h1
            rw [strL_esc _ _ e t0 t1 hu he]
            exact (ih (bs.length - (j + 2)) (by omega)).1 bs n (j + 2) (Nat.le_refl _) h hp
          · simp only [Bool.not_eq_true] at he
            rw [strL_badesc _ _ e h0 h1 hu he] at h; simp at h
      · rw [strL_other _ _ c h0 hq hc hbs] at h hp ⊢
        rw [strL_other _ _ c t0 hq hc hbs]
        exact (ih (bs.length - (j + 1)) (by omega)).1 bs n (j + 1) (Nat.le_refl _) h hp
    refine ⟨S, ?_⟩
    intro k
    cases k with
    | zero =>
      intro bs n j hL h hp
      simp only [hexR] at h hp ⊢
      exact S bs n j hL h hp
    | succ k =>
      intro bs n j hL h hp
      rcases h0 : bs[j]? with _ | x
      · rw [hexR_end bs j k (by simpa using h0)] at h; simp at h
      have hjl := lt_of_get h0
      by_cases hx : isHexB x = true
      · rw [hexR_ok bs j k x h0 hx] at h hp ⊢
        have hlo := hexR_lo k (bs.drop (j + 1)) (j + 1)
        have t0 : (bs.take n)[j]? = some x := by rw [tk_lt bs n j (by omega)]; exact h0
        rw [hexR_ok _ j k x t0 hx]
        exact (ih (bs.length - (j + 1)) (by omega)).2 k bs n (j + 1) (Nat.le_refl _) h hp
      · simp only [Bool.not_eq_true] at hx
        rw [hexR_bad bs j k x h0 hx] at h; simp at h

theorem strL_take_idx (bs : List w8) (n j : Nat) (h : (strL (bs.drop j) j).1 = 0)
    (hp : (strL (bs.drop j) j).2 ≤ n) : strL ((bs.take n).drop j) j = strL (bs.drop j) j :=
  (strhex_take _).1 bs n j (Nat.le_refl _) h hp

/-! ## Numbers -/

theorem digEnd_take (bs : List w8) (j n : Nat) (h : j ≤ n) :
    digEnd (bs.take n) j = min (digEnd bs j) n := by
  unfold digEnd
  rw [drop_take', takeWhile_take', List.length_take]
  omega

theorem digEnd_gt (bs : List w8) (j : Nat) (d : w8) (h : bs[j]? = some d) (hd : isDig d = true) :
    j + 1 ≤ digEnd bs j := by
  unfold digEnd
  rw [drop_cons_of bs j d h]
  simp [List.takeWhile_cons, hd]

theorem expAt_lo (bs : List w8) (e : Bool) (j2 : Nat) (h : (expAt bs e j2).1 = 0) :
    j2 + 1 ≤ (expAt bs e j2).2 := by
  unfold expAt at h ⊢
  rcases h0 : bs[j2]? with _ | d
  · simp [h0] at h
  · simp only [h0] at h ⊢
    by_cases hd : isDig d = true
    · have := digEnd_gt bs j2 d h0 hd
      simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h ⊢
      split <;> simp [endS_bd] <;> omega
    · simp [hd] at h

theorem expAt_take (bs : List w8) (e : Bool) (j2 n : Nat) (h : (expAt bs e j2).1 = 0)
    (hp : (expAt bs e j2).2 ≤ n) (hc : (expAt bs e j2).2 < n ∨ e = true) :
    expAt (bs.take n) e j2 = expAt bs e j2 := by
  have hlo := expAt_lo bs e j2 h
  have hj : j2 < n := by omega
  unfold expAt at h hp hc hlo ⊢
  rcases h0 : bs[j2]? with _ | d
  · simp [h0] at h
  have t0 : (bs.take n)[j2]? = some d := by rw [tk_lt bs n j2 hj]; exact h0
  simp only [h0, t0] at h hp hc hlo ⊢
  by_cases hd : isDig d = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp hc hlo ⊢
    have hDle : digEnd bs j2 ≤ n := by split at hp <;> simp [endS_bd] at hp <;> omega
    rw [digEnd_take bs j2 n (by omega), Nat.min_eq_left hDle]
    have hlen : (bs.take n).length = min n bs.length := List.length_take ..
    by_cases hb : bs.length ≤ digEnd bs j2
    · rw [if_pos hb, if_pos (show (bs.take n).length ≤ digEnd bs j2 by rw [hlen]; omega)]
    · rw [if_neg hb] at hc ⊢
      by_cases hb' : (bs.take n).length ≤ digEnd bs j2
      · rw [if_pos hb']
        have : n ≤ digEnd bs j2 := by rw [hlen] at hb'; omega
        simp only at hc
        rcases hc with hc | hc
        · omega
        · subst hc; rfl
      · rw [if_neg hb']
  · simp [hd] at h

theorem expL_take (bs : List w8) (e : Bool) (j n : Nat) (h : (expL (bs.drop j) j e).1 = 0)
    (hp : (expL (bs.drop j) j e).2 ≤ n) (hc : (expL (bs.drop j) j e).2 < n ∨ e = true) :
    expL ((bs.take n).drop j) j e = expL (bs.drop j) j e := by
  have hb := expL_bd (bs.drop j) j e
  by_cases hjb : bs.length ≤ j
  · rw [List.drop_eq_nil_of_le hjb, List.drop_eq_nil_of_le (by simp; omega)]
  by_cases hjn : n ≤ j
  · have hpj : (expL (bs.drop j) j e).2 = j := by omega
    have he : e = true := by
      rcases hc with hc | hc
      · omega
      · exact hc
    subst he
    rw [List.drop_eq_nil_of_le (by simp; omega), expL_nil]
    exact pair_eq h hpj
  have hjl : j < bs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, bs[j]? = some c := ⟨bs[j], List.getElem?_eq_getElem hjl⟩
  have t0 : (bs.take n)[j]? = some c := by rw [tk_lt bs n j (by omega)]; exact h0
  by_cases hce : c = 101#8 ∨ c = 69#8
  · rw [expL_e bs e j c h0 hce] at h hp hc ⊢
    rw [expL_e (bs.take n) e j c t0 hce]
    rcases h1 : bs[j + 1]? with _ | s
    · simp only [h1] at h
      unfold expAt at h; simp [h1] at h
    · simp only [h1] at h hp hc ⊢
      have hj1 : j + 1 < n := by
        have := expAt_lo bs e _ h
        by_cases hs : s = 43#8 ∨ s = 45#8 <;>
          simp only [hs, if_true, ite_true, if_false, ite_false] at this hp <;> omega
      rw [tk_lt bs n (j + 1) hj1, h1]
      exact expAt_take bs e _ n h hp hc
  · rw [expL_noe bs e j c h0 hce, expL_noe _ e j c t0 hce]

theorem fracL_take (bs : List w8) (e : Bool) (j n : Nat) (h : (fracL (bs.drop j) j e).1 = 0)
    (hp : (fracL (bs.drop j) j e).2 ≤ n) (hc : (fracL (bs.drop j) j e).2 < n ∨ e = true) :
    fracL ((bs.take n).drop j) j e = fracL (bs.drop j) j e := by
  have hb := fracL_bd (bs.drop j) j e
  by_cases hjb : bs.length ≤ j
  · rw [List.drop_eq_nil_of_le hjb, List.drop_eq_nil_of_le (by simp; omega)]
  by_cases hjn : n ≤ j
  · have hpj : (fracL (bs.drop j) j e).2 = j := by omega
    have he : e = true := by
      rcases hc with hc | hc
      · omega
      · exact hc
    subst he
    rw [List.drop_eq_nil_of_le (by simp; omega), fracL_nil]
    exact pair_eq h hpj
  have hjl : j < bs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, bs[j]? = some c := ⟨bs[j], List.getElem?_eq_getElem hjl⟩
  have t0 : (bs.take n)[j]? = some c := by rw [tk_lt bs n j (by omega)]; exact h0
  by_cases hd : c = 46#8
  · subst hd
    rw [fracL_dot bs e j h0] at h hp hc ⊢
    rw [fracL_dot (bs.take n) e j t0]
    rcases h1 : bs[j + 1]? with _ | d
    · simp [h1] at h
    · simp only [h1] at h hp hc ⊢
      by_cases hdd : isDig d = true
      · simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp hc ⊢
        have hD := digEnd_gt bs (j + 1) d h1 hdd
        have hb2 := expL_bd (bs.drop (digEnd bs (j + 1))) (digEnd bs (j + 1)) e
        have hj1 : j + 1 < n := by omega
        rw [tk_lt bs n (j + 1) hj1, h1]
        simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
        rw [digEnd_take bs (j + 1) n (by omega), Nat.min_eq_left (by omega)]
        exact expL_take bs e _ n h hp hc
      · simp [hdd] at h
  · rw [fracL_nodot bs e j c h0 hd] at h hp hc ⊢
    rw [fracL_nodot _ e j c t0 hd]
    exact expL_take bs e j n h hp hc

theorem intL_nil' (j : Nat) (e : Bool) : intL [] j e = endS e j := by
  rw [intL_eq]; simp [fracL_nil]

theorem intL_take (bs : List w8) (e : Bool) (j n : Nat) (h : (intL (bs.drop j) j e).1 = 0)
    (hp : (intL (bs.drop j) j e).2 ≤ n) (hc : (intL (bs.drop j) j e).2 < n ∨ e = true) :
    intL ((bs.take n).drop j) j e = intL (bs.drop j) j e := by
  have hb := intL_bd (bs.drop j) j e
  by_cases hjb : bs.length ≤ j
  · rw [List.drop_eq_nil_of_le hjb, List.drop_eq_nil_of_le (by simp; omega)]
  by_cases hjn : n ≤ j
  · have hpj : (intL (bs.drop j) j e).2 = j := by omega
    have he : e = true := by
      rcases hc with hc | hc
      · omega
      · exact hc
    subst he
    rw [List.drop_eq_nil_of_le (by simp; omega), intL_nil']
    exact pair_eq h hpj
  have hjl : j < bs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, bs[j]? = some c := ⟨bs[j], List.getElem?_eq_getElem hjl⟩
  have t0 : (bs.take n)[j]? = some c := by rw [tk_lt bs n j (by omega)]; exact h0
  by_cases hz : c = 48#8
  · subst hz
    rw [intL_zero bs e j h0] at h hp hc ⊢
    rw [intL_zero _ e j t0]
    exact fracL_take bs e (j + 1) n h hp hc
  · rw [intL_dig bs e j c h0 hz] at h hp hc ⊢
    rw [intL_dig _ e j c t0 hz]
    have hb2 := fracL_bd (bs.drop (digEnd bs j)) (digEnd bs j) e
    rw [digEnd_take bs j n (by omega), Nat.min_eq_left (by omega)]
    exact fracL_take bs e _ n h hp hc

theorem numL_take (bs : List w8) (e : Bool) (i n : Nat) (c0 : w8) (h0 : bs[i]? = some c0)
    (hc0 : c0 = 45#8 ∨ isDig c0 = true) (h : (numL (bs.drop i) i e).1 = 0)
    (hp : (numL (bs.drop i) i e).2 ≤ n) (hc : (numL (bs.drop i) i e).2 < n ∨ e = true) :
    numL ((bs.take n).drop i) i e = numL (bs.drop i) i e := by
  have hb := numL_bd (bs.drop i) i e
  have hlo := hb.2.2 c0 _ (drop_cons_of bs i c0 h0) hc0 h
  have t0 : (bs.take n)[i]? = some c0 := by rw [tk_lt bs n i (by omega)]; exact h0
  by_cases hm : c0 = 45#8
  · subst hm
    rw [numL_neg bs e i h0] at h hp hc ⊢
    rw [numL_neg _ e i t0]
    rcases h1 : bs[i + 1]? with _ | d
    · simp [h1] at h
    · simp only [h1] at h hp hc ⊢
      by_cases hdd : isDig d = true
      · simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp hc ⊢
        have hb2 := intL_bd (bs.drop (i + 1)) (i + 1) e
        have hlo2 := hb2.2.2 d _ (drop_cons_of bs (i + 1) d h1) hdd
        have hj1 : i + 1 < n := by omega
        rw [tk_lt bs n (i + 1) hj1, h1]
        simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
        exact intL_take bs e (i + 1) n h hp hc
      · simp [hdd] at h
  · rw [numL_pos bs e i c0 h0 hm] at h hp hc ⊢
    rw [numL_pos _ e i c0 t0 hm]
    exact intL_take bs e i n h hp hc

/-! ## Literals and scalars -/

theorem litL_take : ∀ (lit cs : List w8) (j n : Nat), (litL cs j lit).1 = 0 → lit.length ≤ n →
    litL (cs.take n) j lit = litL cs j lit
  | [], cs, j, n, _, _ => by rcases cs with _ | ⟨c, r⟩ <;> rcases n with _ | n <;> simp [litL]
  | l :: ls, [], j, n, h, _ => by simp [litL] at h
  | l :: ls, c :: r, j, 0, _, hn => by simp at hn
  | l :: ls, c :: r, j, n + 1, h, hn => by
    rw [List.take_succ_cons]
    simp only [litL] at h ⊢
    by_cases hcl : c = l
    · simp only [if_pos hcl] at h ⊢
      exact litL_take ls r (j + 1) n h (by simp at hn; omega)
    · simp only [if_neg hcl]

theorem scalarL_take (cs : List w8) (e : Bool) (n : Nat) (h : (scalarL cs 0 e).1 = 0)
    (hp : (scalarL cs 0 e).2 ≤ n) (hc : (scalarL cs 0 e).2 < n ∨ e = true) :
    scalarL (cs.take n) 0 e = scalarL cs 0 e := by
  rcases cs with _ | ⟨c, r⟩
  · simp [scalarL] at h
  have hb := scalarL_bd (c :: r) 0 e
  rcases n with _ | n
  · have := hb.2.2 h; omega
  have hlitlen : ∀ lit : List w8, (litL (c :: r) 0 lit).1 = 0 → (litL (c :: r) 0 lit).2 ≤ n + 1 →
      lit.length ≤ n + 1 := by
    intro lit h1 h2
    have := (litL_bd (c :: r) 0 lit).2.2 h1
    omega
  rw [List.take_succ_cons]
  unfold scalarL at h hp hc ⊢
  simp only at h hp hc ⊢
  by_cases h34 : c = 34#8
  · simp only [if_pos h34] at h hp hc ⊢
    exact (strhex_take _).1 (c :: r) (n + 1) 1 (Nat.le_refl _) h hp
  simp only [if_neg h34] at h hp hc ⊢
  by_cases hn : c = 45#8 ∨ isDig c = true
  · simp only [if_pos hn] at h hp hc ⊢
    exact numL_take (c :: r) e 0 (n + 1) c rfl hn h hp hc
  simp only [if_neg hn] at h hp hc ⊢
  by_cases h116 : c = 116#8
  · simp only [if_pos h116] at h hp hc ⊢
    exact litL_take _ (c :: r) 0 (n + 1) h (hlitlen _ h hp)
  simp only [if_neg h116] at h hp hc ⊢
  by_cases h102 : c = 102#8
  · simp only [if_pos h102] at h hp hc ⊢
    exact litL_take _ (c :: r) 0 (n + 1) h (hlitlen _ h hp)
  simp only [if_neg h102] at h hp hc ⊢
  by_cases h110 : c = 110#8
  · simp only [if_pos h110] at h hp hc ⊢
    exact litL_take _ (c :: r) 0 (n + 1) h (hlitlen _ h hp)
  simp only [if_neg h110] at h
  simp at h

theorem scalarL_take_at (cs : List w8) (e : Bool) (n i : Nat) (h : (scalarL cs i e).1 = 0)
    (hp : (scalarL cs i e).2 ≤ i + n) (hc : (scalarL cs i e).2 < i + n ∨ e = true) :
    scalarL (cs.take n) i e = scalarL cs i e := by
  rw [scalarL_at cs i e] at h hp hc ⊢
  rw [scalarL_at (cs.take n) i e]
  simp only at h hp hc
  rw [scalarL_take cs e n h (by omega) (hc.imp (fun h' => by omega) id)]

/-! ## The scanner's loop -/

/-- A Done run ends after its first byte. -/
theorem goL_lo (eof : Bool) : ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool),
    (goL cs i stk st eOK eof).1 = 0 → i + 1 ≤ (goL cs i stk st eOK eof).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i stk st eOK
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil]; simp
    rw [goL.eq_def]
    dsimp only
    simp only [List.length_cons] at hn
    have IH : ∀ (cs' : List w8), cs'.length < n → ∀ i' stk' st' eOK',
        (goL cs' i' stk' st' eOK' eof).1 = 0 → i' + 1 ≤ (goL cs' i' stk' st' eOK' eof).2 :=
      fun cs' h i' stk' st' eOK' => ih cs'.length h cs' rfl i' stk' st' eOK'
    have hs := scalarL_bd (c :: r) i (eof && stk.isEmpty)
    have hstr := strL_bd r (i + 1)
    generalize scalarL (c :: r) i (eof && stk.isEmpty) = P at *
    generalize strL r (i + 1) = Q at *
    simp only [List.length_cons] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    obtain ⟨hq1, hq2, hq3⟩ := hstr
    repeat' split
    all_goals intro hd
    all_goals (try simp only at hd ⊢)
    all_goals first
      | omega
      | (have := hs3 (by omega); omega)
      | (have := hq3 (by omega); omega)
      | exact Nat.le_trans (by omega) (IH r (by omega) (i + 1) _ _ _ hd)
      | exact Nat.le_trans (by have := hs3 (by omega); omega)
          (IH (r.drop (P.2 - i - 1)) (by simp; omega) P.2 _ _ _ hd)
      | exact Nat.le_trans (by have := hq3 (by omega); omega)
          (IH (r.drop (Q.2 - i - 1)) (by simp; omega) Q.2 _ _ _ hd)

/-- **The scanner reads no further than its end**: a run with `eof` that is Done at `j` is Done at
`j` on the bytes up to `j` alone. -/
theorem goL_take : ∀ (L : Nat) (cs : List w8), cs.length ≤ L →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool) (n : Nat),
    (goL cs i stk st eOK true).1 = 0 → (goL cs i stk st eOK true).2 ≤ i + n →
    goL (cs.take n) i stk st eOK true = goL cs i stk st eOK true := by
  intro L
  induction L with
  | zero =>
    intro cs hL i stk st eOK n h
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [goL_nil] at h; simp at h
  | succ L ih =>
    intro cs hL i stk st eOK n h hp
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at h; simp at h
    simp only [List.length_cons] at hL
    have hlo := goL_lo true _ (c :: r) rfl i stk st eOK h
    rcases n with _ | n
    · omega
    rw [List.take_succ_cons]
    have step : ∀ (stk' : List w8) (st' : Nat) (eOK' : Bool),
        (∀ r' : List w8, goL (c :: r') i stk st eOK true = goL r' (i + 1) stk' st' eOK' true) →
        goL (c :: r.take n) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro stk' st' eOK' e
      rw [e r] at h hp
      rw [e (r.take n), e r]
      exact ih r (by omega) (i + 1) stk' st' eOK' n h (by omega)
    have same : (∀ r' : List w8, goL (c :: r') i stk st eOK true = (0, i + 1)) →
        goL (c :: r.take n) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro e; rw [e, e]
    have bad : ∀ k : Nat, (∀ r' : List w8, goL (c :: r') i stk st eOK true = (2, k)) →
        goL (c :: r.take n) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro k e; rw [e r] at h; simp at h
    by_cases hsp : spB c = true
    · exact step stk st eOK (fun r' => goL_space i stk st eOK true c r' hsp)
    simp only [Bool.not_eq_true] at hsp
    by_cases hst0 : st = 0
    · subst hst0
      by_cases ho : c = 91#8 ∨ c = 123#8
      · by_cases hd : maxDepth ≤ stk.length
        · apply bad i
          intro r'
          rw [goL.eq_def]
          simp [hsp, ho, hd]
        · exact step _ _ true (fun r' => goL_open i stk eOK true c r' ho (by omega))
      have hc1 : c ≠ 91#8 := fun h' => ho (Or.inl h')
      have hc2 : c ≠ 123#8 := fun h' => ho (Or.inr h')
      by_cases hc3 : c = 93#8
      · subst hc3
        by_cases h93 : eOK = true ∧ stk.head? = some 91#8
        · obtain ⟨rfl, htop⟩ := h93
          rcases stk with _ | ⟨top, s⟩
          · simp at htop
          simp only [List.head?_cons, Option.some.injEq] at htop
          subst htop
          by_cases hs : s = []
          · subst hs
            exact same (fun r' => by rw [goL_close0]; simp)
          · exact step s 1 false (fun r' => by rw [goL_close0, if_neg hs])
        · exact bad i (fun r' => goL_close_bad r' stk i eOK true h93)
      -- a scalar
      have e0 := fun r' => goL_scalar i stk eOK true c r' hsp hc1 hc2 hc3
      rw [e0 r] at h hp
      rw [e0 (r.take n), e0 r]
      simp only [Bool.true_and] at h hp ⊢
      have hbd := scalarL_bd (c :: r) i stk.isEmpty
      by_cases hP : (scalarL (c :: r) i stk.isEmpty).1 = 0
      · have hb3 := hbd.2.2 hP
        have hcond : (scalarL (c :: r) i stk.isEmpty).2 ≤ i + (n + 1) ∧
            ((scalarL (c :: r) i stk.isEmpty).2 < i + (n + 1) ∨ stk.isEmpty = true) := by
          by_cases hstk : stk = []
          · subst hstk
            simp only [hP, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
              if_true, ite_true, ↓reduceIte] at hp
            exact ⟨hp, Or.inr rfl⟩
          · simp only [hP, hstk, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
              ↓reduceIte] at h hp
            have := goL_lo true _ _ rfl _ stk 1 false h
            exact ⟨by omega, Or.inl (by omega)⟩
        have key : scalarL (c :: r.take n) i stk.isEmpty = scalarL (c :: r) i stk.isEmpty :=
          scalarL_take_at (c :: r) stk.isEmpty (n + 1) i hP hcond.1 hcond.2
        rw [key]
        by_cases hstk : stk = []
        · subst hstk
          simp only [hP, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false, if_true,
            ite_true, ↓reduceIte]
        · simp only [hP, hstk, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte] at h hp ⊢
          rw [drop_take']
          have hlo2 := goL_lo true _ _ rfl _ stk 1 false h
          exact ih _ (by simp; omega) _ stk 1 false _ h (by omega)
      · simp only [hP, ne_eq, not_false_eq_true, if_true, ite_true, ↓reduceIte] at h <;>
          exact absurd h hP
    by_cases hst1 : st = 1
    · subst hst1
      rcases stk with _ | ⟨top, s⟩
      · exact bad i (fun r' => by rw [goL.eq_def]; simp [hsp])
      by_cases h44 : c = 44#8
      · subst h44
        exact step (top :: s) _ eOK (fun r' => goL_comma i eOK true r' top s)
      by_cases hcl : (c = 93#8 ∧ top = 91#8) ∨ (c = 125#8 ∧ top = 123#8)
      · by_cases hs : s = []
        · subst hs
          exact same (fun r' => by rw [goL_close1 i eOK true c r' top [] hcl]; simp)
        · exact step s 1 eOK (fun r' => by rw [goL_close1 i eOK true c r' top s hcl, if_neg hs])
      · exact bad i (fun r' => goL_bad1 c top r' s i eOK true hsp h44 hcl)
    by_cases hst2 : st = 2
    · subst hst2
      by_cases hcl : c = 125#8 ∧ eOK = true
      · obtain ⟨rfl, rfl⟩ := hcl
        rcases stk with _ | ⟨top, s⟩
        · -- an empty stack in state 2: `stk.tail = []`
          exact same (fun r' => by rw [goL.eq_def]; simp [spB])
        by_cases hs : s = []
        · subst hs
          exact same (fun r' => by rw [goL_close2]; simp)
        · exact step s 1 false (fun r' => by rw [goL_close2, if_neg hs])
      by_cases h34 : c = 34#8
      · subst h34
        have e0 := fun r' => goL_key i stk eOK true r'
        rw [e0 r] at h hp
        rw [e0 (r.take n), e0 r]
        simp only at h hp ⊢
        have hbd := strL_bd r (i + 1)
        by_cases hQ : (strL r (i + 1)).1 = 0
        · simp only [hQ, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte] at h hp
          have hb3 := hbd.2.2 hQ
          have hlo2 := goL_lo true _ _ rfl _ stk 3 false h
          have key : strL (r.take n) (i + 1) = strL r (i + 1) := by
            rw [strL_at (r.take n) (i + 1), strL_at r (i + 1)]
            rw [strL_at r (i + 1)] at hQ hb3 hlo2 hp
            simp only at hQ hb3 hlo2 hp
            have := strL_take_idx r n 0 (by simpa using hQ) (by simp; omega)
            simp only [List.drop_zero] at this
            rw [this]
          rw [key]
          simp only [hQ, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte]
          rw [drop_take']
          exact ih _ (by simp; omega) _ stk 3 false _ h (by omega)
        · simp only [hQ, ne_eq, not_false_eq_true, if_true, ite_true, ↓reduceIte] at h <;>
            exact absurd h hQ
      · exact bad i (fun r' => goL_bad2 c r' stk i eOK true hsp hcl h34)
    -- state 3 (any other state behaves as 3)
    have e3 : ∀ r' : List w8, goL (c :: r') i stk st eOK true =
        if c ≠ 58#8 then (2, i) else goL r' (i + 1) stk 0 eOK true := by
      intro r'
      rw [goL.eq_def]; simp [hsp, hst0, hst1, hst2]
    by_cases h58 : c = 58#8
    · subst h58
      exact step stk 0 eOK (fun r' => by rw [e3 r']; simp)
    · exact bad i (fun r' => by rw [e3 r', if_pos h58])

/-- **A scan with `eof` reads no further than its end.** -/
theorem scanL_take (cs : List w8) (m : Nat) (h : scanL cs true = (0, m)) :
    scanL (cs.take m) true = (0, m) := by
  unfold scanL at h ⊢
  rw [goL_take cs.length cs (Nat.le_refl _) 0 [] 0 false m (by rw [h]) (by rw [h]; simp), h]

end JsonScan
