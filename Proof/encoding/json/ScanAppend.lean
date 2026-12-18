/-
The scanner reads no further than a Done index (for the encoding/json model's slice route,
`unmarshalSlice`, on a prefix of its input): the converse direction of `ScanTake`'s `scanL_take`.
A scan with `eof` that is Done at `m` before the end of its input is Done at `m` whatever follows
(`scanL_append`): a top-level number Done exactly at the end (with `eof`) is the only Done that
depends on the end of the input, and `m < cs.length` excludes it (a nested number ending at the end
is More, since `scalarL` gets `eof && stk.isEmpty`). So `arrElems` of a prefix that is `some` is the
same on the whole input (`arrElems_prefix`). Pure.

- `strhex_ap`, `expAt_ap`, ..., `numL_ap` (on `cs.drop j` at index `j`), `litL_ap`, `scalarL_ap_at`:
  a helper Done at `p` (a number's before the end of `cs`) gives the same on `cs ++ t`;
- `goL_ap`, `scanL_append`: the same for the scanner's loop with `eof`;
- `leadSpace_ap`, `skipFrom_ap`, `arrLoop_ap`, `arrElems_prefix`: the slice route's loop.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ArrElems

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace JsonScan

open Perennial

/-! ## Lists -/

theorem apL_drop : ∀ (l t : List w8) (k : Nat), k ≤ l.length → (l ++ t).drop k = l.drop k ++ t
  | l, t, 0, _ => by simp
  | [], t, k + 1, h => by simp at h
  | a :: l, t, k + 1, h => by
    simp only [List.cons_append, List.drop_succ_cons]
    exact apL_drop l t k (by simp at h; omega)

theorem apL_get' : ∀ (l t : List w8) (j : Nat), j < l.length → (l ++ t)[j]? = l[j]?
  | [], t, j, h => by simp at h
  | a :: l, t, 0, _ => by simp
  | a :: l, t, j + 1, h => by
    simp only [List.cons_append, List.getElem?_cons_succ]
    exact apL_get' l t j (by simp at h; omega)

theorem apL_get {l : List w8} (t : List w8) {j : Nat} {c : w8} (h : l[j]? = some c) :
    (l ++ t)[j]? = some c := by
  rw [apL_get' l t j (lt_of_get h)]; exact h

theorem apL_tw (p : w8 → Bool) : ∀ (l t : List w8), (l.takeWhile p).length < l.length →
    (l ++ t).takeWhile p = l.takeWhile p
  | [], t, h => by simp at h
  | a :: l, t, h => by
    by_cases ha : p a = true
    · simp only [List.cons_append, List.takeWhile_cons, ha, if_true, ite_true,
        List.length_cons] at h ⊢
      rw [apL_tw p l t (by omega)]
    · simp [List.takeWhile_cons, ha]

theorem digEnd_ap (cs t : List w8) (j : Nat) (h : digEnd cs j < cs.length) :
    digEnd (cs ++ t) j = digEnd cs j := by
  unfold digEnd at h ⊢
  rw [apL_drop cs t j (by omega), apL_tw isDig _ t (by rw [List.length_drop]; omega)]

/-! ## Strings -/

theorem strhex_ap : ∀ L : Nat,
    (∀ (cs t : List w8) (j : Nat), cs.length - j ≤ L → (strL (cs.drop j) j).1 = 0 →
      strL ((cs ++ t).drop j) j = strL (cs.drop j) j) ∧
    (∀ (k : Nat) (cs t : List w8) (j : Nat), cs.length - j ≤ L →
      (hexR k (cs.drop j) j).1 = 0 → hexR k ((cs ++ t).drop j) j = hexR k (cs.drop j) j) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    have S : ∀ (cs t : List w8) (j : Nat), cs.length - j ≤ L → (strL (cs.drop j) j).1 = 0 →
        strL ((cs ++ t).drop j) j = strL (cs.drop j) j := by
      intro cs t j hL h
      rcases h0 : cs[j]? with _ | c
      · rw [strL_end cs j (by simpa using h0)] at h; simp at h
      have hjl := lt_of_get h0
      have a0 := apL_get t h0
      by_cases hq : c = 34#8
      · subst hq; rw [strL_q _ _ h0, strL_q _ _ a0]
      by_cases hc : c < 32#8
      · rw [strL_ctl _ _ c h0 hq hc] at h; simp at h
      by_cases hbs : c = 92#8
      · subst hbs
        rcases h1 : cs[j + 1]? with _ | e
        · rw [strL_bs_end _ _ h0 (by simpa using h1)] at h; simp at h
        have hj1 := lt_of_get h1
        have a1 := apL_get t h1
        by_cases hu : e = 117#8
        · subst hu
          rw [strL_u _ _ h0 h1] at h ⊢
          rw [strL_u _ _ a0 a1]
          exact (ih (cs.length - (j + 2)) (by omega)).2 4 cs t (j + 2) (Nat.le_refl _) h
        · by_cases he : escB e = true
          · rw [strL_esc _ _ e h0 h1 hu he] at h ⊢
            rw [strL_esc _ _ e a0 a1 hu he]
            exact (ih (cs.length - (j + 2)) (by omega)).1 cs t (j + 2) (Nat.le_refl _) h
          · simp only [Bool.not_eq_true] at he
            rw [strL_badesc _ _ e h0 h1 hu he] at h; simp at h
      · rw [strL_other _ _ c h0 hq hc hbs] at h ⊢
        rw [strL_other _ _ c a0 hq hc hbs]
        exact (ih (cs.length - (j + 1)) (by omega)).1 cs t (j + 1) (Nat.le_refl _) h
    refine ⟨S, ?_⟩
    intro k
    cases k with
    | zero =>
      intro cs t j hL h
      simp only [hexR] at h ⊢
      exact S cs t j hL h
    | succ k =>
      intro cs t j hL h
      rcases h0 : cs[j]? with _ | x
      · rw [hexR_end cs j k (by simpa using h0)] at h; simp at h
      have hjl := lt_of_get h0
      by_cases hx : isHexB x = true
      · rw [hexR_ok cs j k x h0 hx] at h ⊢
        rw [hexR_ok _ j k x (apL_get t h0) hx]
        exact (ih (cs.length - (j + 1)) (by omega)).2 k cs t (j + 1) (Nat.le_refl _) h
      · simp only [Bool.not_eq_true] at hx
        rw [hexR_bad cs j k x h0 hx] at h; simp at h

theorem strL_ap (cs t : List w8) (j : Nat) (h : (strL (cs.drop j) j).1 = 0) :
    strL ((cs ++ t).drop j) j = strL (cs.drop j) j :=
  (strhex_ap _).1 cs t j (Nat.le_refl _) h

/-! ## Numbers -/

theorem expAt_ap (cs t : List w8) (e : Bool) (j2 : Nat) (h : (expAt cs e j2).1 = 0)
    (hp : (expAt cs e j2).2 < cs.length) : expAt (cs ++ t) e j2 = expAt cs e j2 := by
  unfold expAt at h hp ⊢
  rcases h0 : cs[j2]? with _ | d
  · simp [h0] at h
  rw [apL_get t h0]
  simp only [h0] at h hp ⊢
  by_cases hd : isDig d = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp ⊢
    by_cases hb : cs.length ≤ digEnd cs j2
    · rw [if_pos hb] at hp; simp [endS_bd] at hp; omega
    · rw [if_neg hb] at hp ⊢
      simp only at hp
      rw [digEnd_ap cs t j2 hp, if_neg (by simp only [List.length_append]; omega)]
  · simp [hd] at h

theorem expL_ap (cs t : List w8) (e : Bool) (j : Nat) (h : (expL (cs.drop j) j e).1 = 0)
    (hp : (expL (cs.drop j) j e).2 < cs.length) :
    expL ((cs ++ t).drop j) j e = expL (cs.drop j) j e := by
  by_cases hjb : cs.length ≤ j
  · rw [expL_end cs e j hjb] at hp; simp [endS_bd] at hp; omega
  have hjl : j < cs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, cs[j]? = some c := ⟨cs[j], List.getElem?_eq_getElem hjl⟩
  have a0 := apL_get t h0
  by_cases hce : c = 101#8 ∨ c = 69#8
  · rw [expL_e cs e j c h0 hce] at h hp ⊢
    rw [expL_e (cs ++ t) e j c a0 hce]
    rcases h1 : cs[j + 1]? with _ | s
    · simp only [h1] at h
      unfold expAt at h; simp [h1] at h
    · rw [apL_get t h1]
      simp only [h1] at h hp ⊢
      exact expAt_ap cs t e _ h hp
  · rw [expL_noe cs e j c h0 hce, expL_noe _ e j c a0 hce]

theorem fracL_ap (cs t : List w8) (e : Bool) (j : Nat) (h : (fracL (cs.drop j) j e).1 = 0)
    (hp : (fracL (cs.drop j) j e).2 < cs.length) :
    fracL ((cs ++ t).drop j) j e = fracL (cs.drop j) j e := by
  by_cases hjb : cs.length ≤ j
  · rw [fracL_end cs e j hjb] at hp; simp [endS_bd] at hp; omega
  have hjl : j < cs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, cs[j]? = some c := ⟨cs[j], List.getElem?_eq_getElem hjl⟩
  have a0 := apL_get t h0
  by_cases hd : c = 46#8
  · subst hd
    rw [fracL_dot cs e j h0] at h hp ⊢
    rw [fracL_dot (cs ++ t) e j a0]
    rcases h1 : cs[j + 1]? with _ | d
    · simp [h1] at h
    · rw [apL_get t h1]
      simp only [h1] at h hp ⊢
      by_cases hdd : isDig d = true
      · simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp ⊢
        have hb2 := expL_bd (cs.drop (digEnd cs (j + 1))) (digEnd cs (j + 1)) e
        rw [digEnd_ap cs t (j + 1) (by omega)]
        exact expL_ap cs t e _ h hp
      · simp [hdd] at h
  · rw [fracL_nodot cs e j c h0 hd] at h hp ⊢
    rw [fracL_nodot _ e j c a0 hd]
    exact expL_ap cs t e j h hp

theorem intL_ap (cs t : List w8) (e : Bool) (j : Nat) (h : (intL (cs.drop j) j e).1 = 0)
    (hp : (intL (cs.drop j) j e).2 < cs.length) :
    intL ((cs ++ t).drop j) j e = intL (cs.drop j) j e := by
  by_cases hjb : cs.length ≤ j
  · rw [List.drop_eq_nil_of_le hjb, intL_nil'] at hp; simp [endS_bd] at hp; omega
  have hjl : j < cs.length := by omega
  obtain ⟨c, h0⟩ : ∃ c, cs[j]? = some c := ⟨cs[j], List.getElem?_eq_getElem hjl⟩
  have a0 := apL_get t h0
  by_cases hz : c = 48#8
  · subst hz
    rw [intL_zero cs e j h0] at h hp ⊢
    rw [intL_zero _ e j a0]
    exact fracL_ap cs t e (j + 1) h hp
  · rw [intL_dig cs e j c h0 hz] at h hp ⊢
    rw [intL_dig _ e j c a0 hz]
    have hb2 := fracL_bd (cs.drop (digEnd cs j)) (digEnd cs j) e
    rw [digEnd_ap cs t j (by omega)]
    exact fracL_ap cs t e _ h hp

theorem numL_ap (cs t : List w8) (e : Bool) (i : Nat) (h : (numL (cs.drop i) i e).1 = 0)
    (hp : (numL (cs.drop i) i e).2 < cs.length) :
    numL ((cs ++ t).drop i) i e = numL (cs.drop i) i e := by
  by_cases hib : cs.length ≤ i
  · rw [List.drop_eq_nil_of_le hib] at h; simp [numL] at h
  have hil : i < cs.length := by omega
  obtain ⟨c0, h0⟩ : ∃ c, cs[i]? = some c := ⟨cs[i], List.getElem?_eq_getElem hil⟩
  have a0 := apL_get t h0
  by_cases hm : c0 = 45#8
  · subst hm
    rw [numL_neg cs e i h0] at h hp ⊢
    rw [numL_neg _ e i a0]
    rcases h1 : cs[i + 1]? with _ | d
    · simp [h1] at h
    · rw [apL_get t h1]
      simp only [h1] at h hp ⊢
      by_cases hdd : isDig d = true
      · simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h hp ⊢
        exact intL_ap cs t e (i + 1) h hp
      · simp [hdd] at h
  · rw [numL_pos cs e i c0 h0 hm] at h hp ⊢
    rw [numL_pos _ e i c0 a0 hm]
    exact intL_ap cs t e i h hp

/-! ## Literals and scalars -/

theorem litL_ap : ∀ (lit cs t : List w8) (j : Nat), (litL cs j lit).1 = 0 →
    litL (cs ++ t) j lit = litL cs j lit
  | [], cs, t, j, _ => by
    rcases cs with _ | ⟨c, r⟩ <;> rcases t with _ | ⟨d, t⟩ <;> simp [litL]
  | l :: ls, [], t, j, h => by simp [litL] at h
  | l :: ls, c :: r, t, j, h => by
    simp only [List.cons_append, litL] at h ⊢
    by_cases hcl : c = l
    · simp only [if_pos hcl] at h ⊢
      exact litL_ap ls r t (j + 1) h
    · simp only [if_neg hcl]

theorem scalarL_ap (cs t : List w8) (e : Bool) (h : (scalarL cs 0 e).1 = 0)
    (hp : (scalarL cs 0 e).2 < cs.length) : scalarL (cs ++ t) 0 e = scalarL cs 0 e := by
  rcases cs with _ | ⟨c, r⟩
  · simp [scalarL] at h
  rw [List.cons_append]
  unfold scalarL at h hp ⊢
  simp only at h hp ⊢
  by_cases h34 : c = 34#8
  · simp only [if_pos h34] at h hp ⊢
    exact strL_ap (c :: r) t 1 h
  simp only [if_neg h34] at h hp ⊢
  by_cases hn : c = 45#8 ∨ isDig c = true
  · simp only [if_pos hn] at h hp ⊢
    exact numL_ap (c :: r) t e 0 h hp
  simp only [if_neg hn] at h hp ⊢
  by_cases h116 : c = 116#8
  · simp only [if_pos h116] at h hp ⊢
    exact litL_ap _ (c :: r) t 0 h
  simp only [if_neg h116] at h hp ⊢
  by_cases h102 : c = 102#8
  · simp only [if_pos h102] at h hp ⊢
    exact litL_ap _ (c :: r) t 0 h
  simp only [if_neg h102] at h hp ⊢
  by_cases h110 : c = 110#8
  · simp only [if_pos h110] at h hp ⊢
    exact litL_ap _ (c :: r) t 0 h
  simp only [if_neg h110] at h
  simp at h

theorem scalarL_ap_at (cs t : List w8) (e : Bool) (i : Nat) (h : (scalarL cs i e).1 = 0)
    (hp : (scalarL cs i e).2 < i + cs.length) : scalarL (cs ++ t) i e = scalarL cs i e := by
  rw [scalarL_at cs i e] at h hp ⊢
  rw [scalarL_at (cs ++ t) i e]
  simp only at h hp
  rw [scalarL_ap cs t e h (by omega)]

/-! ## The scanner's loop -/

/-- **The scanner reads no further than a Done index**: a run with `eof` that is Done at `p`
before the end of its input is the same run whatever follows. Inside an
open container, the closing delimiter terminates the value even at EOF. -/
theorem goL_ap_of_open : ∀ (L : Nat) (cs : List w8), cs.length ≤ L →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool) (t : List w8),
    (goL cs i stk st eOK true).1 = 0 → (stk = [] → (goL cs i stk st eOK true).2 < i + cs.length) →
    goL (cs ++ t) i stk st eOK true = goL cs i stk st eOK true := by
  intro L
  induction L with
  | zero =>
    intro cs hL i stk st eOK t h
    have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [goL_nil] at h; simp at h
  | succ L ih =>
    intro cs hL i stk st eOK t h hp
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at h; simp at h
    simp only [List.length_cons] at hL hp
    rw [List.cons_append]
    have step : ∀ (stk' : List w8) (st' : Nat) (eOK' : Bool),
        (∀ r' : List w8, goL (c :: r') i stk st eOK true = goL r' (i + 1) stk' st' eOK' true) →
        (stk' = [] → stk = []) →
        goL (c :: (r ++ t)) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro stk' st' eOK' e keep
      rw [e r] at h hp
      rw [e (r ++ t), e r]
      exact ih r (by omega) (i + 1) stk' st' eOK' t h (by intro hn; have := hp (keep hn); omega)
    have same : (∀ r' : List w8, goL (c :: r') i stk st eOK true = (0, i + 1)) →
        goL (c :: (r ++ t)) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro e; rw [e, e]
    have bad : ∀ k : Nat, (∀ r' : List w8, goL (c :: r') i stk st eOK true = (2, k)) →
        goL (c :: (r ++ t)) i stk st eOK true = goL (c :: r) i stk st eOK true := by
      intro k e; rw [e r] at h; simp at h
    by_cases hsp : spB c = true
    · exact step stk st eOK (fun r' => goL_space i stk st eOK true c r' hsp) (fun h => h)
    simp only [Bool.not_eq_true] at hsp
    by_cases hst0 : st = 0
    · subst hst0
      by_cases ho : c = 91#8 ∨ c = 123#8
      · by_cases hd : maxDepth ≤ stk.length
        · apply bad i
          intro r'
          rw [goL.eq_def]
          simp [hsp, ho, hd]
        · exact step _ _ true (fun r' => goL_open i stk eOK true c r' ho (by omega)) (by simp)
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
          · exact step s 1 false (fun r' => by rw [goL_close0, if_neg hs]) (fun h => (hs h).elim)
        · exact bad i (fun r' => goL_close_bad r' stk i eOK true h93)
      -- a scalar
      have e0 := fun r' => goL_scalar i stk eOK true c r' hsp hc1 hc2 hc3
      rw [e0 r] at h hp
      rw [e0 (r ++ t), e0 r]
      simp only [Bool.true_and] at h hp ⊢
      have hbd := scalarL_bd (c :: r) i stk.isEmpty
      by_cases hP : (scalarL (c :: r) i stk.isEmpty).1 = 0
      · have hb3 := hbd.2.2 hP
        have hcond : (scalarL (c :: r) i stk.isEmpty).2 < i + (c :: r).length := by
          simp only [List.length_cons]
          by_cases hstk : stk = []
          · subst hstk
            simp only [hP, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
              if_true, ite_true, ↓reduceIte] at hp
            exact hp trivial
          · simp only [hP, hstk, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
              ↓reduceIte] at h hp
            apply Classical.byContradiction; intro he
            rw [List.drop_eq_nil_of_le (by omega), goL_nil] at h
            simp at h
        have key : scalarL (c :: (r ++ t)) i stk.isEmpty = scalarL (c :: r) i stk.isEmpty :=
          scalarL_ap_at (c :: r) t stk.isEmpty i hP hcond
        rw [key]
        by_cases hstk : stk = []
        · subst hstk
          simp only [hP, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false, if_true,
            ite_true, ↓reduceIte]
        · simp only [hP, hstk, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte] at h hp ⊢
          have hlo2 := goL_lo true _ _ rfl _ stk 1 false h
          simp only [List.length_cons] at hbd
          rw [apL_drop r t _ (by omega)]
          exact ih _ (by simp; omega) _ stk 1 false t h (fun hn => (hstk hn).elim)
      · simp only [hP, ne_eq, not_false_eq_true, if_true, ite_true, ↓reduceIte] at h
    by_cases hst1 : st = 1
    · subst hst1
      rcases stk with _ | ⟨top, s⟩
      · exact bad i (fun r' => by rw [goL.eq_def]; simp [hsp])
      by_cases h44 : c = 44#8
      · subst h44
        exact step (top :: s) _ eOK (fun r' => goL_comma i eOK true r' top s) (by simp)
      by_cases hcl : (c = 93#8 ∧ top = 91#8) ∨ (c = 125#8 ∧ top = 123#8)
      · by_cases hs : s = []
        · subst hs
          exact same (fun r' => by rw [goL_close1 i eOK true c r' top [] hcl]; simp)
        · exact step s 1 eOK (fun r' => by rw [goL_close1 i eOK true c r' top s hcl, if_neg hs]) (fun h => (hs h).elim)
      · exact bad i (fun r' => goL_bad1 c top r' s i eOK true hsp h44 hcl)
    by_cases hst2 : st = 2
    · subst hst2
      by_cases hcl : c = 125#8 ∧ eOK = true
      · obtain ⟨rfl, rfl⟩ := hcl
        rcases stk with _ | ⟨top, s⟩
        · exact same (fun r' => by rw [goL.eq_def]; simp [spB])
        by_cases hs : s = []
        · subst hs
          exact same (fun r' => by rw [goL_close2]; simp)
        · exact step s 1 false (fun r' => by rw [goL_close2, if_neg hs]) (fun h => (hs h).elim)
      by_cases h34 : c = 34#8
      · subst h34
        have e0 := fun r' => goL_key i stk eOK true r'
        rw [e0 r] at h hp
        rw [e0 (r ++ t), e0 r]
        simp only at h hp ⊢
        have hbd := strL_bd r (i + 1)
        by_cases hQ : (strL r (i + 1)).1 = 0
        · simp only [hQ, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte] at h hp
          have hb3 := hbd.2.2 hQ
          have hlo2 := goL_lo true _ _ rfl _ stk 3 false h
          have key : strL (r ++ t) (i + 1) = strL r (i + 1) := by
            rw [strL_at (r ++ t) (i + 1), strL_at r (i + 1)]
            rw [strL_at r (i + 1)] at hQ
            simp only at hQ
            have := strL_ap r t 0 (by simpa using hQ)
            simp only [List.drop_zero] at this
            rw [this]
          rw [key]
          simp only [hQ, ne_eq, eq_self_iff_true, not_true_eq_false, if_false, ite_false,
            ↓reduceIte]
          rw [apL_drop r t _ (by omega)]
          exact ih _ (by simp; omega) _ stk 3 false t h (by intro hn; have := hp hn; simp; omega)
        · simp only [hQ, ne_eq, not_false_eq_true, if_true, ite_true, ↓reduceIte] at h
      · exact bad i (fun r' => goL_bad2 c r' stk i eOK true hsp hcl h34)
    -- state 3 (any other state behaves as 3)
    have e3 : ∀ r' : List w8, goL (c :: r') i stk st eOK true =
        if c ≠ 58#8 then (2, i) else goL r' (i + 1) stk 0 eOK true := by
      intro r'
      rw [goL.eq_def]; simp [hsp, hst0, hst1, hst2]
    by_cases h58 : c = 58#8
    · subst h58
      exact step stk 0 eOK (fun r' => by rw [e3 r']; simp) (fun h => h)
    · exact bad i (fun r' => by rw [e3 r', if_pos h58])

/-- The original strict-end form, including top-level numbers. -/
theorem goL_ap (L : Nat) (cs : List w8) (hl : cs.length ≤ L)
    (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool) (t : List w8)
    (h : (goL cs i stk st eOK true).1 = 0) (hp : (goL cs i stk st eOK true).2 < i + cs.length) :
    goL (cs ++ t) i stk st eOK true = goL cs i stk st eOK true :=
  goL_ap_of_open L cs hl i stk st eOK t h (fun _ => hp)

/-- A response that starts with an object or array and ends exactly at
its closing delimiter has no successfully scanned proper prefix. This
lets a client use a prefix-only ReadAll contract without assuming EOF. -/
theorem container_prefix_eq {c : w8} {rest bs : List w8}
    (hc : c = 91#8 ∨ c = 123#8)
    (hfull : scanL (c :: rest) true = (0, (c :: rest).length))
    (hp : bs <+: c :: rest) (hok : (scanL bs true).1 = 0) :
    bs = c :: rest := by
  have hle := scanL_le bs true
  obtain ⟨tail, he⟩ := hp
  rw [← he] at hfull ⊢
  cases bs with
  | nil => simp [scanL, goL_nil] at hok
  | cons hd xs =>
    rw [List.cons_append] at he
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have hs : scanL (hd :: xs ++ tail) true = scanL (hd :: xs) true := by
      unfold scanL at hok ⊢
      rw [List.cons_append, goL_open 0 [] false true hd _ hc (by decide),
        goL_open 0 [] false true hd _ hc (by decide)]
      rw [goL_open 0 [] false true hd _ hc (by decide)] at hok
      exact goL_ap_of_open xs.length xs (Nat.le_refl _) _ _ _ _ tail hok (by simp)
    rw [hs] at hfull
    rw [hfull] at hle
    simp only [List.length_append] at hle
    have : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]

/-- **A scan with `eof` Done before the end of its input is Done at the same index whatever
follows.** -/
theorem scanL_append (cs t : List w8) (m : Nat) (h : scanL cs true = (0, m))
    (hm : m < cs.length) : scanL (cs ++ t) true = (0, m) := by
  unfold scanL at h ⊢
  rw [goL_ap cs.length cs (Nat.le_refl _) 0 [] 0 false t (by rw [h]) (by rw [h]; simpa using hm), h]

end JsonScan

namespace Perennial

namespace encoding.json

theorem leadSpace_ap (bs t : List w8) (h : leadSpace bs < bs.length) :
    leadSpace (bs ++ t) = leadSpace bs := by
  rw [leadSpace_takeWhile] at h ⊢
  rw [leadSpace_takeWhile, JsonScan.apL_tw _ bs t h]

theorem skipFrom_ap (bs t : List w8) (k : Nat) (h : skipFrom bs k < bs.length) :
    skipFrom (bs ++ t) k = skipFrom bs k := by
  unfold skipFrom at h ⊢
  rw [JsonScan.apL_drop bs t k (by omega),
    leadSpace_ap _ t (by rw [List.length_drop]; omega)]

theorem arrLoop_lt (bs : List w8) (f k : Nat) {es : List (List w8)}
    (h : arrLoop bs f k = some es) : k < bs.length := by
  apply Classical.byContradiction
  intro hk
  cases f with
  | zero => simp [arrLoop] at h
  | succ f =>
    unfold arrLoop at h
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp [JsonScan.scanL, JsonScan.goL_nil] at h

/-- `arrLoop` of a prefix that is `some` (with any fuel at least as large) is the same on the whole
input. -/
theorem arrLoop_ap (bs t : List w8) : ∀ (f f' k : Nat) {es : List (List w8)}, f ≤ f' →
    arrLoop bs f k = some es → arrLoop (bs ++ t) f' k = some es := by
  intro f
  induction f with
  | zero => intro f' k es _ h; simp [arrLoop] at h
  | succ f ih =>
    intro f' k es hf h
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    have hk := arrLoop_lt bs _ _ h
    unfold arrLoop at h ⊢
    by_cases hs0 : ¬ (JsonScan.scanL (bs.drop k) true).1 = 0
    · rw [if_neg hs0] at h; cases h
    simp only [Classical.not_not] at hs0
    rw [if_pos hs0] at h
    generalize hm : (JsonScan.scanL (bs.drop k) true).2 = m at h hs0
    have hscan : JsonScan.scanL (bs.drop k) true = (0, m) := Prod.ext hs0 hm
    generalize hs : skipFrom bs (k + m) = s at h
    -- the byte after the element is in `bs`
    have hsl : s < bs.length := by
      by_cases h93 : bs[s]? = some 93#8
      · exact JsonScan.lt_of_get h93
      by_cases h44 : bs[s]? = some 44#8
      · exact JsonScan.lt_of_get h44
      rw [if_neg h93, if_neg h44] at h; cases h
    have hms : k + m ≤ s := by rw [← hs]; unfold skipFrom; omega
    have hD : (bs ++ t).drop k = bs.drop k ++ t := JsonScan.apL_drop bs t k (by omega)
    have hscan' : JsonScan.scanL ((bs ++ t).drop k) true = (0, m) := by
      rw [hD]
      exact JsonScan.scanL_append _ t m hscan (by rw [List.length_drop]; omega)
    have htake : ((bs ++ t).drop k).take m = (bs.drop k).take m := by
      rw [hD, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    have hs' : skipFrom (bs ++ t) (k + m) = s := by
      rw [skipFrom_ap bs t (k + m) (by omega), hs]
    have hget : (bs ++ t)[s]? = bs[s]? := JsonScan.apL_get' bs t s hsl
    simp only [hscan', hs', hget, htake, if_true, ite_true, ↓reduceIte]
    by_cases h93 : bs[s]? = some 93#8
    · rw [if_pos h93] at h ⊢; exact h
    rw [if_neg h93] at h ⊢
    by_cases h44 : bs[s]? = some 44#8
    · rw [if_pos h44] at h ⊢
      cases hl : arrLoop bs f (s + 1) with
      | none => rw [hl] at h; cases h
      | some es' =>
        rw [hl] at h
        rw [ih f'' (s + 1) (by omega) hl]
        exact h
    · rw [if_neg h44] at h; cases h

/-- **`arrElems` of a prefix**: if `arrElems bs` is `some`, it is the same on any input `bs` is a
prefix of (every byte `unmarshalSlice`'s loop reads is inside `bs`, and each element's scan is Done
before the `]`/`,` after it). -/
theorem arrElems_prefix {bs w : List w8} {es : List (List w8)} (hp : bs <+: w)
    (h : arrElems bs = some es) : arrElems w = some es := by
  obtain ⟨t, rfl⟩ := hp
  unfold arrElems at h ⊢
  by_cases h91 : ¬ bs[leadSpace bs]? = some 91#8
  · rw [if_neg h91] at h; cases h
  simp only [Classical.not_not] at h91
  rw [if_pos h91] at h
  have hl := JsonScan.lt_of_get h91
  rw [leadSpace_ap bs t hl, JsonScan.apL_get t h91, if_pos rfl]
  by_cases h93 : bs[skipFrom bs (leadSpace bs + 1)]? = some 93#8
  · have hsl := JsonScan.lt_of_get h93
    rw [if_pos h93] at h
    rw [skipFrom_ap bs t _ hsl, JsonScan.apL_get t h93, if_pos rfl]
    exact h
  rw [if_neg h93] at h
  have hsl := arrLoop_lt bs _ _ h
  rw [skipFrom_ap bs t _ hsl, JsonScan.apL_get' bs t _ hsl, if_neg h93]
  exact arrLoop_ap bs t bs.length _ _ (by simp) h

end encoding.json
end Perennial
