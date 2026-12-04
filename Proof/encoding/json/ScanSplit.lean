/-
The scanner on an array's elements (for the encoding/json model's slice route, `unmarshalSlice`):
inside a valid array, the scan of one element from its start (with `eof`, as `unmarshalSlice` calls
`JSONModelScan(data[k:], true)`) is Done at the element's end, and the array's scan goes on from
there in the state after a value. Pure.

- `strL_shift`, ..., `scalarL_shift`: the helpers' indices are offsets from their start;
- `scalarL_eof`: a scalar Done without `eof` is Done, at the same index, with it;
- `goL_nest`: inside a value (a non-empty stack of its own), the array's run and the element's run
  agree until the element closes;
- `goL_elem`: an element at the array's level (from the whitespace before it), the element's
  scan `goL cs i0 [] 0 false true` is Done after `m ≥ 1` bytes and the array's run goes on after it;
- `goL_after`: after an element, past whitespace, a `]` (the end) or a `,` (the next element).
Lean-first (no Rocq counterpart).
-/
module

public import Net.Proof.models_lab.jsoncodec.Scan.Bounds
public import Net.Proof.models_lab.jsoncodec.Scan.Idx

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace JsonScan

open Perennial

/-! ## Indices are offsets -/

theorem endS_shift (eof : Bool) (j d : Nat) : endS eof (j + d) = ((endS eof j).1, (endS eof j).2 + d) := by
  cases eof <;> rfl

theorem digitsL_shift (cs : List w8) (j d : Nat) :
    digitsL cs (j + d) = ((digitsL cs j).1 + d, (digitsL cs j).2) := by
  induction cs generalizing j with
  | nil => simp [digitsL]
  | cons c r ih =>
    simp only [digitsL]
    split
    · rw [show j + d + 1 = (j + 1) + d by omega, ih]
    · rfl

theorem strL_shift (d : Nat) (cs : List w8) (k : Nat) :
    strL cs (k + d) = ((strL cs k).1, (strL cs k).2 + d) := by
  have hc : ∀ a b : Nat, a + d + b = a + b + d := fun a b => by omega
  induction cs, k using strL.induct <;> unfold strL <;>
    (try simp_all [hc]) <;> (try omega)
  all_goals (split <;> rfl)

theorem litL_shift (cs : List w8) (j d : Nat) (lit : List w8) :
    litL cs (j + d) lit = ((litL cs j lit).1, (litL cs j lit).2 + d) := by
  induction cs generalizing j lit with
  | nil => cases lit <;> simp [litL]
  | cons c r ih =>
    cases lit with
    | nil => simp [litL]
    | cons l ls =>
      simp only [litL]
      split
      · rw [show j + d + 1 = (j + 1) + d by omega, ih]
      · rfl

theorem expL_shift (cs : List w8) (j d : Nat) (eof : Bool) :
    expL cs (j + d) eof = ((expL cs j eof).1, (expL cs j eof).2 + d) := by
  unfold expL
  rcases cs with _ | ⟨c, r⟩
  · exact endS_shift eof j d
  · simp only
    by_cases hc : c = 101#8 ∨ c = 69#8
    · simp only [hc, if_true, ite_true]
      rcases r with _ | ⟨s, r'⟩
      · first | rfl | (simp <;> omega)
      · by_cases hs : s = 43#8 ∨ s = 45#8
        · simp only [hs, if_true, ite_true]
          rcases r' with _ | ⟨t, r''⟩
          · first | rfl | (simp <;> omega)
          · by_cases ht : isDig t = true
            · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
              rw [show j + d + 2 = (j + 2) + d by omega, digitsL_shift]
              generalize digitsL (t :: r'') (j + 2) = q
              rcases q with ⟨a, _ | ⟨x, y⟩⟩
              · exact endS_shift eof a d
              · rfl
            · simp only [ht, Bool.not_false, if_true, ite_true]; first | rfl | (simp <;> omega)
        · simp only [hs, if_false, ite_false]
          by_cases ht : isDig s = true
          · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
            rw [show j + d + 1 = (j + 1) + d by omega, digitsL_shift]
            generalize digitsL (s :: r') (j + 1) = q
            rcases q with ⟨a, _ | ⟨x, y⟩⟩
            · exact endS_shift eof a d
            · rfl
          · simp only [ht, Bool.not_false, if_true, ite_true]; first | rfl | (simp <;> omega)
    · simp only [hc, if_false, ite_false]

theorem fracL_shift (cs : List w8) (j d : Nat) (eof : Bool) :
    fracL cs (j + d) eof = ((fracL cs j eof).1, (fracL cs j eof).2 + d) := by
  unfold fracL
  rcases cs with _ | ⟨c, r⟩
  · exact endS_shift eof j d
  · simp only
    by_cases hc : c = 46#8
    · simp only [hc, if_true, ite_true]
      rcases r with _ | ⟨t, r'⟩
      · first | rfl | (simp <;> omega)
      · by_cases ht : isDig t = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
          rw [show j + d + 1 = (j + 1) + d by omega, digitsL_shift]
          generalize digitsL (t :: r') (j + 1) = q
          rcases q with ⟨a, _ | ⟨x, y⟩⟩
          · exact endS_shift eof a d
          · exact expL_shift _ a d eof
        · simp only [ht, Bool.not_false, if_true, ite_true]; first | rfl | (simp <;> omega)
    · simp only [hc, if_false, ite_false]
      exact expL_shift _ j d eof

theorem intL_shift (cs : List w8) (j d : Nat) (eof : Bool) :
    intL cs (j + d) eof = ((intL cs j eof).1, (intL cs j eof).2 + d) := by
  rw [intL_eq, intL_eq]
  rcases cs with _ | ⟨c, r⟩
  · exact fracL_shift [] j d eof
  · simp only
    by_cases hc : c = 48#8
    · simp only [hc, if_true, ite_true]
      rw [show j + d + 1 = (j + 1) + d by omega]
      exact fracL_shift r (j + 1) d eof
    · simp only [hc, if_false, ite_false]
      rw [digitsL_shift]
      exact fracL_shift _ _ d eof

theorem numL_shift (cs : List w8) (i d : Nat) (eof : Bool) :
    numL cs (i + d) eof = ((numL cs i eof).1, (numL cs i eof).2 + d) := by
  unfold numL
  rcases cs with _ | ⟨c, r⟩
  · rfl
  · simp only
    by_cases hc : c = 45#8
    · simp only [hc, if_true, ite_true]
      rcases r with _ | ⟨t, r'⟩
      · first | rfl | (simp <;> omega)
      · by_cases ht : isDig t = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
          rw [show i + d + 1 = (i + 1) + d by omega]
          exact intL_shift _ _ d eof
        · simp only [ht, Bool.not_false, if_true, ite_true]; first | rfl | (simp <;> omega)
    · simp only [hc, if_false, ite_false]
      exact intL_shift _ _ d eof

theorem scalarL_shift (cs : List w8) (i d : Nat) (eof : Bool) :
    scalarL cs (i + d) eof = ((scalarL cs i eof).1, (scalarL cs i eof).2 + d) := by
  unfold scalarL
  rcases cs with _ | ⟨c, r⟩
  · rfl
  · simp only
    split
    · rw [show i + d + 1 = (i + 1) + d by omega]; exact strL_shift d r (i + 1)
    · split
      · exact numL_shift _ _ d eof
      · split
        · exact litL_shift _ _ d _
        · split
          · exact litL_shift _ _ d _
          · split
            · exact litL_shift _ _ d _
            · rfl

/-- From index `0`. -/
theorem scalarL_at (cs : List w8) (i : Nat) (eof : Bool) :
    scalarL cs i eof = ((scalarL cs 0 eof).1, (scalarL cs 0 eof).2 + i) := by
  simpa using scalarL_shift cs 0 i eof

theorem strL_at (cs : List w8) (i : Nat) :
    strL cs i = ((strL cs 0).1, (strL cs 0).2 + i) := by
  simpa using strL_shift i cs 0

/-! ## `eof` only matters at the end of the input -/

theorem endS_false (j : Nat) : endS false j = (1, j) := rfl

theorem expL_eof (cs : List w8) (j : Nat) (h : (expL cs j false).1 = 0) :
    expL cs j true = expL cs j false := by
  unfold expL at h ⊢
  rcases cs with _ | ⟨c, r⟩
  · simp [endS] at h
  · simp only at h ⊢
    by_cases hc : c = 101#8 ∨ c = 69#8
    · simp only [hc, if_true, ite_true] at h ⊢
      rcases r with _ | ⟨s, r'⟩
      · simp at h
      · by_cases hs : s = 43#8 ∨ s = 45#8
        · simp only [hs, if_true, ite_true] at h ⊢
          rcases r' with _ | ⟨t, r''⟩
          · simp at h
          · by_cases ht : isDig t = true
            · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h ⊢
              generalize digitsL (t :: r'') (j + 2) = q at h ⊢
              rcases q with ⟨a, _ | ⟨x, y⟩⟩
              · simp [endS] at h
              · rfl
            · simp only [ht, Bool.not_false, if_true, ite_true] at h ⊢
        · simp only [hs, if_false, ite_false] at h ⊢
          by_cases ht : isDig s = true
          · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h ⊢
            generalize digitsL (s :: r') (j + 1) = q at h ⊢
            rcases q with ⟨a, _ | ⟨x, y⟩⟩
            · simp [endS] at h
            · rfl
          · simp only [ht, Bool.not_false, if_true, ite_true] at h ⊢
    · simp only [hc, if_false, ite_false] at h ⊢

theorem fracL_eof (cs : List w8) (j : Nat) (h : (fracL cs j false).1 = 0) :
    fracL cs j true = fracL cs j false := by
  unfold fracL at h ⊢
  rcases cs with _ | ⟨c, r⟩
  · simp [endS] at h
  · simp only at h ⊢
    by_cases hc : c = 46#8
    · simp only [hc, if_true, ite_true] at h ⊢
      rcases r with _ | ⟨t, r'⟩
      · simp at h
      · by_cases ht : isDig t = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h ⊢
          generalize digitsL (t :: r') (j + 1) = q at h ⊢
          rcases q with ⟨b, _ | ⟨u, v⟩⟩
          · simp [endS] at h
          · exact expL_eof _ _ h
        · simp only [ht, Bool.not_false, if_true, ite_true] at h ⊢
    · simp only [hc, if_false, ite_false] at h ⊢
      exact expL_eof _ _ h

theorem intL_eof (cs : List w8) (j : Nat) (h : (intL cs j false).1 = 0) :
    intL cs j true = intL cs j false := by
  rw [intL_eq] at h ⊢; rw [intL_eq]
  exact fracL_eof _ _ h

theorem numL_eof (cs : List w8) (i : Nat) (h : (numL cs i false).1 = 0) :
    numL cs i true = numL cs i false := by
  unfold numL at h ⊢
  rcases cs with _ | ⟨c, r⟩
  · rfl
  · simp only at h ⊢
    by_cases hc : c = 45#8
    · simp only [hc, if_true, ite_true] at h ⊢
      rcases r with _ | ⟨t, r'⟩
      · rfl
      · by_cases ht : isDig t = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h ⊢
          exact intL_eof _ _ h
        · simp only [ht, Bool.not_false, if_true, ite_true]
    · simp only [hc, if_false, ite_false] at h ⊢
      exact intL_eof _ _ h

theorem scalarL_eof (cs : List w8) (i : Nat) (h : (scalarL cs i false).1 = 0) :
    scalarL cs i true = scalarL cs i false := by
  unfold scalarL at h ⊢
  rcases cs with _ | ⟨c, r⟩
  · rfl
  · simp only at h ⊢
    by_cases h1 : c = 34#8
    · simp only [h1, if_true, ite_true]
    · simp only [h1, if_false, ite_false] at h ⊢
      by_cases h2 : c = 45#8 ∨ isDig c = true
      · simp only [h2, if_true, ite_true] at h ⊢; exact numL_eof _ _ h
      · simp only [h2, if_false, ite_false]

/-! ## One element of an array -/

theorem scalarL_close (r : List w8) (i : Nat) (eof : Bool) : scalarL (93#8 :: r) i eof = (2, i) := by
  simp [scalarL, isDig]

theorem goL_close_bad (r stk : List w8) (i : Nat) (eOK eof : Bool)
    (h : ¬(eOK = true ∧ stk.head? = some 91#8)) :
    goL (93#8 :: r) i stk 0 eOK eof = (2, i) := by
  by_cases he : eOK = true
  · have hh : stk.head? ≠ some 91#8 := fun hh => h ⟨he, hh⟩
    subst he; rw [goL.eq_def]; simp [spB, hh, scalarL_close]
  · simp only [Bool.not_eq_true] at he; subst he
    rw [goL.eq_def]; simp [spB, scalarL_close]

theorem goL_scalar_cons (c : w8) (r : List w8) (top : w8) (s : List w8) (i : Nat) (eOK eof : Bool)
    (hs : spB c = false) (hc1 : c ≠ 91#8) (hc2 : c ≠ 123#8) (hc3 : c ≠ 93#8) :
    goL (c :: r) i (top :: s) 0 eOK eof =
      if (scalarL (c :: r) i false).1 ≠ 0 then scalarL (c :: r) i false
      else goL (r.drop ((scalarL (c :: r) i false).2 - i - 1)) (scalarL (c :: r) i false).2
        (top :: s) 1 false eof := by
  rw [goL_scalar i (top :: s) eOK eof c r hs hc1 hc2 hc3]
  simp

theorem spB_open {c : w8} (h : c = 91#8 ∨ c = 123#8) : spB c = false := by
  rcases h with rfl | rfl <;> decide

/-- **Inside a value**: the element's run (stack `stk`, from `i0`, with `eof`) and the array's run
(stack `stk ++ base`, from `i`) agree until the element's stack closes, after `m ≥ 1` bytes. -/
theorem goL_nest (eof : Bool) (base : List w8) (hb : base ≠ []) :
    ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i0 i : Nat) (stk : List w8) (st : Nat) (eOK : Bool), stk ≠ [] → (st = 1 → eOK = false) →
    (goL cs i (stk ++ base) st eOK eof).1 = 0 →
    ∃ m, 1 ≤ m ∧ m ≤ cs.length ∧ goL cs i0 stk st eOK true = (0, i0 + m) ∧
      goL cs i (stk ++ base) st eOK eof = goL (cs.drop m) (i + m) base 1 false eof := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i0 i stk st eOK hstk hinv hdone
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at hdone; simp at hdone
    simp only [List.length_cons] at hn
    have IH : ∀ (cs' : List w8), cs'.length < n → ∀ i0' i' stk' st' eOK', stk' ≠ [] →
        (st' = 1 → eOK' = false) → (goL cs' i' (stk' ++ base) st' eOK' eof).1 = 0 →
        ∃ m, 1 ≤ m ∧ m ≤ cs'.length ∧ goL cs' i0' stk' st' eOK' true = (0, i0' + m) ∧
          goL cs' i' (stk' ++ base) st' eOK' eof = goL (cs'.drop m) (i' + m) base 1 false eof :=
      fun cs' h => ih cs'.length h cs' rfl
    have hsb : stk ++ base ≠ [] := by simp [hb]
    -- a step to `r` at both indices plus one
    have step : ∀ (stk' : List w8) (st' : Nat) (eOK' : Bool), stk' ≠ [] → (st' = 1 → eOK' = false) →
        goL (c :: r) i0 stk st eOK true = goL r (i0 + 1) stk' st' eOK' true →
        goL (c :: r) i (stk ++ base) st eOK eof = goL r (i + 1) (stk' ++ base) st' eOK' eof →
        ∃ m, 1 ≤ m ∧ m ≤ (c :: r).length ∧ goL (c :: r) i0 stk st eOK true = (0, i0 + m) ∧
          goL (c :: r) i (stk ++ base) st eOK eof = goL ((c :: r).drop m) (i + m) base 1 false eof := by
      intro stk' st' eOK' hs' hi' e0 e1
      rw [e1] at hdone
      obtain ⟨m, hm1, hm2, h0, h1⟩ := IH r (by omega) (i0 + 1) (i + 1) stk' st' eOK' hs' hi' hdone
      refine ⟨m + 1, by omega, by simp; omega, ?_, ?_⟩
      · rw [e0, h0]; congr 1; omega
      · rw [e1, h1, List.drop_succ_cons]; congr 1; omega
    -- the element's stack closes here, after one byte
    have close1 : goL (c :: r) i0 stk st eOK true = (0, i0 + 1) →
        goL (c :: r) i (stk ++ base) st eOK eof = goL r (i + 1) base 1 false eof →
        ∃ m, 1 ≤ m ∧ m ≤ (c :: r).length ∧ goL (c :: r) i0 stk st eOK true = (0, i0 + m) ∧
          goL (c :: r) i (stk ++ base) st eOK eof = goL ((c :: r).drop m) (i + m) base 1 false eof := by
      intro e0 e1
      exact ⟨1, Nat.le_refl 1, by simp, e0, by rw [e1]; rfl⟩
    by_cases hsp : spB c = true
    · rw [goL_space _ _ _ _ _ _ _ hsp] at hdone
      exact step stk st eOK hstk hinv (goL_space _ _ _ _ _ _ _ hsp) (goL_space _ _ _ _ _ _ _ hsp)
    simp only [Bool.not_eq_true] at hsp
    rcases stk with _ | ⟨top, s⟩
    · exact absurd rfl hstk
    have hcons : (top :: s) ++ base = top :: (s ++ base) := rfl
    by_cases hst0 : st = 0
    · subst hst0
      by_cases ho : c = 91#8 ∨ c = 123#8
      · by_cases hd : maxDepth ≤ (top :: s ++ base).length
        · rw [goL.eq_def] at hdone
          simp only [hsp, ho, hd, Bool.false_eq_true, if_false, ite_false, if_true, ite_true] at hdone
          simp at hdone
        · have hd0 : (top :: s).length < maxDepth := by simp at hd ⊢; omega
          have hd1 : (top :: s ++ base).length < maxDepth := by omega
          exact step (c :: top :: s) _ true (by simp) (by intro h; split at h <;> simp_all)
            (goL_open _ _ _ _ _ _ ho hd0) (goL_open _ _ _ _ _ _ ho hd1)
      · by_cases h93 : c = 93#8
        · subst h93
          by_cases hcl : eOK = true ∧ (top :: s).head? = some 91#8
          · obtain ⟨rfl, htop⟩ := hcl
            simp only [List.head?_cons, Option.some.injEq] at htop
            subst htop
            have e1 : goL (93#8 :: r) i (91#8 :: s ++ base) 0 true eof =
                goL r (i + 1) (s ++ base) 1 false eof := by
              rw [hcons, goL_close0, if_neg (by simp [hb])]
            by_cases hs : s = []
            · subst hs
              exact close1 (by rw [goL_close0]; simp) (by rw [e1]; rfl)
            · exact step s 1 false hs (fun _ => rfl) (by rw [goL_close0, if_neg hs]) e1
          · rw [goL_close_bad _ _ _ _ _ (by simpa [hcons] using hcl)] at hdone
            simp at hdone
        · have hc1 : c ≠ 91#8 := fun h => ho (Or.inl h)
          have hc2 : c ≠ 123#8 := fun h => ho (Or.inr h)
          have e0 := goL_scalar_cons c r top s i0 eOK true hsp hc1 hc2 h93
          have e1 := goL_scalar_cons c r top (s ++ base) i eOK eof hsp hc1 hc2 h93
          rw [← hcons] at e1
          rw [scalarL_at _ i0] at e0
          rw [scalarL_at _ i] at e1
          have hbd := scalarL_bd (c :: r) 0 false
          generalize scalarL (c :: r) 0 false = P at e0 e1 hbd
          rw [e1] at hdone
          by_cases hP : P.1 = 0
          · simp only [hP, ne_eq, not_true, if_false, ite_false] at e0 e1 hdone
            simp only [List.length_cons] at hbd
            have hP1 := hbd.2.2 hP
            rw [show P.2 + i - i - 1 = P.2 - 1 by omega] at e1 hdone
            rw [show P.2 + i0 - i0 - 1 = P.2 - 1 by omega] at e0
            obtain ⟨m, hm1, hm2, h0, h1⟩ := IH (r.drop (P.2 - 1)) (by simp; omega) (P.2 + i0)
              (P.2 + i) (top :: s) 1 false (by simp) (fun _ => rfl) hdone
            refine ⟨P.2 + m, by omega, by simp at hm2 ⊢; omega, ?_, ?_⟩
            · rw [e0, h0]; congr 1; omega
            · rw [e1, h1]
              rw [show P.2 + m = (P.2 - 1 + m) + 1 by omega, List.drop_succ_cons, ← List.drop_drop]
              congr 1; omega
          · simp only [hP, ne_eq, not_false_eq_true, if_true, ite_true] at hdone <;>
              exact absurd hdone hP
    · by_cases hst1 : st = 1
      · subst hst1
        have hf := hinv rfl; subst hf
        by_cases h44 : c = 44#8
        · subst h44
          exact step (top :: s) _ false (by simp) (by intro h; split at h <;> simp_all)
            (goL_comma _ _ _ _ _ _) (by rw [hcons, goL_comma])
        · by_cases hcl : (c = 93#8 ∧ top = 91#8) ∨ (c = 125#8 ∧ top = 123#8)
          · have e1 : goL (c :: r) i (top :: s ++ base) 1 false eof =
                goL r (i + 1) (s ++ base) 1 false eof := by
              rw [hcons, goL_close1 _ _ _ _ _ _ _ hcl, if_neg (by simp [hb])]
            by_cases hs : s = []
            · subst hs
              exact close1 (by rw [goL_close1 _ _ _ _ _ _ _ hcl]; simp) (by rw [e1]; rfl)
            · exact step s 1 false hs (fun _ => rfl)
                (by rw [goL_close1 _ _ _ _ _ _ _ hcl, if_neg hs]) e1
          · rw [hcons, goL_bad1 _ _ _ _ _ _ _ hsp h44 hcl] at hdone; simp at hdone
      · by_cases hst2 : st = 2
        · subst hst2
          by_cases hcl : c = 125#8 ∧ eOK = true
          · obtain ⟨rfl, rfl⟩ := hcl
            have e1 : goL (125#8 :: r) i (top :: s ++ base) 2 true eof =
                goL r (i + 1) (s ++ base) 1 false eof := by
              rw [hcons, goL_close2, if_neg (by simp [hb])]
            by_cases hs : s = []
            · subst hs
              exact close1 (by rw [goL_close2]; simp) (by rw [e1]; rfl)
            · exact step s 1 false hs (fun _ => rfl) (by rw [goL_close2, if_neg hs]) e1
          · by_cases h34 : c = 34#8
            · subst h34
              have e0 := goL_key i0 (top :: s) eOK true r
              have e1 := goL_key i (top :: s ++ base) eOK eof r
              rw [strL_at _ (i0 + 1)] at e0
              rw [strL_at _ (i + 1)] at e1
              have hbd := strL_bd r 0
              generalize strL r 0 = Q at e0 e1 hbd
              rw [e1] at hdone
              by_cases hQ : Q.1 = 0
              · simp only [hQ, ne_eq, not_true, if_false, ite_false] at e0 e1 hdone
                rw [show Q.2 + (i + 1) - i - 1 = Q.2 by omega] at e1 hdone
                rw [show Q.2 + (i0 + 1) - i0 - 1 = Q.2 by omega] at e0
                obtain ⟨m, hm1, hm2, h0, h1⟩ := IH (r.drop Q.2) (by simp; omega) (Q.2 + (i0 + 1))
                  (Q.2 + (i + 1)) (top :: s) 3 false (by simp) (by simp) hdone
                refine ⟨Q.2 + 1 + m, by omega, by simp at hm2 ⊢; omega, ?_, ?_⟩
                · rw [e0, h0]; congr 1; omega
                · rw [e1, h1, show Q.2 + 1 + m = (Q.2 + m) + 1 by omega, List.drop_succ_cons,
                    ← List.drop_drop]
                  congr 1; omega
              · simp only [hQ, ne_eq, not_false_eq_true, if_true, ite_true] at hdone <;>
                  exact absurd hdone hQ
            · rw [goL_bad2 _ _ _ _ _ _ hsp hcl h34] at hdone; simp at hdone
        · -- state 3 (any other state behaves as 3)
          have e3 : ∀ (cs : List w8) (j : Nat) (stk' : List w8) (eOK' eof' : Bool),
              goL (c :: cs) j stk' st eOK' eof' = if c ≠ 58#8 then (2, j) else goL cs (j + 1) stk' 0 eOK' eof' := by
            intro cs j stk' eOK' eof'
            rw [goL.eq_def]; simp [hsp, hst0, hst1, hst2]
          by_cases h58 : c = 58#8
          · subst h58
            exact step (top :: s) 0 eOK (by simp) (by simp) (by rw [e3]; simp) (by rw [e3]; simp)
          · rw [e3, if_pos h58] at hdone; simp at hdone

/-- **An element at the array's level** (from the whitespace before it; `eOK` the array's flag, true
only right after `[` with the element's first byte known not to be `]`): the element's scan (as
`unmarshalSlice` calls it: an empty stack, `emptyOK` false, `eof`) is Done after `m ≥ 1` bytes,
and the array's run goes on after them, in the state after a value. -/
theorem goL_elem (eof : Bool) (base : List w8) (hb : base ≠ []) :
    ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i0 i : Nat) (eOK : Bool), (eOK = false ∨ ∃ c r, cs = c :: r ∧ spB c = false ∧ c ≠ 93#8) →
    (goL cs i base 0 eOK eof).1 = 0 →
    ∃ m, 1 ≤ m ∧ m ≤ cs.length ∧ goL cs i0 [] 0 false true = (0, i0 + m) ∧
      goL cs i base 0 eOK eof = goL (cs.drop m) (i + m) base 1 false eof := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i0 i eOK hok hdone
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at hdone; simp at hdone
    simp only [List.length_cons] at hn
    by_cases hsp : spB c = true
    · have hf : eOK = false := by
        rcases hok with h | ⟨c', r', he, hs, -⟩
        · exact h
        · cases he; rw [hs] at hsp; exact absurd hsp (by decide)
      subst hf
      rw [goL_space _ _ _ _ _ _ _ hsp] at hdone
      obtain ⟨m, hm1, hm2, h0, h1⟩ := ih r.length (by omega) r rfl (i0 + 1) (i + 1) false
        (Or.inl rfl) hdone
      refine ⟨m + 1, by omega, by simp; omega, ?_, ?_⟩
      · rw [goL_space _ _ _ _ _ _ _ hsp, h0]; congr 1; omega
      · rw [goL_space _ _ _ _ _ _ _ hsp, h1, List.drop_succ_cons]; congr 1; omega
    simp only [Bool.not_eq_true] at hsp
    by_cases ho : c = 91#8 ∨ c = 123#8
    · by_cases hd : maxDepth ≤ base.length
      · rw [goL.eq_def] at hdone
        simp only [hsp, ho, hd, Bool.false_eq_true, if_false, ite_false, if_true, ite_true] at hdone
        simp at hdone
      · have hd1 : base.length < maxDepth := by omega
        have e0 := goL_open i0 [] false true c r ho (by simp)
        have e1 := goL_open i base eOK eof c r ho hd1
        rw [e1] at hdone
        have hdone' : (goL r (i + 1) ([c] ++ base) (if c = 123#8 then 2 else 0) true eof).1 = 0 := hdone
        obtain ⟨m, hm1, hm2, h0, h1⟩ := goL_nest eof base hb r.length r rfl (i0 + 1) (i + 1) [c]
          _ true (by simp) (by intro h; split at h <;> simp_all) hdone'
        refine ⟨m + 1, by omega, by simp; omega, ?_, ?_⟩
        · rw [e0, h0]; congr 1; omega
        · rw [e1, show c :: base = [c] ++ base from rfl, h1, List.drop_succ_cons]; congr 1; omega
    · by_cases h93 : c = 93#8
      · subst h93
        have hf : eOK = false := by
          rcases hok with h | ⟨c', r', he, -, hne⟩
          · exact h
          · cases he; exact absurd rfl hne
        subst hf
        rw [goL_close_bad _ _ _ _ _ (by simp)] at hdone; simp at hdone
      · have hc1 : c ≠ 91#8 := fun h => ho (Or.inl h)
        have hc2 : c ≠ 123#8 := fun h => ho (Or.inr h)
        have e0 := goL_scalar i0 [] false true c r hsp hc1 hc2 h93
        have e1 := goL_scalar i base eOK eof c r hsp hc1 hc2 h93
        have hbe : base.isEmpty = false := by cases base <;> simp_all
        simp only [List.isEmpty_nil, Bool.and_true, hbe, Bool.and_false] at e0 e1
        rw [scalarL_at _ i0] at e0
        rw [scalarL_at _ i] at e1
        rw [e1] at hdone
        by_cases hP : (scalarL (c :: r) 0 false).1 = 0
        · rw [scalarL_eof _ _ hP] at e0
          have hbd := scalarL_bd (c :: r) 0 false
          generalize scalarL (c :: r) 0 false = P at e0 e1 hbd hP hdone
          simp only [hP, ne_eq, not_true, if_false, ite_false, if_true, ite_true, hb] at e0 e1 hdone
          simp only [List.length_cons] at hbd
          have hP1 := hbd.2.2 hP
          rw [show P.2 + i - i - 1 = P.2 - 1 by omega] at e1
          refine ⟨P.2, by omega, by simp; omega, ?_, ?_⟩
          · rw [e0]; congr 1; omega
          · rw [e1, show P.2 = (P.2 - 1) + 1 by omega, List.drop_succ_cons]
            congr 1; omega
        · generalize scalarL (c :: r) 0 false = P at e1 hP hdone
          simp only [hP, ne_eq, not_false_eq_true, if_true, ite_true] at hdone <;>
            exact absurd hdone hP

/-- **After an element** of a top-level array: past its whitespace `w`, the array ends (`]`, Done
after it) or a `,` leads to the next element. -/
theorem goL_after (eof : Bool) : ∀ (cs : List w8) (j : Nat), (goL cs j [91#8] 1 false eof).1 = 0 →
    ∃ c r, cs.drop (cs.takeWhile spB).length = c :: r ∧
      ((c = 93#8 ∧ goL cs j [91#8] 1 false eof = (0, j + (cs.takeWhile spB).length + 1)) ∨
       (c = 44#8 ∧ goL cs j [91#8] 1 false eof =
          goL r (j + (cs.takeWhile spB).length + 1) [91#8] 0 false eof)) := by
  intro cs
  induction cs with
  | nil => intro j h; rw [goL_nil] at h; simp at h
  | cons c r ih =>
    intro j h
    by_cases hsp : spB c = true
    · rw [goL_space _ _ _ _ _ _ _ hsp] at h ⊢
      obtain ⟨c', r', hd, hc⟩ := ih (j + 1) h
      refine ⟨c', r', ?_, ?_⟩
      · simp [List.takeWhile_cons, hsp, hd]
      · simp only [List.takeWhile_cons, hsp, if_true, ite_true, List.length_cons]
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; refine ⟨h1, ?_⟩; rw [h2]; congr 1; omega
        · right; refine ⟨h1, ?_⟩; rw [h2]; congr 2; omega
    · simp only [Bool.not_eq_true] at hsp
      have htw : (c :: r).takeWhile spB = [] := by simp [List.takeWhile_cons, hsp]
      simp only [htw, List.length_nil, List.drop_zero, Nat.add_zero]
      refine ⟨c, r, rfl, ?_⟩
      by_cases h44 : c = 44#8
      · subst h44; right; exact ⟨rfl, by rw [goL_comma]; rfl⟩
      · by_cases hcl : (c = 93#8 ∧ (91#8 : w8) = 91#8) ∨ (c = 125#8 ∧ (91#8 : w8) = 123#8)
        · rcases hcl with ⟨rfl, -⟩ | ⟨-, hbad⟩
          · left; exact ⟨rfl, by rw [goL_close1 _ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩)]; simp⟩
          · exact absurd hbad (by decide)
        · rw [goL_bad1 _ _ _ _ _ _ _ hsp h44 hcl] at h; simp at h

end JsonScan
