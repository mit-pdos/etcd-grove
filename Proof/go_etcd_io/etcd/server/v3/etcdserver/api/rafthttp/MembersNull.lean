/-
**A `null` element of a decoded array is a lexical `null` element** (pure; #85): if the encoding/json
model's slice loop (`encoding.json.arrElems`, `unmarshalSlice`'s cut) splits `bs` into elements one of
which is `null` (`isNullB`), then `bs` is a JSON array with a `null` element in `membersNullElem`'s
lexical sense (`membersNullElem_of_arrElems`): what `membersBodyOk` excludes.

- `jsonLex_goL`: a run of the scanner that is Done leaves `jsonLex`'s state as it found it, but for
  the containers open at its start: a whole valid value is lexer-neutral (`jsonLex_scanL`);
- `jsonLex_arrLoop`: along the slice loop, the lexer is at depth 1 at each element's start, just
  after the top `[` or a `,`, and a `null` element's first value byte starts `null`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Stream
public import Proof.encoding.json.ArrElems

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Perennial
namespace EtcdGrove

open JsonScan

section membersNull

/-! ## The lexer's steps -/

/-- A byte the lexer passes over outside strings (neither `"` nor a bracket or brace). -/
def jsonLexPlain (c : w8) : Bool := !([34#8, 91#8, 93#8, 123#8, 125#8].contains c)

theorem jsonLexStep_plain (d : Nat) (c : w8) (h : jsonLexPlain c = true) :
    jsonLexStep (d, false, false) c = (d, false, false) := by
  simp [jsonLexPlain] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [jsonLexStep, h1, h2, h3, h4, h5]

theorem jsonLexStep_q (d : Nat) : jsonLexStep (d, false, false) 34#8 = (d, true, false) := by
  simp [jsonLexStep]

theorem jsonLexStep_push {x : w8} (D : Nat) (s : List w8) (c : w8) (h : c = 91#8 ∨ c = 123#8) :
    jsonLexStep (D + s.length, false, false) c = (D + (x :: s).length, false, false) := by
  have : jsonLexStep (D + s.length, false, false) c = (D + s.length + 1, false, false) := by
    rcases h with rfl | rfl <;> simp [jsonLexStep]
  rw [this, List.length_cons, Nat.add_assoc]

theorem jsonLexStep_pop {x : w8} (D : Nat) (s : List w8) (c : w8) (h : c = 93#8 ∨ c = 125#8) :
    jsonLexStep (D + (x :: s).length, false, false) c = (D + s.length, false, false) := by
  have : jsonLexStep (D + (x :: s).length, false, false) c =
      (D + (x :: s).length - 1, false, false) := by
    rcases h with rfl | rfl <;> simp [jsonLexStep]
  rw [this, List.length_cons]
  simp

theorem jsonLexStep_str (d : Nat) (c : w8) (h1 : c ≠ 92#8) (h2 : c ≠ 34#8) :
    jsonLexStep (d, true, false) c = (d, true, false) := by
  simp [jsonLexStep, h1, h2]

theorem jsonLexStep_esc (d : Nat) (c : w8) : jsonLexStep (d, true, true) c = (d, true, false) := by
  simp [jsonLexStep]

theorem jsonLexStep_bs (d : Nat) : jsonLexStep (d, true, false) 92#8 = (d, true, true) := by
  simp [jsonLexStep]

theorem jsonLexStep_endq (d : Nat) : jsonLexStep (d, true, false) 34#8 = (d, false, false) := by
  simp [jsonLexStep]

theorem jsonLex_plain_fold : ∀ (l : List w8) (d : Nat), (∀ c ∈ l, jsonLexPlain c = true) →
    l.foldl jsonLexStep (d, false, false) = (d, false, false)
  | [], _, _ => rfl
  | c :: l, d, h => by
    rw [List.foldl_cons, jsonLexStep_plain d c (h c (by simp))]
    exact jsonLex_plain_fold l d (fun x hx => h x (by simp [hx]))

theorem jsonLexPlain_of_spB {c : w8} (h : spB c = true) : jsonLexPlain c = true := by
  simp [spB] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem jsonLex_ws_fold (d : Nat) : ∀ l : List w8,
    (l.take (l.takeWhile spB).length).foldl jsonLexStep (d, false, false) = (d, false, false)
  | [] => rfl
  | c :: l => by
    by_cases h : spB c = true
    · rw [List.takeWhile_cons_of_pos h, List.length_cons, List.take_succ_cons, List.foldl_cons,
        jsonLexStep_plain _ _ (jsonLexPlain_of_spB h)]
      exact jsonLex_ws_fold d l
    · rw [List.takeWhile_cons_of_neg h]
      rfl

/-! ## Strings -/

theorem isHexB_ne {h : w8} (hx : isHexB h = true) : h ≠ 92#8 ∧ h ≠ 34#8 := by
  constructor <;> rintro rfl <;> revert hx <;> decide

/-- A string's bytes after its opening `"`, up to its end as `strL` finds it, take the lexer from
inside a string back out. -/
theorem jsonLex_strL : ∀ (L : Nat) (cs : List w8), cs.length ≤ L → ∀ (j n d : Nat),
    strL cs j = (0, n) →
    (cs.take (n - j)).foldl jsonLexStep (d, true, false) = (d, false, false) := by
  intro L
  induction L with
  | zero =>
    intro cs hL j n d h
    rw [List.eq_nil_of_length_eq_zero (by omega : cs.length = 0)] at h
    simp [strL] at h
  | succ L ih =>
    intro cs hL j n d h
    rcases cs with _ | ⟨c, r⟩
    · simp [strL] at h
    simp only [List.length_cons] at hL
    have hb := (strL_bd (c :: r) j).2.2
    rw [h] at hb
    have hn := hb rfl
    simp only at hn
    rw [show n - j = (n - j - 1) + 1 by omega, List.take_succ_cons, List.foldl_cons]
    unfold strL at h
    by_cases hq : c = 34#8
    · rw [if_pos hq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      subst hq
      rw [jsonLexStep_endq, show j + 1 - j - 1 = 0 by omega, List.take_zero, List.foldl_nil]
    rw [if_neg hq] at h
    by_cases hlt : c < 32#8
    · rw [if_pos hlt] at h; simp at h
    rw [if_neg hlt] at h
    by_cases h92 : c = 92#8
    · rw [if_pos h92] at h
      subst h92
      rw [jsonLexStep_bs]
      rcases r with _ | ⟨e, cs'⟩
      · simp at h
      simp only at h
      by_cases hu : e = 117#8
      · rw [if_pos hu] at h
        subst hu
        rcases cs' with _ | ⟨h1, r1⟩
        · simp at h
        simp only at h
        by_cases x1 : isHexB h1 = true
        case neg => simp [x1] at h
        simp only [x1, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r1 with _ | ⟨h2, r2⟩
        · simp at h
        simp only at h
        by_cases x2 : isHexB h2 = true
        case neg => simp [x2] at h
        simp only [x2, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r2 with _ | ⟨h3, r3⟩
        · simp at h
        simp only at h
        by_cases x3 : isHexB h3 = true
        case neg => simp [x3] at h
        simp only [x3, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r3 with _ | ⟨h4, r4⟩
        · simp at h
        simp only at h
        by_cases x4 : isHexB h4 = true
        case neg => simp [x4] at h
        simp only [x4, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        have hb' := (strL_bd r4 (j + 6)).2.2
        rw [h] at hb'
        have hn' := hb' rfl
        simp only at hn'
        rw [show n - j - 1 = (n - (j + 6)) + 5 by omega]
        simp only [List.take_succ_cons, List.foldl_cons]
        rw [jsonLexStep_esc, jsonLexStep_str _ _ (isHexB_ne x1).1 (isHexB_ne x1).2,
          jsonLexStep_str _ _ (isHexB_ne x2).1 (isHexB_ne x2).2,
          jsonLexStep_str _ _ (isHexB_ne x3).1 (isHexB_ne x3).2,
          jsonLexStep_str _ _ (isHexB_ne x4).1 (isHexB_ne x4).2]
        exact ih r4 (by simp at hL; omega) (j + 6) n d h
      · rw [if_neg hu] at h
        by_cases hesc : escB e = true
        · rw [if_pos hesc] at h
          have hb' := (strL_bd cs' (j + 2)).2.2
          rw [h] at hb'
          have hn' := hb' rfl
          simp only at hn'
          rw [show n - j - 1 = (n - (j + 2)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
            jsonLexStep_esc]
          exact ih cs' (by simp at hL; omega) (j + 2) n d h
        · rw [if_neg hesc] at h; simp at h
    · rw [if_neg h92] at h
      rw [jsonLexStep_str _ _ h92 hq, show n - j - 1 = n - (j + 1) by omega]
      exact ih r (by omega) (j + 1) n d h

/-! ## Numbers and literals -/

/-- A byte a number can hold (digits, `-`, `+`, `.`, `e`, `E`). -/
def jsonNumB (c : w8) : Bool := isDig c || [45#8, 43#8, 46#8, 101#8, 69#8].contains c

theorem jsonLexPlain_of_numB {c : w8} (h : jsonNumB c = true) : jsonLexPlain c = true := by
  simp only [jsonNumB, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [isDig, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have n : ∀ x : w8, ¬ (48#8 ≤ x ∧ x ≤ 57#8) → c ≠ x := by
      rintro x hx rfl; exact hx ⟨h1, h2⟩
    simp [jsonLexPlain, n 34#8 (by decide), n 91#8 (by decide), n 93#8 (by decide),
      n 123#8 (by decide), n 125#8 (by decide)]
  · simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The length of the number bytes `l` starts with. -/
def jsonNumLen (l : List w8) : Nat := (l.takeWhile jsonNumB).length

@[simp] theorem jsonNumLen_nil : jsonNumLen [] = 0 := rfl

theorem jsonNumLen_cons {c : w8} (l : List w8) (h : jsonNumB c = true) :
    jsonNumLen (c :: l) = jsonNumLen l + 1 := by
  simp [jsonNumLen, List.takeWhile_cons, h]

theorem jsonNumB_of_isDig {c : w8} (h : isDig c = true) : jsonNumB c = true := by
  simp [jsonNumB, h]

theorem jsonNum_take : ∀ (l : List w8) (k : Nat), k ≤ jsonNumLen l →
    ∀ c ∈ l.take k, jsonNumB c = true
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | c :: l, k + 1, h => by
    by_cases hc : jsonNumB c = true
    · rw [jsonNumLen_cons l hc] at h
      intro x hx
      rw [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc
      · exact jsonNum_take l k (by omega) x hx
    · simp [jsonNumLen, List.takeWhile_cons, hc] at h

theorem digitsL_numLen : ∀ (cs : List w8) (j : Nat),
    (digitsL cs j).1 + jsonNumLen (digitsL cs j).2 = j + jsonNumLen cs
  | [], j => by simp [digitsL]
  | c :: r, j => by
    by_cases h : isDig c = true
    · simp only [digitsL, h, ↓reduceIte]
      rw [digitsL_numLen r (j + 1), jsonNumLen_cons r (jsonNumB_of_isDig h)]
      omega
    · simp only [digitsL, h, Bool.false_eq_true, ↓reduceIte]

theorem expL_numLen (cs : List w8) (j : Nat) (eof : Bool) :
    (expL cs j eof).2 ≤ j + jsonNumLen cs := by
  unfold expL
  rcases cs with _ | ⟨c, r⟩
  · simp [endS_bd]
  simp only
  by_cases he : c = 101#8 ∨ c = 69#8
  · have hc : jsonNumB c = true := by rcases he with rfl | rfl <;> decide
    rw [jsonNumLen_cons r hc]
    simp only [he, if_true, ite_true]
    rcases r with _ | ⟨s, r'⟩
    · simp
    by_cases hs : s = 43#8 ∨ s = 45#8
    · have hsn : jsonNumB s = true := by rcases hs with rfl | rfl <;> decide
      rw [jsonNumLen_cons r' hsn]
      simp only [hs, if_true, ite_true]
      rcases r' with _ | ⟨d, r3⟩
      · simp
      simp only
      by_cases hd : isDig d = true
      · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
        have h1 := digitsL_numLen (d :: r3) (j + 2)
        generalize digitsL (d :: r3) (j + 2) = q at *
        rcases q with ⟨a, _ | ⟨x, t⟩⟩ <;> simp [endS_bd] at * <;> omega
      · simp [hd]
    · simp only [hs, if_false, ite_false]
      by_cases hd : isDig s = true
      · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
        have h1 := digitsL_numLen (s :: r') (j + 1)
        generalize digitsL (s :: r') (j + 1) = q at *
        rcases q with ⟨a, _ | ⟨x, t⟩⟩ <;> simp [endS_bd] at * <;> omega
      · simp [hd]
  · simp [he]

theorem fracL_numLen (cs : List w8) (j : Nat) (eof : Bool) :
    (fracL cs j eof).2 ≤ j + jsonNumLen cs := by
  unfold fracL
  rcases cs with _ | ⟨c, r⟩
  · simp [endS_bd]
  simp only
  by_cases he : c = 46#8
  · have hc : jsonNumB c = true := by subst he; decide
    rw [jsonNumLen_cons r hc]
    simp only [he, if_true, ite_true]
    rcases r with _ | ⟨d, r'⟩
    · simp
    simp only
    by_cases hd : isDig d = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
      have h1 := digitsL_numLen (d :: r') (j + 1)
      generalize digitsL (d :: r') (j + 1) = q at *
      rcases q with ⟨a, _ | ⟨x, t⟩⟩
      · simp [endS_bd] at *; omega
      · have h2 := expL_numLen (x :: t) a eof
        simp at *; omega
    · simp [hd]
  · simp only [he, if_false, ite_false]
    exact expL_numLen (c :: r) j eof

theorem intL_numLen (cs : List w8) (j : Nat) (eof : Bool) :
    (intL cs j eof).2 ≤ j + jsonNumLen cs := by
  rw [intL_eq]
  rcases cs with _ | ⟨c, r⟩
  · simp [fracL, endS_bd]
  · simp only
    by_cases h0 : c = 48#8
    · simp only [h0, if_true, ite_true]
      have := fracL_numLen r (j + 1) eof
      rw [jsonNumLen_cons r (by decide)]
      omega
    · simp only [h0, if_false, ite_false]
      have h1 := digitsL_numLen (c :: r) j
      have h2 := fracL_numLen (digitsL (c :: r) j).2 (digitsL (c :: r) j).1 eof
      omega

theorem numL_numLen (cs : List w8) (i : Nat) (eof : Bool) :
    (numL cs i eof).2 ≤ i + jsonNumLen cs := by
  unfold numL
  rcases cs with _ | ⟨c, r⟩
  · simp
  simp only
  by_cases hm : c = 45#8
  · rw [if_pos hm]
    subst hm
    rw [jsonNumLen_cons r (by decide)]
    rcases r with _ | ⟨d, r'⟩
    · simp
    simp only
    by_cases hd : isDig d = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, ite_false]
      have := intL_numLen (d :: r') (i + 1) eof
      omega
    · simp [hd]
  · rw [if_neg hm]
    exact intL_numLen _ _ _

theorem litL_prefix : ∀ (lit cs : List w8) (j n : Nat), litL cs j lit = (0, n) →
    n = j + lit.length ∧ cs.take lit.length = lit
  | [], cs, j, n, h => by
    have : j = n := by
      rcases cs with _ | ⟨c, r⟩ <;> simp only [litL, Prod.mk.injEq] at h <;> exact h.2
    subst this
    simp
  | _ :: _, [], j, n, h => by simp [litL] at h
  | l :: ls, c :: r, j, n, h => by
    simp only [litL] at h
    by_cases hcl : c = l
    · rw [if_pos hcl] at h
      obtain ⟨h1, h2⟩ := litL_prefix ls r (j + 1) n h
      subst hcl
      refine ⟨by simp; omega, by simp [h2]⟩
    · rw [if_neg hcl] at h; simp at h

theorem jsonLex_litL (lit cs : List w8) (j n d : Nat) (hl : ∀ x ∈ lit, jsonLexPlain x = true)
    (h : litL cs j lit = (0, n)) :
    (cs.take (n - j)).foldl jsonLexStep (d, false, false) = (d, false, false) := by
  obtain ⟨h1, h2⟩ := litL_prefix lit cs j n h
  rw [show n - j = lit.length by omega, h2]
  exact jsonLex_plain_fold lit d hl

/-- A scalar's bytes, up to its end as `scalarL` finds it, leave the lexer outside strings as they
found it. -/
theorem jsonLex_scalarL (cs : List w8) (i : Nat) (eof : Bool) (n d : Nat)
    (h : scalarL cs i eof = (0, n)) :
    (cs.take (n - i)).foldl jsonLexStep (d, false, false) = (d, false, false) := by
  rcases cs with _ | ⟨c, r⟩
  · simp [scalarL] at h
  unfold scalarL at h
  simp only at h
  by_cases hq : c = 34#8
  · rw [if_pos hq] at h
    subst hq
    have hb := (strL_bd r (i + 1)).2.2
    rw [h] at hb
    have hn := hb rfl
    simp only at hn
    rw [show n - i = (n - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
      jsonLexStep_q]
    exact jsonLex_strL r.length r (Nat.le_refl _) (i + 1) n d h
  rw [if_neg hq] at h
  by_cases hnum : c = 45#8 ∨ isDig c = true
  · rw [if_pos hnum] at h
    have hb := numL_numLen (c :: r) i eof
    rw [h] at hb
    simp only at hb
    apply jsonLex_plain_fold
    intro x hx
    exact jsonLexPlain_of_numB (jsonNum_take (c :: r) (n - i) (by omega) x hx)
  rw [if_neg hnum] at h
  by_cases h116 : c = 116#8
  · rw [if_pos h116] at h
    exact jsonLex_litL _ _ i n d (by decide) h
  rw [if_neg h116] at h
  by_cases h102 : c = 102#8
  · rw [if_pos h102] at h
    exact jsonLex_litL _ _ i n d (by decide) h
  rw [if_neg h102] at h
  by_cases h110 : c = 110#8
  · rw [if_pos h110] at h
    exact jsonLex_litL _ _ i n d (by decide) h
  rw [if_neg h110] at h
  simp at h

/-! ## The scanner's loop -/

/-- **A Done run of the scanner is lexer-neutral but for its open containers**: from the lexer
outside strings at depth `D` plus the containers open at the start (`stk`), the bytes the run reads
take it to depth `D`. (In state 2, a key's place, a container is open.) -/
theorem jsonLex_goL (eof : Bool) : ∀ (L : Nat) (cs : List w8), cs.length ≤ L →
    ∀ (i : Nat) (stk : List w8) (st : Nat) (eOK : Bool) (n D : Nat), (st = 2 → stk ≠ []) →
    goL cs i stk st eOK eof = (0, n) →
    (cs.take (n - i)).foldl jsonLexStep (D + stk.length, false, false) = (D, false, false) := by
  intro L
  induction L with
  | zero =>
    intro cs hL i stk st eOK n D _ h
    rw [List.eq_nil_of_length_eq_zero (by omega : cs.length = 0), goL_nil] at h
    simp at h
  | succ L ih =>
    intro cs hL i stk st eOK n D hinv h
    rcases cs with _ | ⟨c, r⟩
    · rw [goL_nil] at h; simp at h
    simp only [List.length_cons] at hL
    have step : ∀ (stk' : List w8) (st' : Nat) (eOK' : Bool), (st' = 2 → stk' ≠ []) →
        goL (c :: r) i stk st eOK eof = goL r (i + 1) stk' st' eOK' eof →
        jsonLexStep (D + stk.length, false, false) c = (D + stk'.length, false, false) →
        ((c :: r).take (n - i)).foldl jsonLexStep (D + stk.length, false, false) =
          (D, false, false) := by
      intro stk' st' eOK' hinv' e hs
      rw [e] at h
      have hlo := goL_lo eof _ r rfl (i + 1) stk' st' eOK' (by rw [h])
      rw [h] at hlo
      simp only at hlo
      rw [show n - i = (n - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons, hs]
      exact ih r (by omega) (i + 1) stk' st' eOK' n D hinv' h
    have fin : goL (c :: r) i stk st eOK eof = (0, i + 1) →
        jsonLexStep (D + stk.length, false, false) c = (D + ([] : List w8).length, false, false) →
        ((c :: r).take (n - i)).foldl jsonLexStep (D + stk.length, false, false) =
          (D, false, false) := by
      intro e hs
      rw [e] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rw [show i + 1 - i = 0 + 1 by omega, List.take_succ_cons, List.take_zero, List.foldl_cons,
        List.foldl_nil, hs, List.length_nil, Nat.add_zero]
    have bad : ∀ k : Nat, goL (c :: r) i stk st eOK eof = (2, k) → False := by
      intro k e; rw [e] at h; simp at h
    have n2 : ∀ (s : List w8) (t : Nat), t ≠ 2 → (t = 2 → s ≠ []) := fun _ _ ht h => absurd h ht
    by_cases hsp : spB c = true
    · exact step stk st eOK hinv (goL_space i stk st eOK eof c r hsp)
        (jsonLexStep_plain _ c (jsonLexPlain_of_spB hsp))
    simp only [Bool.not_eq_true] at hsp
    by_cases hst0 : st = 0
    · subst hst0
      by_cases ho : c = 91#8 ∨ c = 123#8
      · by_cases hd : maxDepth ≤ stk.length
        · exact (bad i (by rw [goL.eq_def]; simp [hsp, ho, hd])).elim
        · exact step _ _ true (fun _ => List.cons_ne_nil _ _)
            (goL_open i stk eOK eof c r ho (by omega)) (jsonLexStep_push D stk c ho)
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
          have hl := jsonLexStep_pop (x := 91#8) D s 93#8 (Or.inl rfl)
          by_cases hs : s = []
          · subst hs
            exact fin (by rw [goL_close0]; simp) hl
          · exact step s 1 false (n2 _ _ (by decide)) (by rw [goL_close0, if_neg hs]) hl
        · exact (bad i (goL_close_bad r stk i eOK eof h93)).elim
      -- a scalar
      rw [goL_scalar i stk eOK eof c r hsp hc1 hc2 hc3] at h
      simp only at h
      have hbd := scalarL_bd (c :: r) i (eof && stk.isEmpty)
      generalize hP : scalarL (c :: r) i (eof && stk.isEmpty) = P at h hbd
      by_cases hP1 : P.1 = 0
      · rw [if_neg (fun h' => h' hP1)] at h
        have hp2 := hbd.2.2 hP1
        have hsc : scalarL (c :: r) i (eof && stk.isEmpty) = (0, P.2) := by
          rw [hP]; exact Prod.ext hP1 rfl
        by_cases hstk : stk = []
        · subst hstk
          rw [if_pos rfl] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [List.length_nil, Nat.add_zero]
          exact jsonLex_scalarL (c :: r) i _ P.2 D hsc
        · rw [if_neg hstk, Nat.sub_sub] at h
          have hlo := goL_lo eof _ _ rfl _ stk 1 false (by rw [h])
          rw [h] at hlo
          simp only at hlo
          have h1 := jsonLex_scalarL (c :: r) i _ P.2 (D + stk.length) hsc
          have h2 := ih (r.drop (P.2 - (i + 1))) (by simp; omega) P.2 stk 1 false n D
            (n2 _ _ (by decide)) h
          rw [show n - i = (P.2 - i) + (n - P.2) by omega, List.take_add, List.foldl_append, h1,
            show P.2 - i = (P.2 - (i + 1)) + 1 by omega, List.drop_succ_cons]
          exact h2
      · rw [if_pos hP1] at h
        exact absurd (congrArg Prod.fst h) hP1
    by_cases hst1 : st = 1
    · subst hst1
      rcases stk with _ | ⟨top, s⟩
      · exact (bad i (by rw [goL.eq_def]; simp [hsp])).elim
      by_cases h44 : c = 44#8
      · subst h44
        exact step (top :: s) _ eOK (fun _ => List.cons_ne_nil _ _)
          (goL_comma i eOK eof r top s) (jsonLexStep_plain _ _ (by decide))
      by_cases hcl : (c = 93#8 ∧ top = 91#8) ∨ (c = 125#8 ∧ top = 123#8)
      · have hc : c = 93#8 ∨ c = 125#8 := hcl.imp (·.1) (·.1)
        have hl := jsonLexStep_pop (x := top) D s c hc
        by_cases hs : s = []
        · subst hs
          exact fin (by rw [goL_close1 i eOK eof c r top [] hcl]; simp) hl
        · exact step s 1 eOK (n2 _ _ (by decide))
            (by rw [goL_close1 i eOK eof c r top s hcl, if_neg hs]) hl
      · exact (bad i (goL_bad1 c top r s i eOK eof hsp h44 hcl)).elim
    by_cases hst2 : st = 2
    · subst hst2
      by_cases hcl : c = 125#8 ∧ eOK = true
      · obtain ⟨rfl, rfl⟩ := hcl
        rcases stk with _ | ⟨top, s⟩
        · exact absurd rfl (hinv rfl)
        have hl := jsonLexStep_pop (x := top) D s 125#8 (Or.inr rfl)
        by_cases hs : s = []
        · subst hs
          exact fin (by rw [goL_close2]; simp) hl
        · exact step s 1 false (n2 _ _ (by decide)) (by rw [goL_close2, if_neg hs]) hl
      by_cases h34 : c = 34#8
      · subst h34
        rw [goL_key] at h
        simp only at h
        have hbd := strL_bd r (i + 1)
        generalize hQ : strL r (i + 1) = Q at h hbd
        by_cases hQ1 : Q.1 = 0
        · rw [if_neg (fun h' => h' hQ1), Nat.sub_sub] at h
          have hq3 := hbd.2.2 hQ1
          have hlo := goL_lo eof _ _ rfl _ stk 3 false (by rw [h])
          rw [h] at hlo
          simp only at hlo
          have hstr : strL r (i + 1) = (0, Q.2) := by rw [hQ]; exact Prod.ext hQ1 rfl
          have h1 := jsonLex_strL r.length r (Nat.le_refl _) (i + 1) Q.2 (D + stk.length) hstr
          have h2 := ih (r.drop (Q.2 - (i + 1))) (by simp; omega) Q.2 stk 3 false n D
            (n2 _ _ (by decide)) h
          rw [show n - i = (Q.2 - i) + (n - Q.2) by omega, List.take_add, List.foldl_append,
            show Q.2 - i = (Q.2 - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
            jsonLexStep_q, h1, List.drop_succ_cons]
          exact h2
        · rw [if_pos hQ1] at h
          exact absurd (congrArg Prod.fst h) hQ1
      · exact (bad i (goL_bad2 c r stk i eOK eof hsp hcl h34)).elim
    have e3 : goL (c :: r) i stk st eOK eof =
        if c ≠ 58#8 then (2, i) else goL r (i + 1) stk 0 eOK eof := by
      rw [goL.eq_def]; simp [hsp, hst0, hst1, hst2]
    by_cases h58 : c = 58#8
    · subst h58
      exact step stk 0 eOK (n2 _ _ (by decide)) (by rw [e3]; simp)
        (jsonLexStep_plain _ _ (by decide))
    · exact (bad i (by rw [e3, if_pos h58])).elim

/-- **A whole valid value is lexer-neutral.** -/
theorem jsonLex_scanL (e : List w8) (m d : Nat) (h : scanL e true = (0, m)) :
    (e.take m).foldl jsonLexStep (d, false, false) = (d, false, false) := by
  have := jsonLex_goL true _ e (Nat.le_refl _) 0 [] 0 false m d (fun h => absurd h (by decide)) h
  rw [List.length_nil, Nat.add_zero, Nat.sub_zero] at this
  exact this

/-! ## `null` -/

theorem jsonLex_take_add (bs : List w8) (a b : Nat) :
    jsonLex (bs.take (a + b)) = ((bs.drop a).take b).foldl jsonLexStep (jsonLex (bs.take a)) := by
  unfold jsonLex
  rw [List.take_add, List.foldl_append]

theorem jsonDropWhile_idem (l : List w8) : (l.dropWhile spB).dropWhile spB = l.dropWhile spB := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : spB c = true
    · rw [List.dropWhile_cons_of_pos h]; exact ih
    · rw [List.dropWhile_cons_of_neg h, List.dropWhile_cons_of_neg h]

theorem jsonDrop_skipFrom (bs : List w8) (k : Nat) :
    bs.drop (encoding.json.skipFrom bs k) = (bs.drop k).dropWhile spB := by
  unfold encoding.json.skipFrom
  rw [encoding.json.leadSpace_takeWhile, ← JsonScan.drop_drop', JsonScan.dropWhile_eq_drop]

theorem jsonHead_dropWhile_of_prefix {c : w8} : ∀ (e l : List w8), e <+: l →
    e[(e.takeWhile spB).length]? = some c → (l.dropWhile spB).head? = some c
  | [], _, _, h => by simp at h
  | x :: e, _, ⟨t, rfl⟩, h => by
    by_cases hx : spB x = true
    · rw [List.takeWhile_cons_of_pos hx, List.length_cons] at h
      simp only [List.getElem?_cons_succ] at h
      rw [List.cons_append, List.dropWhile_cons_of_pos hx]
      exact jsonHead_dropWhile_of_prefix e (e ++ t) ⟨t, rfl⟩ h
    · rw [List.takeWhile_cons_of_neg hx] at h
      rw [List.cons_append, List.dropWhile_cons_of_neg hx]
      simpa using h

/-- A Done scan whose first value byte is `n` reads `null` there. -/
theorem jsonNull_of_goL (eof : Bool) : ∀ (l : List w8) (i : Nat) (eOK : Bool),
    (goL l i [] 0 eOK eof).1 = 0 → (l.dropWhile spB).head? = some 110#8 →
    go!"null" <+: l.dropWhile spB
  | [], _, _, _, h => by simp at h
  | c :: r, i, eOK, hd, h => by
    by_cases hs : spB c = true
    · rw [goL_space i [] 0 eOK eof c r hs] at hd
      rw [List.dropWhile_cons_of_pos hs] at h ⊢
      exact jsonNull_of_goL eof r (i + 1) eOK hd h
    · rw [List.dropWhile_cons_of_neg hs] at h ⊢
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      rw [goL_scalar i [] eOK eof 110#8 r (by decide) (by decide) (by decide) (by decide)] at hd
      have hsc : scalarL (110#8 :: r) i (eof && ([] : List w8).isEmpty) =
          litL (110#8 :: r) i go!"null" := by
        unfold scalarL
        simp only
        simp [isDig]
      simp only at hd
      rw [hsc] at hd
      by_cases hp : (litL (110#8 :: r) i go!"null").1 = 0
      · have e : litL (110#8 :: r) i go!"null" = (0, (litL (110#8 :: r) i go!"null").2) :=
          Prod.ext hp rfl
        obtain ⟨-, hpre⟩ := litL_prefix _ _ i _ e
        exact List.prefix_iff_eq_take.mpr hpre.symm
      · rw [if_pos hp] at hd
        exact absurd hd hp

/-- **`membersNullElem`'s witness**: a `[` or `,` at depth 1 followed, after whitespace, by `null`. -/
def jsonNullAt (bs : List w8) : Prop :=
  ∃ i : Nat, (bs[i]? = some 91#8 ∨ bs[i]? = some 44#8) ∧ jsonLex (bs.take (i + 1)) = (1, false, false) ∧
    go!"null" <+: (bs.drop (i + 1)).dropWhile JsonScan.spB

/-- **The slice loop's elements start at depth 1**: from an element's start `k` at which the lexer is
at depth 1 and which follows (after whitespace) a `[` or `,` that leaves it at depth 1, a `null`
element the loop cuts out is such a `[` or `,` followed by `null`. -/
theorem jsonLex_arrLoop (bs : List w8) : ∀ (f k : Nat) (es : List (List w8)),
    encoding.json.arrLoop bs f k = some es →
    jsonLex (bs.take k) = (1, false, false) →
    (∃ i, (bs[i]? = some 91#8 ∨ bs[i]? = some 44#8) ∧ jsonLex (bs.take (i + 1)) = (1, false, false) ∧
      (bs.drop (i + 1)).dropWhile spB = (bs.drop k).dropWhile spB) →
    ∀ e ∈ es, encoding.json.isNullB e = true → jsonNullAt bs := by
  intro f
  induction f with
  | zero => intro k es h; simp [encoding.json.arrLoop] at h
  | succ f ih =>
    intro k es h hlex ⟨i, hi, hli, hdw⟩ e he hn
    unfold encoding.json.arrLoop at h
    generalize hS : JsonScan.scanL (bs.drop k) true = S at h
    by_cases hS1 : S.1 = 0
    case neg => rw [if_neg hS1] at h; simp at h
    rw [if_pos hS1] at h
    have hS' : scanL (bs.drop k) true = (0, S.2) := by rw [hS]; exact Prod.ext hS1 rfl
    have hhead : ∀ e, e = (bs.drop k).take S.2 → encoding.json.isNullB e = true → jsonNullAt bs := by
      rintro e rfl hn
      refine ⟨i, hi, hli, ?_⟩
      rw [hdw]
      apply jsonNull_of_goL true _ 0 false (by have := hS'; unfold scanL at this; rw [this])
      apply jsonHead_dropWhile_of_prefix ((bs.drop k).take S.2) _ (List.take_prefix _ _)
      unfold encoding.json.isNullB at hn
      rw [encoding.json.leadSpace_takeWhile] at hn
      have hw : (W8 110 : w8) = 110#8 := by decide
      rw [← hw]
      exact of_decide_eq_true hn
    generalize hK : encoding.json.skipFrom bs (k + S.2) = K at h
    by_cases h93 : bs[K]? = some 93#8
    · rw [if_pos h93] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at he
      exact hhead e he hn
    rw [if_neg h93] at h
    by_cases h44 : bs[K]? = some 44#8
    case neg => rw [if_neg h44] at h; simp at h
    rw [if_pos h44] at h
    cases hrec : encoding.json.arrLoop bs f (K + 1) with
    | none => rw [hrec] at h; simp at h
    | some es' =>
      rw [hrec] at h
      simp at h
      subst h
      rcases List.mem_cons.mp he with he | he
      · exact hhead e he hn
      have l1 : jsonLex (bs.take (k + S.2)) = (1, false, false) := by
        rw [jsonLex_take_add, hlex]
        exact jsonLex_scanL _ S.2 1 hS'
      have l2 : jsonLex (bs.take K) = (1, false, false) := by
        rw [← hK]
        unfold encoding.json.skipFrom
        rw [jsonLex_take_add, l1, encoding.json.leadSpace_takeWhile]
        exact jsonLex_ws_fold 1 _
      have hlexK : jsonLex (bs.take (K + 1)) = (1, false, false) := by
        rw [jsonLex_take_add, l2, JsonScan.drop_cons_of bs K 44#8 h44, List.take_succ_cons,
          List.take_zero, List.foldl_cons, List.foldl_nil]
        exact jsonLexStep_plain 1 _ (by decide)
      exact ih (K + 1) es' hrec hlexK ⟨K, Or.inr h44, hlexK, rfl⟩ e he hn

set_option linter.unusedVariables false in
/-- **A `null` element of an array the encoding/json model decodes is a lexical `null` element**
(L1): if the slice loop (`arrElems`, `unmarshalSlice`'s cut) splits `bs` into elements one of which
is `null` (`isNullB`), then `membersNullElem bs`. (`hv`, that the scan of `bs` is Done, is not
needed: the loop scans each element itself.) -/
theorem membersNullElem_of_arrElems (bs : List w8) (hv : (JsonScan.scanL bs true).1 = 0)
    {es : List (List w8)} (h : encoding.json.arrElems bs = some es) {e : List w8} (he : e ∈ es)
    (hn : encoding.json.isNullB e = true) : membersNullElem bs := by
  unfold encoding.json.arrElems at h
  by_cases h91 : bs[encoding.json.leadSpace bs]? = some 91#8
  case neg => rw [if_neg h91] at h; simp at h
  rw [if_pos h91] at h
  by_cases h93 : bs[encoding.json.skipFrom bs (encoding.json.leadSpace bs + 1)]? = some 93#8
  · rw [if_pos h93] at h
    simp only [Option.some.injEq] at h
    subst h
    simp at he
  rw [if_neg h93] at h
  have hlex0 : jsonLex (bs.take (encoding.json.leadSpace bs + 1)) = (1, false, false) := by
    have hws : jsonLex (bs.take (encoding.json.leadSpace bs)) = (0, false, false) := by
      unfold jsonLex
      rw [encoding.json.leadSpace_takeWhile]
      exact jsonLex_ws_fold 0 bs
    rw [jsonLex_take_add, hws, JsonScan.drop_cons_of bs _ 91#8 h91, List.take_succ_cons,
      List.take_zero, List.foldl_cons, List.foldl_nil]
    simp [jsonLexStep]
  have hlexK : jsonLex (bs.take (encoding.json.skipFrom bs (encoding.json.leadSpace bs + 1))) =
      (1, false, false) := by
    unfold encoding.json.skipFrom
    rw [jsonLex_take_add, hlex0, encoding.json.leadSpace_takeWhile]
    exact jsonLex_ws_fold 1 _
  refine ⟨?_, ?_⟩
  · rw [encoding.json.leadSpace_takeWhile] at h91
    exact jsonHead_dropWhile_of_prefix bs bs (List.prefix_refl _) h91
  · exact jsonLex_arrLoop bs bs.length _ es h hlexK
      ⟨encoding.json.leadSpace bs, Or.inl h91, hlex0, by rw [jsonDrop_skipFrom, jsonDropWhile_idem]⟩
      e he hn

end membersNull

end EtcdGrove
end Perennial
