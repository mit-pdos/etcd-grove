/-
**The walk of a generated struct decoder over a valid JSON object** (#85 hashkv2, 2026-12-04): on
bytes the scanner accepts (`scanL bs true` Done), every helper call of a jsongen struct decoder's
walk (`At`, `Empty`, then per member `Member`, `At` and `ValueEnd` of the value, `Next`) is `some`
in its pure form (`DecPure.lean`: `dAt`, `dEmpty`, `dMem`, `dEnd`, `dNext`), and each step moves
strictly forward. The walk's positions are described by the scanner's run on the top-level object
(`objKeyOk`, `objValOk`, `objAfterOk`: state 2, 0, 1, stack `[{]`, Done from there); `top_at`,
`top_obj`, `obj_key`, `obj_val` and `obj_next` go from one to the next. `obj_key` takes the
agreement of the decoder's string end with the scanner's (`unqEnd_strL`) as a hypothesis. Also
`goL_idx_shift` (the scanner's indices are offsets from its start). Pure. Lean-first.
-/
module

public import Proof.encoding.json.ScanSplit
public import Net.Proof.models_lab.jsoncodec.DecPure

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Perennial
namespace models_lab.jsoncodec

open JsonScan

/-! ## Scanner facts -/

/-- The scanner's loop: its indices are offsets from its start. -/
theorem goL_idx_shift (eof : Bool) : ∀ (n : Nat) (cs : List w8), cs.length = n →
    ∀ (i d : Nat) (stk : List w8) (st : Nat) (eOK : Bool),
    goL cs (i + d) stk st eOK eof =
      ((goL cs i stk st eOK eof).1, (goL cs i stk st eOK eof).2 + d) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cs hn i d stk st eOK
    rcases cs with _ | ⟨c, r⟩
    · simp [goL_nil]
    simp only [List.length_cons] at hn
    have IH : ∀ (cs' : List w8), cs'.length < n → ∀ i' stk' st' eOK',
        goL cs' (i' + d) stk' st' eOK' eof =
          ((goL cs' i' stk' st' eOK' eof).1, (goL cs' i' stk' st' eOK' eof).2 + d) :=
      fun cs' h i' stk' st' eOK' => ih cs'.length h cs' rfl i' d stk' st' eOK'
    rw [goL.eq_def (c :: r) (i + d), goL.eq_def (c :: r) i]
    dsimp only
    rw [show i + d + 1 = (i + 1) + d by omega, scalarL_shift (c :: r) i d, strL_shift d r (i + 1)]
    dsimp only
    have hs := scalarL_bd (c :: r) i (eof && stk.isEmpty)
    have hq := strL_bd r (i + 1)
    generalize scalarL (c :: r) i (eof && stk.isEmpty) = P at *
    generalize strL r (i + 1) = Q at *
    simp only [List.length_cons] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    obtain ⟨hq1, hq2, hq3⟩ := hq
    repeat' split
    all_goals first
      | rfl
      | (exfalso; contradiction)
      | exact IH r (by omega) _ _ _ _
      | (rw [show P.2 + d - (i + d) - 1 = P.2 - i - 1 by omega]
         exact IH _ (by simp; omega) _ _ _ _)
      | (rw [show Q.2 + d - (i + d) - 1 = Q.2 - i - 1 by omega]
         exact IH _ (by simp; omega) _ _ _ _)

/-- A run from `0` and the same run from `s`. -/
theorem goL_idx_at (cs : List w8) (s : Nat) (stk : List w8) (st : Nat) (eOK eof : Bool) :
    goL cs s stk st eOK eof =
      ((goL cs 0 stk st eOK eof).1, (goL cs 0 stk st eOK eof).2 + s) := by
  simpa using goL_idx_shift eof cs.length cs rfl 0 s stk st eOK

/-- A Done run stops on a byte after the whitespace at its start. -/
theorem goL_at_ns {bs : List w8} {k : Nat} {stk : List w8} {st : Nat} {eOK eof : Bool}
    (h : (goL (bs.drop k) k stk st eOK eof).1 = 0) :
    ∃ c, bs[skipEnd bs k]? = some c ∧ spB c = false ∧
      goL (bs.drop k) k stk st eOK eof =
        goL (c :: bs.drop (skipEnd bs k + 1)) (skipEnd bs k) stk st eOK eof := by
  rw [goL_skip] at h ⊢
  cases hc : bs[skipEnd bs k]? with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hc), goL_nil] at h
    simp at h
  | some c => exact ⟨c, rfl, skipEnd_ns bs k c hc, by rw [drop_cons_of bs _ c hc]⟩

theorem skipEnd_ge (bs : List w8) (k : Nat) : k ≤ skipEnd bs k := by
  unfold skipEnd; omega

theorem lt_of_getElem? {bs : List w8} {j : Nat} {c : w8} (h : bs[j]? = some c) : j < bs.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem dAt_of {bs : List w8} {k : Nat} {c : w8} (hk : k ≤ bs.length)
    (hc : bs[skipEnd bs k]? = some c) : dAt bs k = some (skipEnd bs k, c) := by
  unfold dAt; rw [ite_eq_left hk, hc]; rfl

theorem w8_123 : (W8 123 : w8) = 123#8 := by decide
theorem w8_125 : (W8 125 : w8) = 125#8 := by decide
theorem w8_93 : (W8 93 : w8) = 93#8 := by decide
theorem w8_34 : (W8 34 : w8) = 34#8 := by decide
theorem w8_44 : (W8 44 : w8) = 44#8 := by decide

/-! ## The walk -/

/-- At a member's key: inside a top-level object (`[{]`), state 2 (expecting a key or, if `eOK`,
the closing brace), the run from `k` Done; and if `eOK` the next byte is not `}`. -/
def objKeyOk (bs : List w8) (k : Nat) (eOK : Bool) : Prop :=
  k ≤ bs.length ∧ (goL (bs.drop k) k [W8 123] 2 eOK true).1 = 0 ∧
    (eOK = true → bs[skipEnd bs k]? ≠ some (W8 125))

/-- At a member's value (after the colon): state 0, the run from `k` Done. -/
def objValOk (bs : List w8) (k : Nat) : Prop :=
  k ≤ bs.length ∧ (goL (bs.drop k) k [W8 123] 0 false true).1 = 0

/-- After a member's value: state 1, the run from `k` Done. -/
def objAfterOk (bs : List w8) (k : Nat) : Prop :=
  k ≤ bs.length ∧ (goL (bs.drop k) k [W8 123] 1 false true).1 = 0

/-- **The top-level value**: its first byte, and (any value) its end. -/
theorem top_at (bs : List w8) (h : (scanL bs true).1 = 0) :
    ∃ j c, dAt bs 0 = some (j, c) ∧ dEnd bs j = some (j + (scanL (bs.drop j) true).2) := by
  have h' : (goL (bs.drop 0) 0 [] 0 false true).1 = 0 := by simpa [scanL] using h
  obtain ⟨c, hc, -, -⟩ := goL_at_ns h'
  refine ⟨skipEnd bs 0, c, dAt_of (Nat.zero_le _) hc, ?_⟩
  have e := goL_skip bs 0 [] 0 false true
  rw [goL_idx_at (bs.drop (skipEnd bs 0))] at e
  have hfst : (scanL (bs.drop (skipEnd bs 0)) true).1 = 0 :=
    (congrArg Prod.fst e).symm.trans h'
  unfold dEnd
  rw [ite_eq_left ⟨Nat.le_of_lt (lt_of_getElem? hc), hfst⟩]

/-- **A top-level object**: `Empty` after the brace; when not empty, at the first key with eOK. -/
theorem top_obj (bs : List w8) (h : (scanL bs true).1 = 0) (j : Nat)
    (hj : dAt bs 0 = some (j, W8 123)) :
    ∃ e k, dEmpty bs j = some (e, k) ∧ (e = false → objKeyOk bs k true) := by
  obtain ⟨-, rfl, hc, hlt⟩ := dAt_some hj
  have h' : (goL (bs.drop 0) 0 [] 0 false true).1 = 0 := by simpa [scanL] using h
  obtain ⟨c, hc', -, e⟩ := goL_at_ns h'
  rw [hc] at hc'; cases hc'
  rw [e, w8_123, goL_open _ _ _ _ _ _ (Or.inr rfl) (by simp)] at h'
  simp only [ite_true] at h'
  obtain ⟨c', hc', -, -⟩ := goL_at_ns h'
  by_cases hcl : c' = W8 93 ∨ c' = W8 125
  · refine ⟨true, skipEnd bs (skipEnd bs 0 + 1) + 1, ?_, fun hf => by cases hf⟩
    unfold dEmpty; rw [ite_eq_left hlt, hc']; exact congrArg some (ite_eq_left hcl)
  · refine ⟨false, skipEnd bs 0 + 1, ?_, fun _ => ⟨by omega, by rw [w8_123]; exact h', fun _ => ?_⟩⟩
    · unfold dEmpty; rw [ite_eq_left hlt, hc']; exact congrArg some (ite_eq_right hcl)
    · rw [hc']; intro he; cases he; exact hcl (Or.inr rfl)

/-- **A key**: `Member` is `some`, and the walk is at the value, strictly further. -/
theorem obj_key (hstr : ∀ (bs : List w8) (j : Nat), j ≤ bs.length → (strL (bs.drop j) j).1 = 0 →
      unqEnd bs j + 1 = (strL (bs.drop j) j).2)
    (bs : List w8) (k : Nat) (eOK : Bool) (h : objKeyOk bs k eOK) :
    ∃ key k1, dMem bs k = some (key, k1) ∧ k < k1 ∧ objValOk bs k1 := by
  obtain ⟨hk, hd, hne⟩ := h
  rw [w8_123] at hd
  obtain ⟨c, hc, hsp, e⟩ := goL_at_ns hd
  rw [e] at hd
  have hslt := lt_of_getElem? hc
  have hsk := skipEnd_ge bs k
  have h34 : c = 34#8 := by
    by_cases h34 : c = 34#8
    · exact h34
    · exfalso
      have hcl : ¬(c = 125#8 ∧ eOK = true) := by
        rintro ⟨rfl, rfl⟩; exact hne rfl (by rw [hc, w8_125])
      rw [goL_bad2 _ _ _ _ _ _ hsp hcl h34] at hd; simp at hd
  subst h34
  rw [goL_key] at hd
  dsimp only at hd
  generalize hs : skipEnd bs k = s at *
  have hq := strL_bd (bs.drop (s + 1)) (s + 1)
  have hlen : (bs.drop (s + 1)).length = bs.length - (s + 1) := by simp
  generalize hQ : strL (bs.drop (s + 1)) (s + 1) = Q at hd hq
  by_cases hQ1 : Q.1 = 0
  · simp only [hQ1, ne_eq, not_true_eq_false, ite_false] at hd
    have hun := hstr bs (s + 1) (by omega) (by rw [hQ]; exact hQ1)
    rw [hQ] at hun
    have hQ2 := hq.2.2 hQ1
    rw [drop_after bs s Q.2 (by omega)] at hd
    obtain ⟨c2, hc2, hsp2, e2⟩ := goL_at_ns hd
    rw [e2] at hd
    have h58 : c2 = 58#8 := by
      by_cases h58 : c2 = 58#8
      · exact h58
      · rw [goL_bad3 _ _ _ _ _ _ hsp2 h58] at hd; simp at hd
    subst h58
    rw [goL_colon] at hd
    have hs2 := lt_of_getElem? hc2
    have hs2' := skipEnd_ge bs Q.2
    refine ⟨unqFrom bs (s + 1), skipEnd bs (unqEnd bs (s + 1) + 1) + 1, ?_, ?_, ?_⟩
    · unfold dMem
      rw [hs, ite_eq_left ⟨hk, by rw [hc, w8_34], by omega⟩]
    · rw [show unqEnd bs (s + 1) + 1 = Q.2 by omega]; omega
    · rw [show unqEnd bs (s + 1) + 1 = Q.2 by omega]
      exact ⟨by omega, by rw [w8_123]; exact hd⟩
  · simp only [hQ1, ne_eq, not_false_eq_true, ite_true] at hd

/-- **A value**: `At` and `ValueEnd` of it are `some`, and the walk is after it, strictly
further. -/
theorem obj_val (bs : List w8) (k : Nat) (h : objValOk bs k) :
    ∃ j c k2, dAt bs k = some (j, c) ∧ dEnd bs j = some k2 ∧ k < k2 ∧ objAfterOk bs k2 := by
  obtain ⟨hk, hd⟩ := h
  rw [w8_123] at hd
  obtain ⟨c, hc, -, -⟩ := goL_at_ns hd
  obtain ⟨m, hm1, hm2, h0, h1⟩ := goL_elem true [123#8] (by simp) _ (bs.drop k) rfl k k false
    (Or.inl rfl) hd
  simp only [List.length_drop] at hm2
  have hslt := lt_of_getElem? hc
  have e := goL_skip bs k [] 0 false true
  rw [h0, goL_idx_at (bs.drop (skipEnd bs k))] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  refine ⟨_, _, k + m, dAt_of hk hc, ?_, by omega, ?_⟩
  · unfold dEnd
    rw [ite_eq_left ⟨by omega, by simp only [scanL]; exact e1.symm⟩]
    simp only [scanL]; congr 1; omega
  · refine ⟨by omega, ?_⟩
    have hdd : (bs.drop k).drop m = bs.drop (k + m) := by
      rw [List.drop_drop]
    rw [h1, hdd] at hd
    rw [w8_123]; exact hd

/-- **After a value**: `Next` is `some`; a `,` leads to the next key (eOK false), strictly
further. -/
theorem obj_next (bs : List w8) (k : Nat) (h : objAfterOk bs k) :
    ∃ more k3, dNext bs k = some (more, k3) ∧ k < k3 ∧ k3 ≤ bs.length ∧
      (more = true → objKeyOk bs k3 false) := by
  obtain ⟨hk, hd⟩ := h
  rw [w8_123] at hd
  obtain ⟨c, hc, -, e⟩ := goL_at_ns hd
  have hslt := lt_of_getElem? hc
  have hsk := skipEnd_ge bs k
  refine ⟨decide (c = W8 44), skipEnd bs k + 1, ?_, by omega, by omega, ?_⟩
  · unfold dNext; rw [dAt_of hk hc]; rfl
  · intro hm
    have h44 : c = 44#8 := by rw [← w8_44]; simpa using hm
    subst h44
    rw [e, goL_comma] at hd
    simp only [ite_true] at hd
    exact ⟨by omega, by rw [w8_123]; exact hd, fun h => by cases h⟩

end models_lab.jsoncodec
end Perennial
