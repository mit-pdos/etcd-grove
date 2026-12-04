/-
**Where a valid JSON string closes** (#85 hashkv2, 2026-12-04): the scanner's string loop
(`JsonScan.strL`) and the string decoder's end index (`unqEnd`) agree. When the scanner finds the
string done from index `j`, the decoder, stepping from `j` (`stepF`: a plain byte, an escape, a
`\u` escape or a surrogate pair of them, a UTF-8 sequence), reaches the same closing quote:
`unqEnd_strL`. Every decoder step lands on an index the scanner passes through in the same state
(the bytes of a UTF-8 sequence after its first are continuation bytes, `0x80` or above, which the
scanner takes one at a time; a `\u` the decoder does not take as an escape, `hex4Ok` false, is one
the scanner rejects). Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Unquote
public import Net.Proof.models_lab.jsoncodec.Scan.StrSteps
public import Net.Proof.models_lab.jsoncodec.Scan.Bounds

@[expose] public section

set_option linter.deprecated false

namespace Perennial
namespace models_lab.jsoncodec

open JsonScan

theorem strEnd_get (bs : List w8) (j : Nat) (h : j < bs.length) :
    bs[j]? = some (bs.getD j (W8 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- Hexadecimal digits at `k`, `k+1`, ..., `k+n-1`: `hexR n` goes on with the string at `k+n`. -/
theorem strEnd_hexR_ok (bs : List w8) : ∀ (n k : Nat),
    (∀ i < n, k + i < bs.length ∧ isHexB (bs.getD (k + i) (W8 0)) = true) →
    hexR n (bs.drop k) k = strL (bs.drop (k + n)) (k + n)
  | 0, k, _ => by simp [hexR]
  | n + 1, k, h => by
    obtain ⟨h1, h2⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at h1 h2
    rw [hexR_ok bs k n _ (strEnd_get bs k h1) h2,
      strEnd_hexR_ok bs n (k + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rw [show k + (i + 1) = k + 1 + i by omega] at this; exact this)]
    rw [show k + 1 + n = k + (n + 1) by omega]

/-- `hexR n` done: the `n` bytes at `k` are hexadecimal digits. -/
theorem strEnd_hexR_done (bs : List w8) : ∀ (n k : Nat), (hexR n (bs.drop k) k).1 = 0 →
    ∀ i < n, k + i < bs.length ∧ isHexB (bs.getD (k + i) (W8 0)) = true
  | 0, _, _ => fun i hi => absurd hi (by omega)
  | n + 1, k, h => by
    have hk : k < bs.length := by
      rcases Nat.lt_or_ge k bs.length with hk | hk
      · exact hk
      · rw [hexR_end bs k n hk] at h; simp at h
    have hx : isHexB (bs.getD k (W8 0)) = true := by
      cases hb : isHexB (bs.getD k (W8 0))
      · rw [hexR_bad bs k n _ (strEnd_get bs k hk) hb] at h; simp at h
      · rfl
    rw [hexR_ok bs k n _ (strEnd_get bs k hk) hx] at h
    intro i hi
    rcases i with _ | i
    · exact ⟨by omega, by simpa using hx⟩
    · have := strEnd_hexR_done bs n (k + 1) h i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

theorem strEnd_hex4Ok (bs : List w8) (k : Nat)
    (h : ∀ i < 4, k + i < bs.length ∧ isHexB (bs.getD (k + i) (W8 0)) = true) :
    hex4Ok bs k = true := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  unfold hex4Ok
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨by omega, h0.2⟩, h1.2⟩, h2.2⟩, h3.2⟩

theorem strEnd_of_hex4Ok (bs : List w8) (k : Nat) (h : hex4Ok bs k = true) :
    ∀ i < 4, k + i < bs.length ∧ isHexB (bs.getD (k + i) (W8 0)) = true := by
  unfold hex4Ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, a⟩, b⟩, c⟩, d⟩ := h
  intro i hi
  refine ⟨by omega, ?_⟩
  match i, hi with
  | 0, _ => simpa using a
  | 1, _ => exact b
  | 2, _ => exact c
  | 3, _ => exact d
  | _ + 4, hi => exact absurd hi (by omega)

/-- A one-character escape the decoder takes is one the scanner takes. -/
theorem strEnd_escSimple (e c : w8) (h : escSimple e = some c) : escB e = true ∧ e ≠ 117#8 := by
  unfold escSimple at h
  by_cases h1 : e = W8 34 ∨ e = W8 92 ∨ e = W8 47
  · rcases h1 with rfl | rfl | rfl <;> decide
  rw [if_neg h1] at h
  by_cases h2 : e = W8 98
  · subst h2; decide
  rw [if_neg h2] at h
  by_cases h3 : e = W8 102
  · subst h3; decide
  rw [if_neg h3] at h
  by_cases h4 : e = W8 110
  · subst h4; decide
  rw [if_neg h4] at h
  by_cases h5 : e = W8 114
  · subst h5; decide
  rw [if_neg h5] at h
  by_cases h6 : e = W8 116
  · subst h6; decide
  rw [if_neg h6] at h
  cases h

/-- A byte after a backslash that is neither a one-character escape nor `u` is one the scanner
rejects. -/
theorem strEnd_escNone (e : w8) (h : escSimple e = none) (hu : e ≠ 117#8) : escB e = false := by
  cases hb : escB e
  · rfl
  · exfalso
    unfold escB at hb
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

/-- Bytes the scanner walks through one at a time. -/
def strEnd_plain (c : w8) : Prop := c ≠ 34#8 ∧ ¬ c < 32#8 ∧ c ≠ 92#8

theorem strEnd_run (bs : List w8) : ∀ (k j : Nat),
    (∀ i < k, j + i < bs.length ∧ strEnd_plain (bs.getD (j + i) (W8 0))) →
    strL (bs.drop j) j = strL (bs.drop (j + k)) (j + k)
  | 0, j, _ => rfl
  | k + 1, j, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3 h4
    rw [strL_other bs j _ (strEnd_get bs j h1) h2 h3 h4,
      strEnd_run bs k (j + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rw [show j + (i + 1) = j + 1 + i by omega] at this; exact this)]
    rw [show j + 1 + k = j + (k + 1) by omega]

theorem strEnd_plain_hi (c : w8) (h : 128 ≤ c.toNat) : strEnd_plain c := by
  refine ⟨?_, ?_, ?_⟩
  · intro e; rw [e] at h; exact absurd h (by decide)
  · rw [BitVec.lt_def]; simp; omega
  · intro e; rw [e] at h; exact absurd h (by decide)

/-- The bytes after the first of a valid UTF-8 sequence are continuation bytes. -/
theorem strEnd_seqLenB (c c1 c2 c3 : w8) :
    (2 ≤ seqLenB c c1 c2 c3 → 128 ≤ c1.toNat) ∧ (3 ≤ seqLenB c c1 c2 c3 → 128 ≤ c2.toNat) ∧
    (4 ≤ seqLenB c c1 c2 c3 → 128 ≤ c3.toNat) := by
  have hlo := loB_ge c
  have e1 := uintZ_w8 c1
  have e2 := uintZ_w8 c2
  have e3 := uintZ_w8 c3
  have h128 : uint.Z (W8 128) = 128 := by decide
  generalize hn : seqLenB c c1 c2 c3 = n
  unfold seqLenB at hn
  repeat' split at hn
  all_goals refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem strEnd_seqLenAt (bs : List w8) (j : Nat) (hj : j < bs.length)
    (hc : 128 ≤ (bs.getD j (W8 0)).toNat) :
    ∀ i < seqLenAt bs j, j + i < bs.length ∧ strEnd_plain (bs.getD (j + i) (W8 0)) := by
  have hle := seqLenAt_le bs j hj
  have h4 := seqLenB_le4 (bs.getD j (W8 0)) (bs.getD (j + 1) (W8 0)) (bs.getD (j + 2) (W8 0))
    (bs.getD (j + 3) (W8 0))
  obtain ⟨s1, s2, s3⟩ := strEnd_seqLenB (bs.getD j (W8 0)) (bs.getD (j + 1) (W8 0))
    (bs.getD (j + 2) (W8 0)) (bs.getD (j + 3) (W8 0))
  unfold seqLenAt at hle ⊢
  intro i hi
  refine ⟨by omega, strEnd_plain_hi _ ?_⟩
  match i, hi with
  | 0, _ => simpa using hc
  | 1, hi => exact s1 (by omega)
  | 2, hi => exact s2 (by omega)
  | 3, hi => exact s3 (by omega)
  | _ + 4, hi => exact absurd hi (by omega)

theorem strEnd_go (bs : List w8) : ∀ n j, bs.length - j = n → j ≤ bs.length →
    (strL (bs.drop j) j).1 = 0 → unqEnd bs j + 1 = (strL (bs.drop j) j).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro j hn hj h
  -- a step of the decoder to `k`, through which the scanner passes in the same state
  have IH : ∀ k, j < k → k ≤ bs.length → strL (bs.drop j) j = strL (bs.drop k) k →
      unqEnd bs k = unqEnd bs j → unqEnd bs j + 1 = (strL (bs.drop j) j).2 := by
    intro k hk1 hk2 hs hu
    rw [hs] at h ⊢; rw [← hu]; exact ih (bs.length - k) (by omega) k rfl hk2 h
  have hlt : j < bs.length := by
    rcases Nat.lt_or_ge j bs.length with hk | hk
    · exact hk
    · rw [strL_end bs j hk] at h; simp at h
  have hg := strEnd_get bs j hlt
  obtain ⟨c, hc⟩ : ∃ c, bs.getD j (W8 0) = c := ⟨_, rfl⟩
  rw [hc] at hg
  by_cases hq : c = 34#8
  · subst hq
    rw [strL_q bs j hg, unqEnd_stop bs j (fun ⟨_, h2⟩ => h2 (by rw [hc]; decide))]
  have hq' : bs.getD j (W8 0) ≠ W8 34 := by rw [hc]; intro e; exact hq (by rw [e]; decide)
  have hstep := unqEnd_step bs j hlt hq'
  by_cases hctl : c < 32#8
  · rw [strL_ctl bs j c hg hq hctl] at h; simp at h
  by_cases hb : c = 92#8
  · subst hb
    have hsf : stepF bs j = escF bs j := by
      unfold stepF; rw [if_pos (by rw [hc]; decide)]
    rw [hsf] at hstep
    by_cases hl : bs.length ≤ j + 1
    · rw [strL_bs_end bs j hg hl] at h; simp at h
    have hg1 := strEnd_get bs (j + 1) (by omega)
    obtain ⟨e, he⟩ : ∃ e, bs.getD (j + 1) (W8 0) = e := ⟨_, rfl⟩
    rw [he] at hg1
    unfold escF at hstep
    rw [if_neg hl, he] at hstep
    cases ho : escSimple e with
    | some c' =>
      simp only [ho] at hstep
      obtain ⟨hesc, hu⟩ := strEnd_escSimple e c' ho
      exact IH (j + 2) (by omega) (by omega) (strL_esc bs j e hg hg1 hu hesc) hstep.symm
    | none =>
      simp only [ho] at hstep
      by_cases hu : e = 117#8
      · subst hu
        rw [if_pos (by decide)] at hstep
        have hsu := strL_u bs j hg hg1
        have hhex := strEnd_hexR_done bs 4 (j + 2) (by rw [← hsu]; exact h)
        have hok := strEnd_hex4Ok bs (j + 2) hhex
        have h6 : strL (bs.drop j) j = strL (bs.drop (j + 6)) (j + 6) := by
          rw [hsu, strEnd_hexR_ok bs 4 (j + 2) hhex]
        have hl6 : j + 6 ≤ bs.length := by have := (hhex 3 (by omega)).1; omega
        have hU : escU bs j = if uint.Z (hex4V bs (j + 2)) < uint.Z (W64 55296) ∨
              uint.Z (W64 57343) < uint.Z (hex4V bs (j + 2)) then
            (encR (hex4V bs (j + 2)), j + 6)
          else if surPair bs j = true then
            (encR (pairCP (hex4V bs (j + 2)) (hex4V bs (j + 8))), j + 12)
          else (fffd, j + 6) := by
          unfold escU; rw [if_neg (by simp [hok])]
        rw [hU] at hstep
        by_cases c2 : uint.Z (hex4V bs (j + 2)) < uint.Z (W64 55296) ∨
            uint.Z (W64 57343) < uint.Z (hex4V bs (j + 2))
        · rw [if_pos c2] at hstep
          exact IH (j + 6) (by omega) hl6 h6 hstep.symm
        rw [if_neg c2] at hstep
        by_cases c3 : surPair bs j = true
        · rw [if_pos c3] at hstep
          obtain ⟨-, h7, g6, g7, hok8, -, -⟩ := (surPair_eq bs j).1 c3
          have hg6 := strEnd_get bs (j + 6) (by omega)
          have hg7 := strEnd_get bs (j + 7) h7
          rw [g6, show (W8 92 : w8) = 92#8 by decide] at hg6
          rw [g7, show (W8 117 : w8) = 117#8 by decide] at hg7
          have hhex8 := strEnd_of_hex4Ok bs (j + 8) hok8
          have h12 : strL (bs.drop j) j = strL (bs.drop (j + 12)) (j + 12) := by
            rw [h6, strL_u bs (j + 6) hg6 hg7, show j + 6 + 2 = j + 8 by omega,
              strEnd_hexR_ok bs 4 (j + 8) hhex8]
          have hl12 : j + 12 ≤ bs.length := by have := (hhex8 3 (by omega)).1; omega
          exact IH (j + 12) (by omega) hl12 h12 hstep.symm
        · rw [if_neg c3] at hstep
          exact IH (j + 6) (by omega) hl6 h6 hstep.symm
      · rw [strL_badesc bs j e hg hg1 hu (strEnd_escNone e ho hu)] at h; simp at h
  -- a byte other than a quote, a control byte or a backslash
  have hp : strEnd_plain c := ⟨hq, hctl, hb⟩
  have hb' : bs.getD j (W8 0) ≠ W8 92 := by rw [hc]; intro e; exact hb (by rw [e]; decide)
  by_cases ha : c.toNat < 0x80
  · have hsf : stepF bs j = ([c], j + 1) := by
      unfold stepF; rw [if_neg hb', hc, if_pos ha]
    rw [hsf] at hstep
    exact IH (j + 1) (by omega) (by omega)
      (strEnd_run bs 1 j (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [Nat.add_zero, hc]; exact ⟨hlt, hp⟩)) hstep.symm
  · have hsf : (stepF bs j).2 = j + seqLenAt bs j := by
      unfold stepF; rw [if_neg hb', hc, if_neg ha]
      by_cases h1 : seqLenAt bs j = 1
      · rw [if_pos h1, h1]
      · rw [if_neg h1]
    rw [hsf] at hstep
    have hpos := seqLenAt_pos bs j
    have hle := seqLenAt_le bs j hlt
    exact IH (j + seqLenAt bs j) (by omega) hle
      (strEnd_run bs _ j (strEnd_seqLenAt bs j hlt (by rw [hc]; omega))) hstep.symm

/-- **The scanner and the decoder agree on where a string closes**: when the scanner finds the
string whose contents start at `bs[j]` done, the decoder's closing quote is the byte before the
scanner's end. -/
theorem unqEnd_strL (bs : List w8) (j : Nat) (hj : j ≤ bs.length)
    (h : (JsonScan.strL (bs.drop j) j).1 = 0) :
    unqEnd bs j + 1 = (JsonScan.strL (bs.drop j) j).2 :=
  strEnd_go bs _ j rfl hj h

/-- The decoder's closing quote of a string the scanner finds done is in `bs`. -/
theorem unqEnd_strL_lt (bs : List w8) (j : Nat) (hj : j ≤ bs.length)
    (h : (JsonScan.strL (bs.drop j) j).1 = 0) : unqEnd bs j < bs.length := by
  have e := unqEnd_strL bs j hj h
  have := (JsonScan.strL_bd (bs.drop j) j).2.1
  simp only [List.length_drop] at this
  omega

end models_lab.jsoncodec
end Perennial
