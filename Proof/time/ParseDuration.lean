/-
`time.ParseDuration` of the text of a duration (`Spec/time/ParseDuration.lean`), from Perennial's spec, which is of any string:
the pure `time.parseDuration` of `time.durationText u` is `u`. Lean-first.
-/
module

public import Perennial.Spec.time.ParseDuration
public import Perennial.Proof.time.ParseDurationBasics
public import Perennial.Proof.internal.strconv.FormatBasics
public import Spec.time.ParseDuration

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace time
open internal.strconv

theorem digitsNat_cons (c : w8) (t : GoString) :
    digitsNat (c :: t) = (c.toNat - 48) * 10 ^ t.length + digitsNat t := by
  have key : ∀ (t : GoString) (a : Nat), t.foldl (fun a c => a * 10 + (c.toNat - 48)) a =
      a * 10 ^ t.length + t.foldl (fun a c => a * 10 + (c.toNat - 48)) 0 := by
    intro t
    induction t with
    | nil => simp
    | cons c t ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * 10 + _), Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
        Nat.mul_comm 10, Nat.add_assoc]
  show (c :: t).foldl _ 0 = _
  rw [List.foldl_cons, key]
  simp [digitsNat]

theorem digitChar10 {g : Nat} (h : g < 10) : (digitChar g).toNat = 48 + g := by
  have : ∀ g : Fin 10, (digitChar g.val).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem W8_digit {g : Nat} (h : g < 10) : (W8 (48 + (g : Nat) : Int)).toNat = 48 + g := by
  have : ∀ g : Fin 10, (W8 (48 + (g.val : Nat) : Int)).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem natText_facts (n : Nat) (h : n < 2 ^ 64) :
    (∀ c ∈ natText n, isDecDigit c = true) ∧ digitsNat (natText n) = n ∧ natText n ≠ [] := by
  have hn : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  unfold natText fmtUint
  rw [dite_eq_left (by decide), hn]
  have hlt := baseDigits_lt (W64 10).toNat (by decide) n
  have hv := digitsVal_baseDigits (W64 10).toNat (by decide) n
  have hne := baseDigits_ne_nil (W64 10).toNat (by decide) n
  generalize baseDigits (W64 10).toNat _ n = ds at hlt hv hne ⊢
  have h10 : (W64 10).toNat = 10 := rfl
  rw [h10] at hlt hv
  refine ⟨?_, ?_, by simpa using hne⟩
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    rw [isDecDigit_iff, digitChar10 (hlt g hg)]
    have := hlt g hg
    omega
  · rw [← hv]
    clear hv hne h
    induction ds using list_snoc_induction with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, digitsNat_snoc,
        ih (fun d hd => hlt d (List.mem_append_left _ hd)), digitsVal_append,
        digitChar10 (hlt a (by simp))]
      omega

theorem fracDigits_facts (p : Nat) : ∀ (v q V : Nat) (acc : GoString),
    (∀ c ∈ acc, isDecDigit c = true) → acc.length ≤ q → digitsNat acc * 10 ^ (q - acc.length) = V →
    (∀ c ∈ fracDigits v p acc, isDecDigit c = true) ∧ (fracDigits v p acc).length ≤ p + q ∧
      digitsNat (fracDigits v p acc) * 10 ^ (p + q - (fracDigits v p acc).length) =
        v % 10 ^ p * 10 ^ q + V := by
  induction p with
  | zero =>
    intro v q V acc h1 h2 h3
    simp only [fracDigits, Nat.zero_add, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]
    exact ⟨h1, h2, h3⟩
  | succ p ih =>
    intro v q V acc h1 h2 h3
    have hg : v % 10 < 10 := Nat.mod_lt _ (by decide)
    have key := ih (v / 10) (q + 1) (v % 10 * 10 ^ q + V)
      (if acc = [] ∧ v % 10 = 0 then [] else W8 (48 + (v % 10 : Nat)) :: acc) (by
        split
        · simp
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · rw [isDecDigit_iff, W8_digit hg]; omega
          · exact h1 c hc) (by split <;> simp <;> omega) (by
        split
        · rename_i h
          obtain ⟨rfl, h⟩ := h
          simp only [digitsNat_nil, Nat.zero_mul] at h3 ⊢
          rw [h, ← h3, Nat.zero_mul]
        · rw [digitsNat_cons, W8_digit hg, List.length_cons, Nat.add_sub_add_right, Nat.add_mul,
            Nat.add_sub_cancel_left, h3, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h2])
    rw [fracDigits]
    rw [show p + 1 + q = p + (q + 1) by omega]
    refine ⟨key.1, key.2.1, key.2.2.trans ?_⟩
    have hm : v % 10 ^ (p + 1) = v / 10 % 10 ^ p * 10 + v % 10 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]; omega
    rw [hm, Nat.add_mul, Nat.pow_succ, Nat.mul_comm (10 ^ q) 10, ← Nat.mul_assoc, Nat.add_assoc]

/-- A component `a.frac` of a unit of `10 ^ p` nanoseconds. -/
theorem comp_frac {a v p : Nat} {u rest : GoString} (ha : a < 2 ^ 64)
    (hu : unitNanos u = some (10 ^ p)) (hr : compStart rest) (hle : a * 10 ^ p + v % 10 ^ p ≤ 2 ^ 63) :
    parseComp (natText a ++ (fracText v p ++ (u ++ rest))) = .ok (a * 10 ^ p + v % 10 ^ p) rest := by
  obtain ⟨h1, h2, h3⟩ := natText_facts a ha
  obtain ⟨f1, f2, f3⟩ := fracDigits_facts p v 0 0 [] (by simp) (Nat.le_refl _) rfl
  rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.add_zero] at f3
  rw [Nat.add_zero] at f2
  have hq : 10 ^ p / 10 ^ (fracDigits v p []).length = 10 ^ (p - (fracDigits v p []).length) :=
    Nat.pow_div f2 (by decide)
  have e : fracText v p = fracPart (fracDigits v p []) := rfl
  rw [e, parseComp_text h1 f1 (.inl h3) hu hr,
    compValue_ok (.inr (Nat.pow_dvd_pow 10 f2)) (by rw [hq, f3, h2]; exact hle), hq, f3, h2]

/-- A component `a` of whole units. -/
theorem comp_int {a n : Nat} {u rest : GoString} (ha : a < 2 ^ 64)
    (hu : unitNanos u = some n) (hr : compStart rest) (hle : a * n ≤ 2 ^ 63) :
    parseComp (natText a ++ (u ++ rest)) = .ok (a * n) rest := by
  obtain ⟨h1, h2, h3⟩ := natText_facts a ha
  have := parseComp_text (fs := []) h1 (by simp) (.inl h3) hu hr
  rw [show fracPart [] = [] from rfl, List.nil_append] at this
  rw [this, compValue_ok (.inl rfl) (by rw [h2, digitsNat_nil, Nat.zero_mul]; exact hle), h2,
    digitsNat_nil, Nat.zero_mul, Nat.add_zero]

theorem compStart_nil : compStart [] := by intro c h; cases h

theorem natText_head {a : Nat} (ha : a < 2 ^ 64) (t : GoString) :
    ∃ c t', natText a ++ t = c :: t' ∧ isDecDigit c = true ∧ (natText a ++ t).length = 1 + t'.length ∧
      t.length ≤ t'.length := by
  obtain ⟨h1, -, h3⟩ := natText_facts a ha
  cases h : natText a with
  | nil => exact absurd h h3
  | cons c t' =>
    refine ⟨c, t' ++ t, rfl, h1 c (by rw [h]; simp), by simp; omega, by simp⟩

theorem compStart_natText {a : Nat} (ha : a < 2 ^ 64) (t : GoString) : compStart (natText a ++ t) := by
  obtain ⟨c, t', h, hd, -⟩ := natText_head ha t
  intro c' hc
  rw [h] at hc
  cases hc
  simp [isUnitByte, hd]

theorem parse_text {a : Nat} (ha : a < 2 ^ 64) {t : GoString} (ht : t ≠ []) :
    parseDuration (natText a ++ t) =
      finishDur false (durLoop (natText a ++ t).length 0 (natText a ++ t)) := by
  obtain ⟨c, t', h, hd, -, hl⟩ := natText_head ha t
  have ht1 := List.length_pos_iff.2 ht
  rw [h]
  rw [isDecDigit_iff] at hd
  have h1 : c ≠ W8 45 := by rintro rfl; revert hd; decide
  have h2 : c ≠ W8 43 := by rintro rfl; revert hd; decide
  unfold parseDuration
  simp only [splitSign, h1, h2, ↓reduceIte, parseUnsigned]
  rw [ite_eq_right (by
    intro he
    have := congrArg List.length he
    simp only [List.length_cons, List.length_nil] at this
    omega), ite_eq_right (List.cons_ne_nil _ _)]

theorem finish_ok {n : Nat} (h : n < 2 ^ 63) : finishDur false (.ok (n : Int)) = .ok (n : Int) := by
  simp only [finishDur, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega)]

theorem parse_one {a v : Nat} {t : GoString} (ha : a < 2 ^ 64) (ht : t ≠ [])
    (hc : parseComp (natText a ++ t) = .ok v []) (hv : v < 2 ^ 63) :
    parseDuration (natText a ++ t) = .ok v := by
  obtain ⟨c, t', h, -, hl, -⟩ := natText_head ha t
  rw [parse_text ha ht, hl, Nat.add_comm, durLoop_cons (by rw [h]; exact List.cons_ne_nil _ _) hc
    (by omega), durLoop_nil, Nat.zero_add, finish_ok hv]

theorem parseDuration_durationText (u : Nat) (hu : u < 2 ^ 63) :
    parseDuration (durationText u) = .ok u := by
  unfold durationText
  by_cases h0 : u = 0
  · subst h0; decide +kernel
  rw [ite_eq_right h0]
  by_cases h1 : u < 1000
  · rw [ite_eq_left h1]
    refine parse_one (by omega) (by decide) ?_ hu
    have := comp_int (a := u) (u := go!"ns") (rest := []) (by omega) rfl compStart_nil
      (by omega)
    rwa [Nat.mul_one, List.append_nil] at this
  rw [ite_eq_right h1]
  by_cases h2 : u < 1000000
  · rw [ite_eq_left h2]
    refine parse_one (by omega) (by simp) ?_ hu
    have := comp_frac (a := u / 1000) (v := u) (p := 3) (u := [W8 194, W8 181, W8 115]) (rest := [])
      (by omega) (by decide) compStart_nil (by omega)
    rwa [List.append_nil, show u / 1000 * 10 ^ 3 + u % 10 ^ 3 = u by omega] at this
  rw [ite_eq_right h2]
  by_cases h3 : u < 1000000000
  · rw [ite_eq_left h3]
    refine parse_one (by omega) (by simp) ?_ hu
    have := comp_frac (a := u / 1000000) (v := u) (p := 6) (u := go!"ms") (rest := [])
      (by omega) (by decide) compStart_nil (by omega)
    rwa [List.append_nil, show u / 1000000 * 10 ^ 6 + u % 10 ^ 6 = u by omega] at this
  rw [ite_eq_right h3]
  simp only
  have hs : u / 1000000000 * 1000000000 + u % 1000000000 = u := by omega
  generalize hsv : u / 1000000000 = s at hs ⊢
  have hsecs := comp_frac (a := s % 60) (v := u) (p := 9) (u := go!"s") (rest := [])
    (by omega) (by decide) compStart_nil (by omega)
  rw [List.append_nil, show (10 : Nat) ^ 9 = 1000000000 by decide] at hsecs
  generalize hS : fracText u 9 ++ go!"s" = S at hsecs ⊢
  have hSne : S ≠ [] := by rw [← hS]; simp
  by_cases h4 : s < 60
  · rw [ite_eq_left h4]
    refine parse_one (by omega) hSne ?_ hu
    rwa [Nat.mod_eq_of_lt h4, hs, ← Nat.mod_eq_of_lt h4] at hsecs
  rw [ite_eq_right h4]
  obtain ⟨c3, t3, e3, -, l3, -⟩ := natText_head (a := s % 60) (by omega) S
  have hstart := compStart_natText (a := s % 60) (by omega) S
  by_cases h5 : s < 3600
  · rw [ite_eq_left h5]
    have hm := comp_int (a := s / 60) (u := go!"m") (rest := natText (s % 60) ++ S) (by omega) rfl hstart
      (by omega)
    obtain ⟨c2, t2, e2, -, l2, l2'⟩ := natText_head (a := s / 60) (by omega)
      (go!"m" ++ (natText (s % 60) ++ S))
    simp only [List.length_append] at l2'
    obtain ⟨k, hk⟩ : ∃ k, t2.length = k + 1 := ⟨t2.length - 1, by simp at l2'; omega⟩
    rw [parse_text (by omega) (by simp), l2, hk, show 1 + (k + 1) = k + 1 + 1 by omega,
      durLoop_cons (by rw [e2]; exact List.cons_ne_nil _ _) hm (by omega),
      durLoop_cons (by rw [e3]; exact List.cons_ne_nil _ _) hsecs (by omega), durLoop_nil,
      show 0 + s / 60 * 60000000000 + (s % 60 * 1000000000 + u % 1000000000) = u by omega, finish_ok hu]
  · rw [ite_eq_right h5]
    have hm := comp_int (a := s / 60 % 60) (u := go!"m") (rest := natText (s % 60) ++ S) (by omega) rfl
      hstart (by omega)
    have hh := comp_int (a := s / 3600) (u := go!"h")
      (rest := natText (s / 60 % 60) ++ (go!"m" ++ (natText (s % 60) ++ S))) (by omega) rfl
      (compStart_natText (by omega) _) (by omega)
    obtain ⟨c2, t2, e2, -, l2, l2'⟩ := natText_head (a := s / 60 % 60) (by omega)
      (go!"m" ++ (natText (s % 60) ++ S))
    obtain ⟨c1, t1, e1, -, l1, l1'⟩ := natText_head (a := s / 3600) (by omega)
      (go!"h" ++ (natText (s / 60 % 60) ++ (go!"m" ++ (natText (s % 60) ++ S))))
    obtain ⟨k, hk⟩ : ∃ k, t1.length = k + 2 := ⟨t1.length - 2, by
      simp only [List.length_append] at l1' l2' l2; simp at l1' l2'; omega⟩
    rw [parse_text (by omega) (by simp), l1, hk, show 1 + (k + 2) = k + 1 + 1 + 1 by omega,
      durLoop_cons (by rw [e1]; exact List.cons_ne_nil _ _) hh (by omega),
      durLoop_cons (by rw [e2]; exact List.cons_ne_nil _ _) hm (by omega),
      durLoop_cons (by rw [e3]; exact List.cons_ne_nil _ _) hsecs (by omega), durLoop_nil,
      show 0 + s / 3600 * 3600000000000 + s / 60 % 60 * 60000000000 +
        (s % 60 * 1000000000 + u % 1000000000) = u by omega, finish_ok hu]

theorem natText_length (n : Nat) : (natText n).length ≤ 20 := fmtUint10_length_le _

theorem fracText_length (v p : Nat) : (fracText v p).length ≤ p + 1 := by
  have := (fracDigits_facts p v 0 0 [] (by simp) (Nat.le_refl _) rfl).2.1
  unfold fracText
  split
  · simp
  · simp only [List.length_cons]; omega

theorem durationText_length (u : Nat) : (durationText u).length ≤ 100 := by
  have a := natText_length
  have f3 := fracText_length u 3
  have f6 := fracText_length u 6
  have f9 := fracText_length u 9
  unfold durationText
  have a1 := a u
  have a2 := a (u / 1000)
  have a3 := a (u / 1000000)
  have a4 := a (u / 1000000000 % 60)
  have a5 := a (u / 1000000000 / 60)
  have a6 := a (u / 1000000000 / 3600)
  have a7 := a (u / 1000000000 / 60 % 60)
  dsimp only
  repeat' split
  all_goals simp only [List.length_append, List.length_cons, List.length_nil]
  all_goals omega

end time

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.ParseDuration.wp_proofText
    (wp_ParseDuration : time.ParseDuration.spec (GF := GF) (hG := hG)) :
    time.ParseDuration.specText (GF := GF) (hG := hG) := by
  intro d hd
  iintro %Φ #Hpkg HΦ
  have hl := time.durationText_length (sint.nat d)
  wp_apply wp_ParseDuration (time.durationText (sint.nat d)) (by omega) $$ Hpkg as %d' %err H
  rw [time.parseDuration_durationText _ (by word)]
  dsimp only
  icases H with ⟨%h1, %h2⟩
  subst h2
  rw [h1, show W64 ((sint.nat d : Nat) : Int) = d by word]
  iapply HΦ
  itrivial

end spec

end Perennial
