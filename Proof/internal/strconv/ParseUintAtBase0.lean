/-
`internal.strconv.ParseUint` in base 0 on a decimal text (see its spec). A text that begins with `0` is `"0"`: Go then
reads the rest, nothing, in base 8. The loop is Perennial's (`Perennial/Proof/internal/strconv/ParseUint.lean`), without
the errors.
-/
module

public import Spec.internal.strconv.ParseUintAtBase0
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.ProgramLogic Iris.Std
open Iris.BI hiding decide_true

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- What the loop starts from: the digits left, their base, and what they denote. -/
theorem internal.strconv.fmtUint10_base0 (n : w64) :
    let s := internal.strconv.fmtUint n (W64 10)
    (∀ x ∈ s, 48 ≤ uint.nat x ∧ uint.nat x ≤ 57) ∧ s ≠ [] ∧
      (s.head? = some (W8 48) → s = [W8 48] ∧ n = W64 0) ∧
      internal.strconv.parseDigits 10 (2 ^ 64 - 1) s 0 = .ok (uint.nat n) := by
  have hb : 2 ≤ (W64 10).toNat := by decide
  have hne : internal.strconv.fmtUint n (W64 10) ≠ [] := by
    obtain ⟨c, cs, h, -⟩ := internal.strconv.fmtUint10_head n
    rw [h]; simp
  have hval := internal.strconv.parseUint_fmtUint10 n
  rw [internal.strconv.parseUint_of_ne hne] at hval
  refine ⟨?_, hne, ?_, hval⟩
  · intro x hx
    unfold internal.strconv.fmtUint at hx
    rw [dite_eq_left hb] at hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hlt : d < 10 := internal.strconv.baseDigits_lt _ hb _ d hd
    unfold internal.strconv.digitChar
    rw [ite_eq_left hlt]
    constructor <;> word
  · intro hh
    by_cases h10 : n.toNat < 10
    · rw [internal.strconv.fmtUint10_lt10 n h10] at hh ⊢
      have hd : ∀ d : Fin 10, internal.strconv.digitChar d.val = W8 48 → d.val = 0 := by decide +kernel
      have h0 := hd ⟨n.toNat, h10⟩ (Option.some.inj hh)
      have h0 : n.toNat = 0 := h0
      refine ⟨by rw [h0]; rfl, ?_⟩
      exact BitVec.eq_of_toNat_eq h0
    · exfalso
      unfold internal.strconv.fmtUint at hh
      rw [dite_eq_left hb, List.head?_map] at hh
      have hlt := internal.strconv.baseDigits_lt (W64 10).toNat hb n.toNat
      have hlead : ∀ m : Nat, 10 ≤ m → (internal.strconv.baseDigits (W64 10).toNat hb m).head? ≠ some 0 := by
        have hh' : (W64 10).toNat = 10 := rfl
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm
          rw [internal.strconv.baseDigits, ite_eq_right (by omega)]
          by_cases h1 : 10 ≤ m / 10
          · have h2 := ih (m / 10) (by omega) h1
            rw [List.head?_append]
            intro h3
            cases hc : (internal.strconv.baseDigits (W64 10).toNat hb (m / 10)).head? with
            | none => exact internal.strconv.baseDigits_ne_nil _ hb _ (List.head?_eq_none_iff.1 hc)
            | some y => simp only [hh'] at h3 hc h2; rw [hc] at h3 h2; simp at h3; exact h2 (by rw [h3])
          · rw [show m / (W64 10).toNat = m / 10 from rfl, internal.strconv.baseDigits, ite_eq_left (by omega)]
            simp; omega
      cases hc : (internal.strconv.baseDigits (W64 10).toNat hb n.toNat) with
      | nil => exact internal.strconv.baseDigits_ne_nil _ hb _ hc
      | cons d ds =>
        have hl := hlead n.toNat (by omega)
        rw [hc] at hh hl hlt
        have hdlt : d < 10 := hlt d (by simp)
        have hd : ∀ d : Fin 10, internal.strconv.digitChar d.val = W8 48 → d.val = 0 := by decide +kernel
        have h0 : d = 0 := hd ⟨d, hdlt⟩ (by simpa using hh)
        exact hl (by rw [h0]; rfl)

theorem internal.strconv.ParseUint.wp_proofAtBase0 :
    internal.strconv.ParseUint.specAtBase0 (GF := GF) (hG := hG) := by
  intro n
  obtain ⟨Hdig, Hne, Hzero, Hval⟩ := internal.strconv.fmtUint10_base0 n
  generalize internal.strconv.fmtUint n (W64 10) = s at *
  wp_start
  wp_auto
  rw [decide_eq_false Hne]
  wp_auto
  have Hlen : s.length ≠ 0 := fun h => Hne (List.length_eq_zero_iff.1 h)
  obtain ⟨c0, Hc0⟩ : ∃ c0, s[0]? = some c0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [Hc0]
  wp_auto
  -- the prefix: `"0"` leaves nothing, in base 8
  wp_join iprop(∃ (b : w64) (t : GoString), "base" ∷ base_ptr ↦ b ∗ "s" ∷ s_ptr ↦ t ∗
      "%Hb" ∷ ⌜(b = W64 10 ∨ b = W64 8) ∧ (∀ x ∈ t, 48 ≤ uint.nat x ∧ uint.nat x ≤ 57) ∧
        internal.strconv.parseDigits (sint.nat b) (2 ^ 64 - 1) t 0 = .ok (uint.nat n)⌝) with [base s]
      as ⟨%b, %t, base, s, %Hb⟩
  · obtain ⟨hs, hn⟩ := Hzero (by rw [List.head?_eq_getElem?]; exact Hc0)
    subst hs hn
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl1
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe
    ipureintro
    refine ⟨Or.inr rfl, ?_, ?_⟩
    · intro x hx
      simp at hx
    · simp [internal.strconv.parseDigits]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨Or.inl rfl, Hdig, Hval⟩
  -- the bit size, 64
  have hbs : sint.nat b = 10 ∨ sint.nat b = 8 := by
    rcases Hb.1 with rfl | rfl
    · left; rfl
    · right; rfl
  -- the cutoff
  wp_join iprop(∃ co : w64, "cutoff" ∷ cutoff_ptr ↦ co ∗ "base" ∷ base_ptr ↦ b ∗
      "%Hco" ∷ ⌜uint.nat co = (2 ^ 64 - 1) / sint.nat b + 1⌝) with [cutoff base]
      as ⟨%co, cutoff, base, %Hco⟩
  · iexists _
    iframe
    ipureintro; decide
  · have h8 : b = W64 8 := Hb.1.resolve_left Hif
    subst h8
    wp_auto
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    decide
  -- the loop over the bytes
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
  have Hmax : uint.nat (W64 1 <<< W64 64 - W64 1) = 2 ^ 64 - 1 := by decide
  have Hbase : sint.nat b = uint.nat b := by word
  have Hdigt := Hb.2.1
  ihave %Hslen := ownSlice_len _ _ _ $$ Hsl
  ihave IH : iprop(∃ (k nv : w64) (cv : w8),
      "i" ∷ i_ptr ↦ k ∗ "n" ∷ n_ptr ↦ nv ∗ "c" ∷ c_ptr ↦ cv ∗
      "underscores" ∷ underscores_ptr ↦ false ∗ "Hsl" ∷ sl ↦* t ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ (t.length : Int)⌝ ∗
      "%Hn" ∷ ⌜internal.strconv.parseDigits (sint.nat b) (2 ^ 64 - 1) (t.drop (sint.nat k)) (uint.nat nv) =
        .ok (uint.nat n)⌝)
      $$ [i n c underscores Hsl]
  · iexists _, _, _
    iframe
    ipureintro
    exact ⟨⟨by word, by word⟩, Hb.2.2⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat k < t.length := by word
    obtain ⟨x, Hx⟩ : ∃ x, t[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hxd := Hdigt x (List.mem_of_getElem? Hx)
    have hdrop : t.drop (sint.nat k) = x :: t.drop (sint.nat k + 1) := by
      rw [List.drop_eq_getElem_cons Hlt]
      congr 1
      rw [List.getElem?_eq_getElem Hlt] at Hx; exact Option.some.inj Hx
    have hdval : internal.strconv.digitVal x = some (uint.nat x - 48) := by
      unfold internal.strconv.digitVal; rw [ite_eq_left Hxd]
    rw [hdrop] at Hn
    -- the digit is below the base and the value fits, or `parseDigits` would not succeed
    have Hdb : uint.nat x - 48 < sint.nat b := by
      apply Classical.byContradiction; intro h
      rw [internal.strconv.parseDigits_cons_ge hdval (by omega)] at Hn; cases Hn
    have Hfit : uint.nat nv * sint.nat b + (uint.nat x - 48) ≤ 2 ^ 64 - 1 := by
      apply Classical.byContradiction; intro h
      rw [internal.strconv.parseDigits_cons_range hdval Hdb (by omega)] at Hn; cases Hn
    rw [internal.strconv.parseDigits_cons_ok hdval Hdb Hfit] at Hn
    simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len from ⟨Hk.1, Hif⟩]
    wp_apply wp_load_slice_index sl (sint.Z k) t (DFrac.own 1) x Hk.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hx
    -- not `_`
    rw [decide_eq_false (show ¬ x = W8 95 by intro h; subst h; exact absurd Hxd.2 (by decide))]
    wp_auto
    -- `'0' <= c && c <= '9'`
    rw [decide_eq_true (show uint.Z (W8 48) ≤ uint.Z x by word)]
    wp_auto
    rw [decide_eq_true (show uint.Z x ≤ uint.Z (W8 57) by word)]
    wp_auto
    have Hdv : uint.nat (x - W8 48) = uint.nat x - 48 := by word
    have Hbw : uint.nat (W8 (sint.Z b)) = sint.nat b := by word
    rw [decide_eq_false (show ¬ uint.Z (W8 (sint.Z b)) ≤ uint.Z (x - W8 48) by word)]
    wp_auto
    have hcut : uint.nat nv < uint.nat co := by
      rw [Hco]
      have : uint.nat nv ≤ (2 ^ 64 - 1) / sint.nat b :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [decide_eq_false (show ¬ uint.Z co ≤ uint.Z nv by word)]
    wp_auto
    -- neither product nor sum wraps
    have Hnb : uint.nat (nv * b) = uint.nat nv * sint.nat b := by
      rw [Hbase] at Hfit ⊢
      have h : nv.toNat * b.toNat + (uint.nat x - 48) ≤ 2 ^ 64 - 1 := Hfit
      exact (BitVec.toNat_mul nv b).trans (Nat.mod_eq_of_lt (by omega))
    have Hdv' : uint.nat (W64 (uint.Z (x - W8 48))) = uint.nat x - 48 := by rw [← Hdv]; word
    have Hn1 : uint.nat (nv * b + W64 (uint.Z (x - W8 48))) = uint.nat nv * sint.nat b + (uint.nat x - 48) := by
      refine (BitVec.toNat_add _ _).trans ?_
      have h1 : (nv * b).toNat = uint.nat nv * sint.nat b := Hnb
      have h2 : (W64 (uint.Z (x - W8 48))).toNat = uint.nat x - 48 := Hdv'
      rw [h1, h2]
      exact Nat.mod_eq_of_lt (by omega)
    generalize nv * b + W64 (uint.Z (x - W8 48)) = n1 at *
    rw [decide_eq_false (show ¬ uint.Z n1 < uint.Z (nv * b) by word)]
    wp_auto
    rw [decide_eq_false (show ¬ uint.Z (W64 1 <<< W64 64 - W64 1) < uint.Z n1 by word)]
    wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hn1, show sint.nat (k + W64 1) = sint.nat k + 1 by word]
    exact Hn
  · -- every byte read
    have hk : sint.nat k = t.length := by word
    rw [hk, List.drop_length] at Hn
    simp only [internal.strconv.parseDigits, internal.strconv.ParseRes.ok.injEq] at Hn
    obtain rfl : nv = n := BitVec.eq_of_toNat_eq Hn
    iapply HΦ
    itrivial

end proof

end Perennial
