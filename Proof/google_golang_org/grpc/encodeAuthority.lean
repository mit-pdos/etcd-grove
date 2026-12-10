/-
The proof of `grpc.encodeAuthority` (`Spec/google_golang_org/grpc/encodeAuthority.lean`).
-/
module

public import Spec.google_golang_org.grpc.encodeAuthority
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len wp_string_len_maxAddr)

/-- **The bytes `encodeAuthority` escapes** (its `shouldEscape`): all but ASCII letters and digits,
RFC 3986's unreserved `-_.~`, sub-delimiters `!$&'()*+,;=` and the authority delimiters `:[]@`. -/
def authEsc (c : w8) : Bool :=
  !decide ((uint.Z (W8 97) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 122)) ∨
    (uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 90)) ∨
    (uint.Z (W8 48) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 57)) ∨
    c = W8 126 ∨ c = W8 46 ∨ c = W8 95 ∨ c = W8 45 ∨
    c = W8 61 ∨ c = W8 59 ∨ c = W8 44 ∨ c = W8 43 ∨ c = W8 42 ∨ c = W8 41 ∨ c = W8 40 ∨
    c = W8 39 ∨ c = W8 38 ∨ c = W8 36 ∨ c = W8 33 ∨
    c = W8 64 ∨ c = W8 93 ∨ c = W8 91 ∨ c = W8 58)

/-- The number of bytes of `l` escaped. -/
def authEscN : List w8 → Nat
  | [] => 0
  | c :: l => (if authEsc c then 1 else 0) + authEscN l

theorem authEscN_append (l1 l2 : List w8) : authEscN (l1 ++ l2) = authEscN l1 + authEscN l2 := by
  induction l1 with
  | nil => simp [authEscN]
  | cons c l ih => simp only [List.cons_append, authEscN, ih]; omega

theorem authEscN_le (l : List w8) : authEscN l ≤ l.length := by
  induction l with
  | nil => simp [authEscN]
  | cons c l ih => simp only [authEscN, List.length_cons]; split <;> omega

theorem authEsc_r1 (c : w8) (h1 : uint.Z (W8 97) ≤ uint.Z c) (h2 : uint.Z c ≤ uint.Z (W8 122))
    (he : authEsc c = true) : False := by
  simp only [authEsc, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
  exact he.1 ⟨h1, h2⟩

theorem authEsc_r2 (c : w8) (h1 : uint.Z (W8 65) ≤ uint.Z c) (h2 : uint.Z c ≤ uint.Z (W8 90))
    (he : authEsc c = true) : False := by
  simp only [authEsc, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
  exact he.2.1 ⟨h1, h2⟩

theorem authEsc_r3 (c : w8) (h1 : uint.Z (W8 48) ≤ uint.Z c) (h2 : uint.Z c ≤ uint.Z (W8 57))
    (he : authEsc c = true) : False := by
  simp only [authEsc, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
  exact he.2.2.1 ⟨h1, h2⟩

theorem nr_a (a b c : w8) (h : ¬ uint.Z a ≤ uint.Z c) : ¬ (uint.Z a ≤ uint.Z c ∧ uint.Z c ≤ uint.Z b) :=
  fun h' => h h'.1

theorem nr_b (a b c : w8) (h : ¬ uint.Z c ≤ uint.Z b) : ¬ (uint.Z a ≤ uint.Z c ∧ uint.Z c ≤ uint.Z b) :=
  fun h' => h h'.2

theorem authEsc_dflt (c : w8) (h1 : ¬(uint.Z (W8 97) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 122)))
    (h2 : ¬(uint.Z (W8 65) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 90)))
    (h3 : ¬(uint.Z (W8 48) ≤ uint.Z c ∧ uint.Z c ≤ uint.Z (W8 57)))
    (e1 : ¬ c = W8 126) (e2 : ¬ c = W8 46) (e3 : ¬ c = W8 95) (e4 : ¬ c = W8 45) (e5 : ¬ c = W8 61)
    (e6 : ¬ c = W8 59) (e7 : ¬ c = W8 44) (e8 : ¬ c = W8 43) (e9 : ¬ c = W8 42) (e10 : ¬ c = W8 41)
    (e11 : ¬ c = W8 40) (e12 : ¬ c = W8 39) (e13 : ¬ c = W8 38) (e14 : ¬ c = W8 36) (e15 : ¬ c = W8 33)
    (e16 : ¬ c = W8 64) (e17 : ¬ c = W8 93) (e18 : ¬ c = W8 91) (e19 : ¬ c = W8 58)
    (he : authEsc c = false) : False := by
  simp only [authEsc, Bool.not_eq_false', decide_eq_true_eq] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    contradiction

/-- The hex digit `encodeAuthority` writes for `i < 16`. -/
def authHexD (i : w8) : w8 := (go!"0123456789ABCDEF").getD i.toNat (W8 0)

theorem authUpperhex_get (i : w8) (h : i.toNat < 16) :
    (if 0 ≤ sint.Z (W64 (uint.Z i)) then (go!"0123456789ABCDEF")[sint.nat (W64 (uint.Z i))]?
      else none) = some (authHexD i) := by
  have h1 : 0 ≤ sint.Z (W64 (uint.Z i)) := by word
  have h2 : sint.nat (W64 (uint.Z i)) = i.toNat := by word
  rw [if_pos h1, h2]
  unfold authHexD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  rfl

theorem authShr4_lt (x : w8) : (x >>> W64 4).toNat < 16 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have h4 : (W64 4).toNat = 4 := by decide
  rw [h4]; omega

theorem authAnd15_lt (x : w8) : (x &&& W8 15).toNat < 16 := by
  rw [BitVec.toNat_and]
  have := Nat.and_le_right (n := x.toNat) (m := (W8 15).toNat)
  have h15 : (W8 15).toNat = 15 := by decide
  omega

theorem take_succ_of' (s : List w8) (k : Nat) (x : w8) (hx : s[k]? = some x) :
    s.take (k + 1) = s.take k ++ [x] := by
  rw [List.take_add_one, hx]; rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

set_option maxHeartbeats 1000000 in
theorem grpc.encodeAuthority.wp_proof : grpc.encodeAuthority.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  -- `shouldEscape`, once: it returns `authEsc c`
  ihave Hsf : (∃ F : GoFunc, shouldEscape_ptr ↦ F ∗
      □ ∀ c : w8, {{ True }} (App (Val #F) (Val #c)) {{ RET #(authEsc c); True }} : IProp GF)
      $$ [shouldEscape]
  · iexists _
    isplitl [shouldEscape]
    · iexact shouldEscape
    iintro !> %c
    wp_start
    generalize he : authEsc c = b
    repeat' (first | wp_if_destruct | wp_auto)
    all_goals (
      cases b
      all_goals first
        | (iapply HΦ; itrivial)
        | (exfalso; first
          | (revert he; decide)
          | (refine authEsc_r1 _ ?_ ?_ he <;> assumption)
          | (refine authEsc_r2 _ ?_ ?_ he <;> assumption)
          | (refine authEsc_r3 _ ?_ ?_ he <;> assumption)
          | (refine authEsc_dflt _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he <;> first | assumption | (apply nr_a; assumption) | (apply nr_b; assumption))))
  icases Hsf with ⟨%F, shouldEscape, #Hsf⟩
  ihave HI : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗
      "hexCount" ∷ hexCount_ptr ↦ W64 (authEscN (s.take (sint.nat k)) : Int) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.nat k ≤ s.length⌝ : IProp GF) $$ [i hexCount]
  · iexists W64 0
    rw [show sint.nat (W64 0) = 0 from rfl]
    simp only [List.take_zero, authEscN]
    iframe
    ipureintro; constructor <;> word
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases hlt : sint.Z k < sint.Z (W64 (s.length : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    have hi : sint.nat k < s.length := by word
    obtain ⟨x, hx⟩ : ∃ x, s[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hk.1), hx]
    wp_auto
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hcnt : authEscN (s.take (sint.nat (k + W64 1))) =
        authEscN (s.take (sint.nat k)) + (if authEsc x then 1 else 0) := by
      rw [hk1, take_succ_of' s _ x hx, authEscN_append]; simp [authEscN]
    wp_apply Hsf
    cases he : authEsc x
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      wp_auto
      wp_for_post
      iframe
      iexists (k + W64 1)
      rw [hcnt]
      iframe
      ipureintro; constructor <;> word
    · simp only [he, ↓reduceIte] at hcnt
      wp_auto
      wp_for_post
      iframe
      iexists (k + W64 1)
      rw [hcnt, show W64 ((authEscN (s.take (sint.nat k)) + 1 : Nat) : Int) =
        W64 (authEscN (s.take (sint.nat k)) : Int) + W64 1 by push_cast; word]
      iframe
      ipureintro; constructor <;> word
  · simp only [hlt, decide_false, false_neq_true, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    have hkl : sint.nat k = s.length := by word
    rw [hkl, List.take_length]
    wp_auto
    by_cases hz : authEscN s = 0
    · rw [decide_eq_true (show W64 ((authEscN s : Nat) : Int) = W64 0 by rw [hz]; rfl)]
      wp_auto
      iapply HΦ; itrivial
    rw [decide_eq_false (show W64 ((authEscN s : Nat) : Int) ≠ W64 0 by
      intro h; apply hz; have hb := authEscN_le s
      have := congrArg (fun w : w64 => sint.Z w) h; simp at this; word)]
    wp_auto
    wp_apply wp_string_len_maxAddr as %HlM
    have hsb := authEscN_le s
    have hlen : 3 * s.length < 2 ^ 63 := by unfold maxAddr at HlM; omega
    have hreq : W64 (s.length : Int) + W64 2 * W64 ((authEscN s : Nat) : Int) =
        W64 ((s.length + 2 * authEscN s : Nat) : Int) := by word
    rw [hreq]
    have hRz : sint.Z (W64 ((s.length + 2 * authEscN s : Nat) : Int)) =
        ((s.length + 2 * authEscN s : Nat) : Int) := by word
    wp_apply (wp_slice_make2 (V := w8) (W64 ((s.length + 2 * authEscN s : Nat) : Int)))
      as %tsl ⟨Ht, -⟩
    · ipureintro; rw [hRz]; omega
    have hRn : sint.nat (W64 ((s.length + 2 * authEscN s : Nat) : Int)) = s.length + 2 * authEscN s := by
      word
    rw [hRn]
    ihave HK : (∃ (k : w64) (bs : List w8), "i" ∷ i_ptr ↦ k ∗
        "j" ∷ j_ptr ↦ W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) ∗
        "Ht" ∷ tsl ↦* bs ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.nat k ≤ s.length ∧ bs.length = s.length + 2 * authEscN s⌝ :
        IProp GF) $$ [i j Ht]
    · iexists W64 0, _
      rw [show sint.nat (W64 0) = 0 from rfl]
      simp only [List.take_zero, authEscN, Nat.mul_zero, Nat.add_zero]
      iframe
      ipureintro; refine ⟨by word, by omega, by simp⟩
    wp_for HK
    wp_apply wp_string_len as %Hl2
    by_cases hlt2 : sint.Z k < sint.Z (W64 (s.length : Int))
    · simp only [hlt2, _root_.decide_true, ↓reduceIte]
      have hi : sint.nat k < s.length := by word
      obtain ⟨x, hx⟩ : ∃ x, s[sint.nat k]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true Hk.1), hx]
      wp_auto
      have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      have hcnt : authEscN (s.take (sint.nat (k + W64 1))) =
          authEscN (s.take (sint.nat k)) + (if authEsc x then 1 else 0) := by
        rw [hk1, take_succ_of' s _ x hx, authEscN_append]; simp [authEscN]
      have hJ : sint.nat k + 1 + 2 * authEscN (s.take (sint.nat k + 1)) ≤ s.length + 2 * authEscN s := by
        have h1 := authEscN_append (s.take (sint.nat k + 1)) (s.drop (sint.nat k + 1))
        rw [List.take_append_drop] at h1
        have h2 := authEscN_le (s.drop (sint.nat k + 1))
        simp only [List.length_drop] at h2
        omega
      rw [← hk1] at hJ
      ihave %HtL := ownSlice_len $$ Ht
      wp_apply Hsf
      cases he : authEsc x
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
        wp_auto
        rw [hcnt, hk1] at hJ
        rw [ite_eq_left_of_eq_true _ _ (eq_true Hk.1), hx]
        wp_auto
        have hJz : sint.Z (W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int)) =
            ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) := by (clear_props_except [hJ, hlen, hsb]; word)
        have hTz : sint.Z tsl.len = ((s.length + 2 * authEscN s : Nat) : Int) := by
          have := HtL.2; rw [Hk.2.2] at HtL; rw [show sint.nat tsl.len = (sint.Z tsl.len).toNat from rfl] at HtL
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hJz]; omega, by rw [hJz, hTz]; omega⟩)]
        wp_apply wp_store_slice_index tsl _ _ x $$ [Ht] as Ht
        · iframe; ipureintro; constructor
          · rw [hJz]; omega
          · rw [hJz]; omega
        (try wp_auto)
        wp_for_post
        iframe
        iexists (k + W64 1), _
        rw [hcnt, hk1, show W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + W64 1 =
          W64 ((sint.nat k + 1 + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) by push_cast; word]
        iframe
        ipureintro; refine ⟨by word, by omega, by simp [Hk.2.2]⟩
      · simp only [he, ↓reduceIte] at hcnt
        wp_auto
        rw [hcnt, hk1] at hJ
        have hJz : sint.Z (W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int)) =
            ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) := by word
        have hTz : sint.Z tsl.len = ((s.length + 2 * authEscN s : Nat) : Int) := by
          have := HtL.2; rw [Hk.2.2] at HtL; rw [show sint.nat tsl.len = (sint.Z tsl.len).toNat from rfl] at HtL
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hJz]; omega, by rw [hJz, hTz]; omega⟩)]
        wp_apply wp_store_slice_index tsl _ _ (W8 37) $$ [Ht] as Ht
        · iframe; ipureintro; constructor
          · rw [hJz]; omega
          · rw [hJz]; omega
        rw [authUpperhex_get _ (authShr4_lt x)]
        wp_auto
        have hJ1 : sint.Z (W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + W64 1) =
            ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + 1 := by (clear_props_except [hJ, hlen, hsb]; word)
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hJ1]; omega, by rw [hJ1, hTz]; omega⟩)]
        wp_apply wp_store_slice_index tsl _ _ (authHexD (x >>> W64 4)) $$ [Ht] as Ht
        · iframe; ipureintro; constructor
          · rw [hJ1]; omega
          · rw [hJ1]; simp only [List.length_set]; omega
        (try wp_auto)
        rw [authUpperhex_get _ (authAnd15_lt x)]
        wp_auto
        have hJ2 : sint.Z (W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + W64 2) =
            ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + 2 := by (clear_props_except [hJ, hlen, hsb]; word)
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hJ2]; omega, by rw [hJ2, hTz]; omega⟩)]
        wp_apply wp_store_slice_index tsl _ _ (authHexD (x &&& W8 15)) $$ [Ht] as Ht
        · iframe; ipureintro; constructor
          · rw [hJ2]; omega
          · rw [hJ2]; simp only [List.length_set]; omega
        (try wp_auto)
        wp_for_post
        iframe
        iexists (k + W64 1), _
        rw [hcnt, hk1, show W64 ((sint.nat k + 2 * authEscN (s.take (sint.nat k)) : Nat) : Int) + W64 3 =
          W64 ((sint.nat k + 1 + 2 * (authEscN (s.take (sint.nat k)) + 1) : Nat) : Int) by push_cast; word]
        iframe
        ipureintro; refine ⟨by word, by omega, by simp [Hk.2.2]⟩
    · simp only [hlt2, decide_false, false_neq_true, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_bytes_to_string _ _ _ $$ Ht as Ht
      iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
