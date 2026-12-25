/-
The proof of `parseRequestLine` over `strings.Index`.
-/
module

public import Spec.github_com.soheilhy.cmux.parseRequestLine
public import Proof.github_com.soheilhy.cmux.DepsInit
public import Perennial.Spec.strings.Index
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]

/-- The first space of a line. -/
theorem cmux.index_space (s : List w8) :
    (∃ a b, s = a ++ [W8 32] ++ b ∧ W8 32 ∉ a ∧ internal.bytealg.index s [W8 32] = a.length) ∨
    (W8 32 ∉ s ∧ internal.bytealg.index s [W8 32] = -1) := by
  by_cases h : W8 32 ∈ s
  · obtain ⟨a, b, rfl, ha⟩ := List.eq_append_cons_of_mem h
    refine .inl ⟨a, b, by simp, ha, internal.bytealg.index_eq_of _ _ _ (by simp) fun j hj hp => ha ?_⟩
    obtain ⟨t, ht⟩ := hp
    have h1 : (List.drop j (a ++ W8 32 :: b))[0]? = some (W8 32) := by rw [← ht]; rfl
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_append_left hj] at h1
    exact List.mem_of_getElem? h1
  · refine .inr ⟨h, internal.bytealg.index_eq_neg _ _ fun j hp => h ?_⟩
    obtain ⟨t, ht⟩ := hp
    exact List.mem_of_mem_drop (i := j) (by rw [← ht]; simp)

/-- `s[len(x):len(x)+len(y)]` of `s = x ++ y ++ z`. -/
theorem cmux.string_mid (x y z : List w8) (s : GoString) (lo hi : w64) (h : s = x ++ y ++ z)
    (hlo : sint.Z lo = x.length) (hhi : sint.Z hi = x.length + y.length) :
    (0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ (List.length s : Int)) ∧
    List.take (sint.nat hi - sint.nat lo) (List.drop (sint.nat lo) s) = y := by
  subst h
  have h1 : sint.nat lo = x.length := by show (sint.Z lo).toNat = _; rw [hlo]; omega
  have h2 : sint.nat hi = x.length + y.length := by show (sint.Z hi).toNat = _; rw [hhi]; omega
  refine ⟨⟨by omega, by omega, by rw [hhi]; simp only [List.length_append]; omega⟩, ?_⟩
  rw [h1, h2, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

theorem cmux.parseRequestLine.wp_proof (wp_Index : strings.Index.spec (GF := GF) (hG := hG)) :
    cmux.parseRequestLine.spec (GF := GF) (hG := hG) := by
  intro line
  wp_start as #Hpkg
  ihave ⟨-, -, -, #Hstr⟩ := cmux.deps_init $$ Hpkg
  wp_auto
  wp_apply wp_Index $$ Hstr as %hl
  replace hl := hl (by simp)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len line with %Hl
  have h0 : sint.Z (W64 0) = 0 := rfl
  have hw : ∀ n : Nat, n < 2 ^ 63 → sint.Z (W64 n) = n := fun n h => by word
  have hwn : ∀ n : Nat, n < 2 ^ 63 → sint.nat (W64 n) = n := fun n h => by word
  have hadd : ∀ a b : Nat, W64 a + W64 b = W64 ((a + b : Nat) : Int) := fun a b => by word
  rcases cmux.index_space line with ⟨a, b, rfl, ha, hi⟩ | ⟨hno, hi⟩
  · have hla : (a ++ [W8 32] ++ b).length = a.length + 1 + b.length := by simp; omega
    rw [show ([32#8] : List w8) = [W8 32] from rfl, hi, hla, show W64 1 = W64 ((1 : Nat) : Int) from rfl, hadd]
    rw [hla] at hl
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 ((a.length + 1 : Nat) : Int)) ∧
      sint.Z (W64 ((a.length + 1 : Nat) : Int)) ≤ sint.Z (W64 ((a.length + 1 + b.length : Nat) : Int)) ∧
      sint.Z (W64 ((a.length + 1 + b.length : Nat) : Int)) ≤ ((a.length + 1 + b.length : Nat) : Int) by
        rw [hw _ (by omega), hw _ (by omega)]; omega))]
    rw [hwn _ (by omega), hwn _ (by omega),
      show List.drop (a.length + 1) (a ++ [W8 32] ++ b) = b by
        rw [show a.length + 1 = (a ++ [W8 32]).length by simp, List.drop_left],
      show List.take (a.length + 1 + b.length - (a.length + 1)) b = b from List.take_of_length_le (by omega)]
    wp_auto
    wp_apply wp_Index $$ Hstr as %-
    have hna : ¬ sint.Z (W64 (a.length : Int)) < sint.Z (W64 0) := by rw [hw _ (by omega)]; omega
    simp only [decide_eq_false hna]
    wp_auto
    rcases cmux.index_space b with ⟨a2, b2, rfl, ha2, hi2⟩ | ⟨hno, hi2⟩
    · have hlb : (a2 ++ [W8 32] ++ b2).length = a2.length + 1 + b2.length := by simp; omega
      rw [hlb] at hl
      rw [hi2]
      wp_if_destruct
      · exfalso; rw [hw _ (by omega)] at Hif; omega
      rw [hadd]
      have hm1 := cmux.string_mid [] a ([W8 32] ++ (a2 ++ [W8 32] ++ b2)) (a ++ [W8 32] ++ (a2 ++ [W8 32] ++ b2))
        (W64 0) (W64 (a.length : Int)) (by simp) rfl (by rw [hw _ (by omega)]; simp)
      have hm2 := cmux.string_mid (a ++ [W8 32]) a2 ([W8 32] ++ b2) (a ++ [W8 32] ++ (a2 ++ [W8 32] ++ b2))
        (W64 ((a.length + 1 : Nat) : Int)) (W64 ((a2.length + (a.length + 1) : Nat) : Int)) (by simp)
        (by rw [hw _ (by omega)]; simp) (by rw [hw _ (by omega)]; simp; omega)
      have hm3 := cmux.string_mid (a ++ [W8 32] ++ a2 ++ [W8 32]) b2 [] (a ++ [W8 32] ++ (a2 ++ [W8 32] ++ b2))
        (W64 ((a2.length + (a.length + 1) + 1 : Nat) : Int)) (W64 ((a ++ [W8 32] ++ (a2 ++ [W8 32] ++ b2)).length : Int)) (by simp)
        (by rw [hw _ (by omega)]; simp; omega) (by rw [hw _ Hl]; simp; omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm1.1),
        show List.take (sint.nat (W64 (a.length : Int)) - 0) (List.drop 0 (a ++ [W8 32] ++ (a2 ++ [W8 32] ++ b2))) = a from hm1.2]
      wp_auto
      simp only [hadd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm2.1), hm2.2]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len _ with %-
      try simp only [hadd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm3.1), hm3.2]
      wp_auto
      iapply HΦ
      ipureintro
      exact .inl ⟨rfl, by simp only [List.append_assoc], ha, ha2⟩
    · rw [hi2]
      wp_if_destruct
      · iapply HΦ
        ipureintro
        refine .inr ⟨rfl, rfl, rfl, rfl, ?_⟩
        rw [List.count_append, List.count_append, List.count_eq_zero.2 ha, List.count_eq_zero.2 hno]; decide
      · exact absurd (by decide) Hif
  · rw [show ([32#8] : List w8) = [W8 32] from rfl, hi, show W64 (-1) + W64 1 = W64 0 from rfl]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧
      sint.Z (W64 0) ≤ sint.Z (W64 (line.length : Int)) ∧ sint.Z (W64 (line.length : Int)) ≤ (line.length : Int) by
        rw [hw _ hl]; omega))]
    wp_auto
    wp_apply wp_Index $$ Hstr as %-
    iapply HΦ
    ipureintro
    refine .inr ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [List.count_eq_zero.2 hno]; decide

end proof

end EtcdGrove
end Perennial
