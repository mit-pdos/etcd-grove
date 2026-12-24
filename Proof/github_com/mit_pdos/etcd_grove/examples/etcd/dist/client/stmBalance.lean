/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

The proof of `stmBalance`: `strconv.Atoi`'s answer is `parseInt`'s.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmBalance
public import Perennial.Spec.strconv.Atoi
public import Perennial.Spec.errors.New

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode internal.strconv
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `Atoi`'s answer is an `int`. -/
theorem parseIntOf_ok_range {neg : Bool} {t : GoString} {n : Int} (h : parseIntOf neg t 10 0 = .ok n) :
    -2 ^ 63 ≤ n ∧ n < 2 ^ 63 := by
  have h0 : effBitSize 0 = 64 := rfl
  unfold parseIntOf at h
  simp only [h0] at h
  cases hu : parseUint t 10 0 with
  | errSyntax => rw [hu] at h; cases h
  | ok u =>
    rw [hu] at h
    cases neg <;> simp at h <;> split at h <;> cases h <;> omega
  | errRange =>
    rw [hu] at h
    cases neg <;> simp at h

theorem parseInt_ok_range {s : GoString} {n : Int} (h : parseInt s 10 0 = .ok n) : -2 ^ 63 ≤ n ∧ n < 2 ^ 63 := by
  unfold parseInt at h
  split at h
  · cases h
  · split at h
    · exact parseIntOf_ok_range h
    · split at h <;> exact parseIntOf_ok_range h

theorem stmBalance.wp_proof (wp_Atoi : _root_.Perennial.strconv.Atoi.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    stmBalance.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  wp_auto
  by_cases hv : v = []
  · subst hv
    simp only [_root_.decide_true]
    wp_auto
    iapply HΦ
    ipureintro
    exact Or.inl ⟨rfl, 100, by simp [stmBal], rfl⟩
  simp only [hv, _root_.decide_false]
  wp_auto
  wp_apply wp_Atoi as %x %err H
  cases hp : parseInt v 10 0 with
  | ok n =>
    have hr := parseInt_ok_range hp
    simp only
    icases H with %H
    obtain ⟨rfl, rfl⟩ := H
    have hs : sint.Z (W64 n) = n := by word
    wp_auto
    have hb : stmBal v = if 0 ≤ n ∧ n ≤ 400 then some n else none := by
      unfold stmBal; rw [ite_eq_right hv, hp]
    wp_if_destruct
    · have hn : stmBal v = none := by rw [hb, ite_eq_right (by have := Hif; word)]
      wp_apply wp_New as %e -
      iapply HΦ
      ipureintro
      exact Or.inr ⟨by simp, hn⟩
    · wp_if_destruct
      · rename_i h2
        have hn : stmBal v = none := by rw [hb, ite_eq_right (by have := h2; word)]
        wp_apply wp_New as %e -
        iapply HΦ
        ipureintro
        exact Or.inr ⟨by simp, hn⟩
      · rename_i h1 h2
        have hn : stmBal v = some n := by rw [hb, ite_eq_left (by have := h1; have := h2; word)]
        iapply HΦ
        ipureintro
        exact Or.inl ⟨rfl, n, hn, rfl⟩
  | errSyntax =>
    simp only
    icases H with ⟨-, H⟩
    iunfold strconv.numErrorOf at H
    icases H with ⟨%l, %e, %He, -⟩
    subst He
    wp_auto
    iapply HΦ
    ipureintro
    exact Or.inr ⟨by simp [interface.mkOk], by unfold stmBal; rw [ite_eq_right hv, hp]⟩
  | errRange n =>
    simp only
    icases H with ⟨-, H⟩
    iunfold strconv.numErrorOf at H
    icases H with ⟨%l, %e, %He, -⟩
    subst He
    wp_auto
    iapply HΦ
    ipureintro
    exact Or.inr ⟨by simp [interface.mkOk], by unfold stmBal; rw [ite_eq_right hv, hp]⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
