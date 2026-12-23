/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaNames.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNames
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem aaNames.wp_proof : aaNames.spec (GF := GF) (hG := hG) := by
  intro sl got always extra more dq
  wp_start as Hsl
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  cases more <;> (try wp_auto)
  · by_cases hl : sl.len = W64 1
    · obtain ⟨x, rfl⟩ : ∃ x, got = [x] := List.length_eq_one_iff.1 (by rw [Hlen.1, hl]; decide)
      simp only [hl, _root_.decide_true]
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
      wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ x (by decide) $$ [Hsl] as Hsl
      · iframe Hsl; ipureintro; rfl
      (try wp_auto)
      iapply HΦ
      iframe Hsl
      ipureintro
      simp
    · have hne : ∀ l : List GoString, l.length = 1 → got ≠ l := fun l hll h => hl (by
        have h1 := Hlen.1; rw [h, hll] at h1; word)
      simp only [hl, _root_.decide_false]
      (try wp_auto)
      iapply HΦ
      iframe Hsl
      ipureintro
      simp [hne [always] rfl]
  · by_cases hl : sl.len = W64 2
    · obtain ⟨x, y, rfl⟩ : ∃ x y, got = [x, y] := by
        have h2 : got.length = 2 := by rw [Hlen.1, hl]; decide
        match got, h2 with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      simp only [hl, _root_.decide_true]
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
      wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ x (by decide) $$ [Hsl] as Hsl
      · iframe Hsl; ipureintro; rfl
      (try wp_auto)
      by_cases h1 : x = always
      · simp only [_root_.decide_eq_true h1]
        (try wp_auto)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len by rw [hl]; decide))]
        wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ _ y (by decide) $$ [Hsl] as Hsl
        · iframe Hsl; ipureintro; rfl
        (try wp_auto)
        by_cases h2 : y = extra
        · simp only [_root_.decide_eq_true h2]
          (try wp_auto)
          iapply HΦ
          iframe Hsl
          ipureintro
          grind
        · simp only [_root_.decide_eq_false h2]
          (try wp_auto)
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
          wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ x (by decide) $$ [Hsl] as Hsl
          · iframe Hsl; ipureintro; rfl
          (try wp_auto)
          by_cases h3 : x = extra
          · simp only [_root_.decide_eq_true h3]
            (try wp_auto)
            rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len by rw [hl]; decide))]
            wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ _ y (by decide) $$ [Hsl] as Hsl
            · iframe Hsl; ipureintro; rfl
            (try wp_auto)
            iapply HΦ
            iframe Hsl
            ipureintro
            grind
          · simp only [_root_.decide_eq_false h3]
            (try wp_auto)
            iapply HΦ
            iframe Hsl
            ipureintro
            grind
      · simp only [_root_.decide_eq_false h1]
        (try wp_auto)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ x (by decide) $$ [Hsl] as Hsl
        · iframe Hsl; ipureintro; rfl
        (try wp_auto)
        by_cases h3 : x = extra
        · simp only [_root_.decide_eq_true h3]
          (try wp_auto)
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len by rw [hl]; decide))]
          wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ _ y (by decide) $$ [Hsl] as Hsl
          · iframe Hsl; ipureintro; rfl
          (try wp_auto)
          iapply HΦ
          iframe Hsl
          ipureintro
          grind
        · simp only [_root_.decide_eq_false h3]
          (try wp_auto)
          iapply HΦ
          iframe Hsl
          ipureintro
          grind
    · have hne : ∀ l : List GoString, l.length = 2 → got ≠ l := fun l hll h => hl (by
        have h1 := Hlen.1; rw [h, hll] at h1; word)
      simp only [hl, _root_.decide_false]
      (try wp_auto)
      iapply HΦ
      iframe Hsl
      ipureintro
      simp [hne [always, extra] rfl, hne [extra, always] rfl]

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
