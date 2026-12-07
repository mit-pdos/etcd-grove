/-
Lean-first (no Rocq counterpart).

The proof of `holds`: `lookup`, the target's comparison, then the result asked (`resOk`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holds
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpStr
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInt
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem holds.wp_proof (wp_lookup : lookup.spec (GF := GF) (hG := hG))
    (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG)) (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG)) :
    holds.spec (GF := GF) (hG := hG) := by
  intro sl es dq c
  wp_start as ⟨Hs, %Hsort⟩
  wp_auto
  wp_apply wp_lookup sl es dq c.Key' $$ [$Hs] as %v %ok ⟨Hs, %Hlk⟩
  · ipureintro; exact Hsort
  have hr : lookupL es c.Key' = (v, ok) := Hlk.symm
  clear Hlk
  wp_if_destruct
  · cases ok
    · wp_auto
      rw [show holdsL es c = false by simp [holdsL, hr, Hif]]
      iapply HΦ
      iframe
    · wp_auto
      wp_apply wp_cmpStr
      rw [show holdsL es c = resOk c.Result' (cmpS v.Val' c.Val') by simp [holdsL, hr, Hif, resOk]]
      generalize cmpS v.Val' c.Val' = D
      unfold resOk
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; iframe
  · wp_if_destruct
    · wp_apply wp_cmpInt
      rw [show holdsL es c = resOk c.Result' (cmpW v.Ver' c.Num') by
        unfold holdsL; simp only [hr, *, false_and, and_false, ↓reduceIte, resOk, Bool.false_eq_true,
          (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
          (by decide : (W64 3 = W64 1) = False)]]
      generalize cmpW v.Ver' c.Num' = D
      unfold resOk
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      wp_if_destruct
      · rw [if_pos Hif]
        rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      rw [if_neg Hif]
      rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; iframe
    · wp_if_destruct
      · wp_apply wp_cmpInt
        rw [show holdsL es c = resOk c.Result' (cmpW v.Create' c.Num') by
          unfold holdsL; simp only [hr, *, false_and, and_false, ↓reduceIte, resOk, Bool.false_eq_true,
          (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
          (by decide : (W64 3 = W64 1) = False)]]
        generalize cmpW v.Create' c.Num' = D
        unfold resOk
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe
      · wp_apply wp_cmpInt
        rw [show holdsL es c = resOk c.Result' (cmpW v.Mod' c.Num') by
          unfold holdsL; simp only [hr, *, false_and, and_false, ↓reduceIte, resOk, Bool.false_eq_true,
          (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
          (by decide : (W64 3 = W64 1) = False)]]
        generalize cmpW v.Mod' c.Num' = D
        unfold resOk
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        wp_if_destruct
        · rw [if_pos Hif]
          rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
          iapply HΦ; iframe
        rw [if_neg Hif]
        rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
        iapply HΦ; iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
