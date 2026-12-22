/-
Lean-first (no Rocq counterpart).

The proof of `holdsVR`: the target's comparison (a lease's `0` against the number), then the result asked
(`resOk`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.holdsVR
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

theorem holdsVR.wp_proof (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG))
    (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG)) :
    holdsVR.spec (GF := GF) (hG := hG) := by
  intro r c
  wp_start
  wp_auto
  wp_if_destruct
  · wp_apply wp_cmpStr
    rw [show holdsVRL r c = resOk c.Result' (cmpS r.Val' c.Val') by
      unfold holdsVRL resOk; simp only [*, ↓reduceIte, (by decide : (W64 4 = W64 0) = False),
        (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
        (by decide : (W64 1 = W64 4) = False), (by decide : (W64 3 = W64 4) = False),
        (by decide : (W64 3 = W64 1) = False)]]
    generalize hD : (cmpS r.Val' c.Val' : Ordering) = D
    unfold resOk
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show holdsVRL r c = resOk c.Result' (cmpW (W64 0) c.Num') by
      unfold holdsVRL resOk; simp only [*, ↓reduceIte, (by decide : (W64 4 = W64 0) = False),
        (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
        (by decide : (W64 1 = W64 4) = False), (by decide : (W64 3 = W64 4) = False),
        (by decide : (W64 3 = W64 1) = False)]]
    generalize hD : (cmpW (W64 0) c.Num' : Ordering) = D
    unfold resOk
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show holdsVRL r c = resOk c.Result' (cmpW r.Ver' c.Num') by
      unfold holdsVRL resOk; simp only [*, ↓reduceIte, (by decide : (W64 4 = W64 0) = False),
        (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
        (by decide : (W64 1 = W64 4) = False), (by decide : (W64 3 = W64 4) = False),
        (by decide : (W64 3 = W64 1) = False)]]
    generalize hD : (cmpW r.Ver' c.Num' : Ordering) = D
    unfold resOk
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show holdsVRL r c = resOk c.Result' (cmpW r.Create' c.Num') by
      unfold holdsVRL resOk; simp only [*, ↓reduceIte, (by decide : (W64 4 = W64 0) = False),
        (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
        (by decide : (W64 1 = W64 4) = False), (by decide : (W64 3 = W64 4) = False),
        (by decide : (W64 3 = W64 1) = False)]]
    generalize hD : (cmpW r.Create' c.Num' : Ordering) = D
    unfold resOk
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    wp_if_destruct
    · rw [if_pos Hif]
      rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
      iapply HΦ; itrivial
    rw [if_neg Hif]
    rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  wp_apply wp_cmpInt
  rw [show holdsVRL r c = resOk c.Result' (cmpW r.Mod' c.Num') by
    unfold holdsVRL resOk; simp only [*, ↓reduceIte, (by decide : (W64 4 = W64 0) = False),
      (by decide : (W64 1 = W64 0) = False), (by decide : (W64 3 = W64 0) = False),
      (by decide : (W64 1 = W64 4) = False), (by decide : (W64 3 = W64 4) = False),
      (by decide : (W64 3 = W64 1) = False)]]
  generalize hD : (cmpW r.Mod' c.Num' : Ordering) = D
  unfold resOk
  wp_if_destruct
  · rw [if_pos Hif]
    rw [show decide (D ≠ .eq) = !decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  rw [if_neg Hif]
  wp_if_destruct
  · rw [if_pos Hif]
    rw [show decide (D = .gt) = decide (sint.Z (W64 0) < sint.Z (ordW D)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  rw [if_neg Hif]
  wp_if_destruct
  · rw [if_pos Hif]
    rw [show decide (D = .lt) = decide (sint.Z (ordW D) < sint.Z (W64 0)) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
    iapply HΦ; itrivial
  rw [if_neg Hif]
  rw [show decide (D = .eq) = decide (ordW D = W64 0) by (cases D <;> first | rfl | decide | (simp [ordW]; done) | (simp [ordW]; decide))]
  iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
