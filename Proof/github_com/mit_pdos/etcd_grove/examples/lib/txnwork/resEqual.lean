/-
Lean-first (no Rocq counterpart).

The proof of `resEqual`: by the kinds.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.resEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeMatch

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem resEqual.wp_proof (wp_rangeMatch : rangeMatch.spec (GF := GF) (hG := hG)) :
    resEqual.spec (GF := GF) (hG := hG) := by
  intro op a b am bm
  wp_start as ⟨#Ha, #Hb⟩
  iunfold tresOwn at Ha Hb
  icases Ha with ⟨%Ha, #Hak⟩
  icases Hb with ⟨%Hb, #Hbk⟩
  obtain ⟨Ha1, Ha2, Ha3, Ha4, Ha5⟩ := Ha
  obtain ⟨Hb1, Hb2, Hb3, Hb4, Hb5⟩ := Hb
  wp_auto
  wp_if_destruct
  rotate_left
  · rw [show resEqualL op am bm = false by
      unfold resEqualL; rw [if_pos (by rw [← Ha1, ← Hb1]; exact Hif)]]
    iapply HΦ; itrivial
  have Hk := Hif
  clear Hif
  have hK : ¬ am.kind ≠ bm.kind := by rw [← Ha1, ← Hb1]; exact fun h => h Hk
  wp_if_destruct
  · have hA : am.kind = W64 2 := by rw [← Ha1]; exact Hif
    rw [show resEqualL op am bm = decide (a.N' = b.N') by
      unfold resEqualL; rw [if_neg hK, if_pos hA, ← Ha2, ← Hb2]]
    iapply HΦ; itrivial
  have hA2 : ¬ am.kind = W64 2 := by rw [← Ha1]; exact Hif
  clear Hif
  wp_if_destruct
  · have hA : am.kind = W64 0 := by rw [← Ha1]; exact Hif
    wp_apply wp_rangeMatch op.Opt' a.KVs' b.KVs' am.kvs bm.kvs DFrac.discard DFrac.discard $$ [] as -
    · isplit
      · iexact Hak
      · iexact Hbk
    rw [show resEqualL op am bm = rangeMatchL op.Opt' am.kvs a.Count' a.More' bm.kvs b.Count' b.More' by
      unfold resEqualL; rw [if_neg hK, if_neg hA2, if_pos hA, ← Ha4, ← Hb4, ← Ha5, ← Hb5]]
    iapply HΦ; itrivial
  have hA0 : ¬ am.kind = W64 0 := by rw [← Ha1]; exact Hif
  clear Hif
  wp_if_destruct
  · have hA : am.kind = W64 3 := by rw [← Ha1]; exact Hif
    rw [show resEqualL op am bm = decide (a.Ok' = b.Ok') by
      unfold resEqualL; rw [if_neg hK, if_neg hA2, if_neg hA0, if_pos hA, ← Ha3, ← Hb3]]
    iapply HΦ; itrivial
  · have hA : ¬ am.kind = W64 3 := by rw [← Ha1]; exact Hif
    rw [show resEqualL op am bm = true by
      unfold resEqualL; rw [if_neg hK, if_neg hA2, if_neg hA0, if_neg hA]]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
