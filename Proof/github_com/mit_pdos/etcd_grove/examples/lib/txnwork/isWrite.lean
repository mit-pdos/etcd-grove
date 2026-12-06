/-
Lean-first (no Rocq counterpart).

The proof of `isWrite`: by the kind; a transaction's through `txWrites` of its top level.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.isWrite
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txWrites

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

theorem isWrite.wp_proof (wp_topTx : topTx.spec (GF := GF) (hG := hG))
    (wp_txWrites : txWrites.spec (GF := GF) (hG := hG)) :
    isWrite.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as #Hin
  ihave %Hk := (show inOwn x m ⊢ ⌜x.Kind' = m.kind⌝ from by
    iintro H; iunfold inOwn at H; icases H with ⟨%Hp, -⟩; ipureintro; exact Hp.1) $$ Hin
  wp_auto
  wp_if_destruct
  · rw [show isWriteL m = true by unfold isWriteL; rw [← Hk]; simp [Hif]]
    iapply HΦ; itrivial
  have H1 := Hif
  clear Hif
  wp_if_destruct
  · rw [show isWriteL m = true by unfold isWriteL; rw [← Hk]; simp [Hif]]
    iapply HΦ; itrivial
  have H2 := Hif
  clear Hif
  wp_if_destruct
  · wp_apply wp_topTx x m $$ [] as %t #Ht
    · iexact Hin
    wp_apply wp_txWrites x m t (topTxL m) $$ []
    · isplit
      · iexact Hin
      · iexact Ht
    rw [show isWriteL m = txWritesL m (topTxL m) by
      unfold isWriteL; rw [← Hk]; simp only [decide_eq_false H1, decide_eq_false H2, Bool.false_or]
      simp [Hif]]
    iapply HΦ; itrivial
  · rw [show isWriteL m = false by
      unfold isWriteL; rw [← Hk]; simp only [decide_eq_false H1, decide_eq_false H2, decide_eq_false Hif,
        Bool.false_or, Bool.false_and]]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
