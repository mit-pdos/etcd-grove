/-
Lean-first (no Rocq counterpart).

The proof of `prevOpts`: `WithPrevKV()` appended when `prev`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOpts
public import Spec.go_etcd_io.etcd.client.v3.WithPrevKV

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

theorem prevOpts.wp_proof (wp_WithPrevKV : EtcdGrove.WithPrevKV.spec (GF := GF) (hG := hG)) :
    prevOpts.spec (GF := GF) (hG := hG) := by
  intro sl gs prev
  wp_start as Ho
  wp_auto
  cases prev
  · wp_auto
    iapply HΦ
    simp only [prevOptsM, Bool.false_eq_true, ↓reduceIte]
    iexact Ho
  · wp_auto
    wp_apply wp_WithPrevKV as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    iapply HΦ
    simp only [prevOptsM, ↓reduceIte]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
