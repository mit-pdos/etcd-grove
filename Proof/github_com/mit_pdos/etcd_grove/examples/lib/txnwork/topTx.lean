/-
Lean-first (no Rocq counterpart).

The proof of `topTx`: the input's slices, place `-1`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx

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

theorem topTx.wp_proof : topTx.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as Hin
  wp_auto
  iapply HΦ
  iunfold inOwn at Hin
  icases Hin with ⟨%Hf, #Hc, #Ht, #He, -⟩
  iunfold txOwn
  simp only [topTxL]
  isplit; · iexact Hc
  isplit; · iexact Ht
  isplit; · iexact He
  ipureintro; exact ⟨rfl, Int.le_refl _⟩

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
