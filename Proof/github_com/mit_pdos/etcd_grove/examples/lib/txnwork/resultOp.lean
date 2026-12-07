/-
Lean-first (no Rocq counterpart).

The proof of `resultOp`: its three tests.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.resultOp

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

theorem resultOp.wp_proof : resultOp.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    rw [show resultOpL (W64 1) = go!"!=" by unfold resultOpL; decide]
    iapply HΦ; ipureintro; trivial
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      rw [show resultOpL (W64 2) = go!">" by unfold resultOpL; decide]
      iapply HΦ; ipureintro; trivial
    · (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        rw [show resultOpL (W64 3) = go!"<" by unfold resultOpL; decide]
        iapply HΦ; ipureintro; trivial
      · (try wp_auto)
        rw [show resultOpL r = go!"=" by
          unfold resultOpL
          repeat' (rw [if_neg (by assumption)])]
        iapply HΦ; ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
