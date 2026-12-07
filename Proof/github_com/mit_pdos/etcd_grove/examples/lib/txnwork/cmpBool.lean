/-
Lean-first (no Rocq counterpart).

The proof of `cmpBool`: its two tests.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpBool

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

theorem cmpBool.wp_proof : cmpBool.spec (GF := GF) (hG := hG) := by
  intro a b
  cases a <;> cases b <;> simp only [cmpB, ordW, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] <;>
    wp_start <;> wp_auto <;> (repeat wp_if_destruct) <;> (try contradiction) <;> iapply HΦ <;> itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
