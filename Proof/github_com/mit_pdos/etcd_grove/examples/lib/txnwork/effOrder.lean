/-
Lean-first (no Rocq counterpart).

The proof of `effOrder`: its cases.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.effOrder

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

theorem effOrder.wp_proof : effOrder.spec (GF := GF) (hG := hG) := by
  intro o
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals (simp only [effOrderL, *, ↓reduceIte, if_false, if_true]; iapply HΦ; itrivial)

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
