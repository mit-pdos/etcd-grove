/-
Lean-first (no Rocq counterpart).

The proof of `kvEqual`: the key, then the value (`vrEqual`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.vrEqual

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

theorem kvEqual.wp_proof (wp_vrEqual : vrEqual.spec (GF := GF) (hG := hG)) :
    kvEqual.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  wp_if_destruct
  · wp_apply wp_vrEqual
    rw [show decide (a = b) = decide (a.R' = b.R') by
      apply decide_eq_decide.2; cases a; cases b; simp_all]
    iapply HΦ; itrivial
  · rw [decide_eq_false (fun h => Hif (by rw [h]))]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
