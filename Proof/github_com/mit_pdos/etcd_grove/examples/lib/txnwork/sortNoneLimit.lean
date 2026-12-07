/-
Lean-first (no Rocq counterpart).

The proof of `sortNoneLimit`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortNoneLimit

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

theorem sortNoneLimit.wp_proof : sortNoneLimit.spec (GF := GF) (hG := hG) := by
  intro o
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals (try simp only [show sint.Z (W64 0) = 0 from rfl] at *)
  all_goals
    simp only [sortNoneLimitL, *, _root_.decide_true, _root_.decide_false, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, ne_eq, not_false_eq_true, not_true_eq_false]
    iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
