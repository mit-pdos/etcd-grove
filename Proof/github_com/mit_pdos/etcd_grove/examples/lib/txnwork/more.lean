/-
Lean-first (no Rocq counterpart).

The proof of `more`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.more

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

theorem more.wp_proof : more.spec (GF := GF) (hG := hG) := by
  intro o c
  wp_start
  wp_auto
  wp_if_destruct
  all_goals (simp only [show sint.Z (W64 0) = 0 from rfl] at *)
  · simp only [moreL, Hif, _root_.decide_true, Bool.true_and]; iapply HΦ; itrivial
  · simp only [moreL, Hif, _root_.decide_false, Bool.false_and]; iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
