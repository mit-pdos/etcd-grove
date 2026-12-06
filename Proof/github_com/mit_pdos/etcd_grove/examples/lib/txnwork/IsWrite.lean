/-
Lean-first (no Rocq counterpart).

The proof of `IsWrite`: `isWrite`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IsWrite
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.isWrite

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

theorem IsWrite.wp_proof (wp_isWrite : isWrite.spec (GF := GF) (hG := hG)) :
    IsWrite.spec (GF := GF) (hG := hG) := by
  intro x m
  wp_start as #Hin
  wp_auto
  wp_apply wp_isWrite x m $$ []
  · iexact Hin
  iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
