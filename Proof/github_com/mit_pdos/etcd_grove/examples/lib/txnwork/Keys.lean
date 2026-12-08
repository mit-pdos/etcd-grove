/-
Lean-first (no Rocq counterpart).

The proof of `Keys`: `workloadKeys()`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Keys
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.workloadKeys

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

theorem Keys.wp_proof (wp_workloadKeys : workloadKeys.spec (GF := GF) (hG := hG)) :
    Keys.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_workloadKeys as %sl ⟨Hs, Hc⟩
  iapply HΦ
  isplitl [Hs]
  · iexact Hs
  · iexact Hc

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
