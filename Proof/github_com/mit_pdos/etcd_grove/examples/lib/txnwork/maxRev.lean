/-
Lean-first (no Rocq counterpart).

The proof of `maxRev`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.maxRev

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

theorem maxRev.wp_proof : maxRev.spec (GF := GF) (hG := hG) := by
  intro y
  wp_start
  wp_auto
  wp_if_destruct
  · rw [show maxRevL y.Fail' y.Rev' = y.Rev' by simp [maxRevL, Hif]]
    iapply HΦ
    itrivial
  · rw [show maxRevL y.Fail' y.Rev' = W64 9223372036854775807 from if_pos Hif]
    iapply HΦ
    itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
