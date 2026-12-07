/-
Lean-first (no Rocq counterpart).

The proof of `Call`: the input's type assertion (an `Input`, `boxIn`), then `call`, its output boxed.
(Restated 2026-12-06, kvscw-tw18, with `call.spec`.)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.call

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem Call.wp_proof (wp_call : call.spec (GF := GF) (hG := hG)) :
    Call.spec (GF := GF) (hG := hG) := by
  intro cl api γ x m Q hAs hg
  wp_start as ⟨Hlt, #Hin, #Hkc, #Hsn, Hupd⟩
  wp_auto
  wp_apply wp_call cl api γ x m Q hAs hg $$ [$Hlt Hupd] as %y ⟨Hlt, Hy⟩
  · iframe Hupd; iframe #
  iapply HΦ
  iframe Hlt
  iexists y
  iframe Hy
  ipureintro; rfl

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
