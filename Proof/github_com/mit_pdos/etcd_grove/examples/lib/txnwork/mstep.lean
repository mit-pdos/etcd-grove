/-
Lean-first (no Rocq counterpart).

The proof of `mstep`: `mrun`'s store and output.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mstep
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mrun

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

theorem mstep.wp_proof (wp_mrun : mrun.spec (GF := GF) (hG := hG)) :
    mstep.spec (GF := GF) (hG := hG) := by
  intro x m s g
  wp_start as ⟨#Hin, %Hw, #Hs, %Hg⟩
  wp_auto
  wp_apply wp_mrun x m s g $$ [] as %s' %o %ops ⟨#Hs', #Ho, -⟩
  · isplit
    · iexact Hin
    · isplit
      · ipureintro; exact Hw
      · isplit
        · iexact Hs
        · ipureintro; exact Hg
  unfold mstepL
  iapply HΦ
  isplit
  · iexact Hs'
  · iexact Ho

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
