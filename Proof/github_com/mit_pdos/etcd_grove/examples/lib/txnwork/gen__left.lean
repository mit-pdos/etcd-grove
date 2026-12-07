/-
Lean-first (no Rocq counterpart).

The proof of `gen.left`: two comparisons.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__left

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

theorem gen.left.wp_proof : gen.left.spec (GF := GF) (hG := hG) := by
  intro g bud ns x y
  wp_start as Hg
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  subst Hbud
  wp_auto
  wp_if_destruct
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals
    iapply HΦ
    isplitl [Hv Hs Hc Hns]
    · iunfold genOwn
      iexists v, nodes
      iframe
      isplitr
      · ipureintro; exact ⟨Hsz, rfl⟩
      · iexact Hpick
    · ipureintro; omega

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
