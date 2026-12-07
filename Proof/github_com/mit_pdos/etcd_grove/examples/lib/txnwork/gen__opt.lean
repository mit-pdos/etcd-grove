/-
Lean-first (no Rocq counterpart).

The proof of `gen.opt`: drawn again while `sortNoneLimit`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__opt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__upTo
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.sortNoneLimit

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

theorem gen.opt.wp_proof (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG))
    (wp_sortNoneLimit : sortNoneLimit.spec (GF := GF) (hG := hG)) :
    gen.opt.spec (GF := GF) (hG := hG) := by
  intro g bud ns
  wp_start as Hg
  wp_auto
  wp_for Hg
  · icases Hg with ⟨Hv, %Hvs1, #Hpick1, Hs, Hc, Hns⟩
    obtain ⟨Hsz1, Hbud1⟩ := Hvs1
    iunfold pickSpec at Hpick1
    (try wp_auto)
    wp_apply Hpick1 $$ [] as %t %Ht
    · ipureintro; decide
    (try wp_auto)
    wp_apply Hpick1 $$ [] as %od %Hod
    · ipureintro; decide
    (try wp_auto)
    simp only [Hsz1]
    ihave Hg : genOwn g bud ns $$ [Hv Hs Hc Hns]
    · iunfold genOwn
      iexists v, nodes
      iframe
      isplitr
      · ipureintro; exact ⟨Hsz1, Hbud1⟩
      · iunfold pickSpec; iexact Hpick1
    wp_apply wp_upTo $$ [$Hg] as %lim ⟨Hg, %Hlim⟩
    · ipureintro; constructor <;> decide
    (try iunfold genOwn at Hg)
    icases Hg with ⟨%v2, %nodes2, Hv, %Hvs2, #Hpick2, Hs, Hc, Hns⟩
    obtain ⟨Hsz2, Hbud2⟩ := Hvs2
    iunfold pickSpec at Hpick2
    (try wp_auto)
    wp_apply Hpick2 $$ [] as %ko %Hko
    · ipureintro; decide
    (try wp_auto)
    ihave Hg : genOwn g bud ns $$ [Hv Hs Hc Hns]
    · iunfold genOwn
      iexists v2, nodes2
      iframe
      isplitr
      · ipureintro; exact ⟨Hsz2, Hbud2⟩
      · iunfold pickSpec; iexact Hpick2
    wp_apply wp_sortNoneLimit
    cases Hsn : sortNoneLimitL
      { Target' := t, Order' := od, Limit' := lim, KeysOnly' := decide (ko = W64 1) }
    · (try wp_auto)
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      simp only [optOkG]
      simp at Ht Hod Hlim
      refine ⟨by word, by word, by word, by word, by word, by word, Hsn⟩
    · (try wp_auto)
      wp_for_post
      iframe
end proof

end etcd_txnlin
end EtcdGrove
end Perennial
