/-
Lean-first (no Rocq counterpart).

The proof of `gen.cmp`: its fields drawn in order.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__cmp
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__key
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__val
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__upTo
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__end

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

theorem gen.cmp.wp_proof (wp_key : gen.key.spec (GF := GF) (hG := hG))
    (wp_val : gen.val.spec (GF := GF) (hG := hG)) (wp_upTo : gen.upTo.spec (GF := GF) (hG := hG))
    (wp_end : gen.«end».spec (GF := GF) (hG := hG)) :
    gen.cmp.spec (GF := GF) (hG := hG) := by
  intro g bud ns
  wp_start as Hg
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  subst Hbud
  iunfold pickSpec at Hpick
  wp_auto
  wp_apply Hpick $$ [] as %a %Ha
  · ipureintro; decide
  (try wp_auto)
  wp_apply Hpick $$ [] as %b %Hb
  · ipureintro; decide
  (try wp_auto)
  ihave Hg : genOwn g (sint.Z v.budget') ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, rfl⟩
    · iunfold pickSpec; iexact Hpick
  wp_apply wp_key $$ [$Hg] as %k ⟨Hg, %Hk⟩
  wp_apply wp_val $$ [$Hg] as %vl ⟨Hg, %Hvl⟩
  iunfold genOwn at Hg
  icases Hg with ⟨%v2, %nodes2, Hv, %Hvs2, #Hpick2, Hs, Hc, Hns⟩
  obtain ⟨Hsz2, Hbud2⟩ := Hvs2
  (try wp_auto)
  simp only [Hsz2]
  ihave Hg : genOwn g (sint.Z v.budget') ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v2, nodes2
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz2, Hbud2⟩
    · iexact Hpick2
  wp_apply wp_upTo $$ [$Hg] as %nm ⟨Hg, %Hnm⟩
  · ipureintro; constructor <;> decide
  (try wp_auto)
  wp_apply wp_end $$ [$Hg] as %e ⟨Hg, %He⟩
  (try wp_auto)
  iapply HΦ
  iframe
  ipureintro
  simp at Ha Hb Hnm
  refine ⟨by word, by word, by word, by word, Hk, Hvl, by word, by word, He⟩
end proof

end etcd_txnlin
end EtcdGrove
end Perennial
