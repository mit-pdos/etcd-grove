/-
Lean-first (no Rocq counterpart).

The proof of `gen.end`: the key alone, from the key on, or `key()`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__end
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__key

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

theorem gen.«end».wp_proof (wp_key : gen.key.spec (GF := GF) (hG := hG)) :
    gen.«end».spec (GF := GF) (hG := hG) := by
  intro g bud ns
  wp_start as Hg
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  subst Hbud
  iunfold pickSpec at Hpick
  wp_auto
  wp_apply Hpick $$ [] as %f %Hf
  · ipureintro; decide
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ
    isplitl [Hv Hs Hc Hns]
    · iunfold genOwn
      iexists v, nodes
      iframe
      isplitr
      · ipureintro; exact ⟨Hsz, rfl⟩
      · iunfold pickSpec; iexact Hpick
    · ipureintro; exact Or.inl rfl
  (try wp_auto)
  wp_if_destruct
  · simp only [FromKey]
    (try wp_auto)
    iapply HΦ
    isplitl [Hv Hs Hc Hns]
    · iunfold genOwn
      iexists v, nodes
      iframe
      isplitr
      · ipureintro; exact ⟨Hsz, rfl⟩
      · iunfold pickSpec; iexact Hpick
    · ipureintro; exact Or.inr (Or.inl rfl)
  (try wp_auto)
  ihave Hg : genOwn g (sint.Z v.budget') ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, rfl⟩
    · iunfold pickSpec; iexact Hpick
  wp_apply wp_key $$ [$Hg] as %k ⟨Hg, %Hk⟩
  iapply HΦ
  iframe
  ipureintro; exact Or.inr (Or.inr Hk)
end proof

end etcd_txnlin
end EtcdGrove
end Perennial
