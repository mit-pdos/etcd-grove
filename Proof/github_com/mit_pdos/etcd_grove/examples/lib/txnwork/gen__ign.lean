/-
Lean-first (no Rocq counterpart).

The proof of `gen.ign`: a flag word below 4, and `val()` unless it ignores the value.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__ign
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__val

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

theorem gen.ign.wp_proof (wp_val : gen.val.spec (GF := GF) (hG := hG)) :
    gen.ign.spec (GF := GF) (hG := hG) := by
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
  ihave Hg : genOwn g (sint.Z v.budget') ns $$ [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, rfl⟩
    · iunfold pickSpec; iexact Hpick
  wp_apply wp_val $$ [$Hg] as %vl ⟨Hg, %Hvl⟩
  (try wp_auto)
  have hf : 0 ≤ sint.Z f ∧ sint.Z f < 4 := by constructor <;> word
  by_cases hc : f &&& W64 1 = W64 0
  · simp only [hc, decide_true, Bool.not_true]
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨hf.1, hf.2, ?_⟩
    simp only [hc, ne_eq, not_true_eq_false, ite_false]
    exact Hvl
  · simp only [hc, decide_false, Bool.not_false]
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    refine ⟨hf.1, hf.2, ?_⟩
    simp only [hc, ne_eq, not_false_eq_true, ite_true]

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
