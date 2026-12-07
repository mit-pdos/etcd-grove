/-
Lean-first (no Rocq counterpart).

The proof of `gen.val`: `valName` of a number below `Vals`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__val
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.valName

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

theorem gen.val.wp_proof (wp_valName : valName.spec (GF := GF) (hG := hG)) :
    gen.val.spec (GF := GF) (hG := hG) := by
  intro g bud ns
  wp_start as Hg
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  subst Hbud
  iunfold pickSpec at Hpick
  wp_auto
  simp only [Hsz]
  wp_apply Hpick $$ [] as %r %Hr
  · ipureintro; decide
  wp_apply wp_valName
  iapply HΦ
  isplitl [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, rfl⟩
    · iunfold pickSpec; iexact Hpick
  · ipureintro
    exact List.mem_map.2 ⟨uint.nat r, List.mem_range.2 (by simp at Hr; word), rfl⟩
end proof

end etcd_txnlin
end EtcdGrove
end Perennial
