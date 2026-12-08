/-
Lean-first (no Rocq counterpart).

The proof of `gen.upTo`: `pick(n + 1)`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.gen__upTo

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

theorem gen.upTo.wp_proof : gen.upTo.spec (GF := GF) (hG := hG) := by
  intro g bud ns n
  wp_start as ⟨Hg, %Hn⟩
  iunfold genOwn at Hg
  icases Hg with ⟨%v, %nodes, Hv, %Hvs, #Hpick, Hs, Hc, Hns⟩
  obtain ⟨Hsz, Hbud⟩ := Hvs
  wp_auto
  iunfold pickSpec at Hpick
  wp_apply Hpick $$ [] as %r %Hr
  · ipureintro; word
  (try wp_auto)
  iapply HΦ
  isplitl [Hv Hs Hc Hns]
  · iunfold genOwn
    iexists v, nodes
    iframe
    isplitr
    · ipureintro; exact ⟨Hsz, Hbud⟩
    · first | iexact Hpick | (iunfold pickSpec; iexact Hpick)
  · ipureintro; constructor <;> word

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
