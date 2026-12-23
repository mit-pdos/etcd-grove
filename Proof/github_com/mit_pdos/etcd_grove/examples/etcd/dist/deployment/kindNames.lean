/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/kindNames.lean`. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.kindNames

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem kindNames.wp_proof :
    etcd_dist.kindNames.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := GoString) kindNameList
  isplitr
  · -- the size first: `rfl` alone unfolds its nested `max` once per keyed element, twice each
    ipureintro; simp [go.arrayLiteralSize, kindNameList]; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_end

end proof

end etcd_dist
end EtcdGrove
end Perennial
