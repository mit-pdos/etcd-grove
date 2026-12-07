/-
Lean-first (no Rocq counterpart).

The proof of `clampTTL`: two comparisons.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem clampTTL.wp_proof : clampTTL.spec (GF := GF) (hG := hG) := by
  intro m
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    word
  wp_if_destruct
  · iapply HΦ
    ipureintro
    word
  iapply HΦ
  ipureintro
  word

end proof

end leasetiming
end EtcdGrove
end Perennial
