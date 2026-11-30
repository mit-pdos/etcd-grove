/- Lean-first (no Rocq counterpart).

#68 H2b: `antithesis.Collector`'s proof: `Collect(d, nil)`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.Collector
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.Collect

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem Collector.wp_proof (wp_Collect : Collect.spec (GF := GF)) : Collector.spec (GF := GF) := by
  intro P W v D
  wp_start as Hpre
  wp_auto
  wp_apply (wp_Collect P W v D _ rfl) $$ [Hpre] as %hwf
  · iframe Hpre
  (try wp_auto)
  iapply HΦ; ipureintro; exact hwf

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
