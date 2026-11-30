/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.BootConfiguration`'s proof: it calls `bootConfiguration`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.BootConfiguration
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.bootConfiguration

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft.examples.hraftnet

open github_com.hashicorp.raft

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

theorem BootConfiguration.wp_proof (wp_bootConfiguration : bootConfiguration.spec (GF := GF)) : BootConfiguration.spec (GF := GF) := by
  intro n0 hn0
  wp_start as -
  wp_auto
  wp_apply (wp_bootConfiguration n0 hn0) as %c Hc
  try wp_auto
  iapply HΦ; iexact Hc

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
