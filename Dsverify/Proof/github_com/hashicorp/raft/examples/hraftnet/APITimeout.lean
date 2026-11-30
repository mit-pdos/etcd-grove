/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.APITimeout`'s proof: it calls `apiTimeout`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.APITimeout
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.apiTimeout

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

open github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

theorem APITimeout.wp_proof (wp_apiTimeout : apiTimeout.spec (GF := GF)) : APITimeout.spec (GF := GF) := by
  skip
  wp_start as -
  wp_auto
  wp_apply (wp_apiTimeout) as %d -
  try wp_auto
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
