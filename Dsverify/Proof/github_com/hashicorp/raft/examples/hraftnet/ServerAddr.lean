/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.ServerAddr`'s proof: it calls `serverAddr`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerAddr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.serverAddr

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

theorem ServerAddr.wp_proof (wp_serverAddr : serverAddr.spec (GF := GF)) : ServerAddr.spec (GF := GF) := by
  intro s
  wp_start as -
  wp_auto
  wp_apply (wp_serverAddr s)
  try wp_auto
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
