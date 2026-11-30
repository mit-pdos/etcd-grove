/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.ServerConns`'s proof: it calls `serverConns`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerConns
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.serverConns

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
variable [π : Net.NetProtoGS]

open github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

theorem ServerConns.wp_proof (wp_serverConns : serverConns.spec (GF := GF)) : ServerConns.spec (GF := GF) := by
  intro W v D
  wp_start as Hpre
  wp_auto
  wp_apply (wp_serverConns W v D) $$ [Hpre] as %sl Hsl
  · iframe Hpre
  try wp_auto
  iapply HΦ; iexact Hsl

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
