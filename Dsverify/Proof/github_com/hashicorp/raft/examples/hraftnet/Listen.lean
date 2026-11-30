/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.Listen`'s proof: it calls `listen`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Listen
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.listen

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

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

theorem Listen.wp_proof (wp_listen : listen.spec (GF := GF)) : Listen.spec (GF := GF) := by
  intro a
  wp_start as Hpre
  wp_auto
  wp_apply (wp_listen a) $$ [Hpre] as %li Hli
  · iframe Hpre
  try wp_auto
  iapply HΦ; iexact Hli

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
