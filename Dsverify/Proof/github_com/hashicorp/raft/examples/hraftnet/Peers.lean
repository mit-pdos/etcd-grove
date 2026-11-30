/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.Peers`'s proof: it calls `peers`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Peers
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.peers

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

theorem Peers.wp_proof (wp_peers : peers.spec (GF := GF)) : Peers.spec (GF := GF) := by
  intro v D
  wp_start as Hpre
  wp_auto
  wp_apply (wp_peers v D) $$ [Hpre] as %m Hm
  · iframe Hpre
  try wp_auto
  iapply HΦ; iexact Hm

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
