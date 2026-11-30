/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.AdminTarget`'s proof: it calls `adminTarget`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.AdminTarget
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.adminTarget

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
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

theorem AdminTarget.wp_proof (wp_adminTarget : adminTarget.spec (GF := GF)) : AdminTarget.spec (GF := GF) := by
  intro C K sl ps hEnc hDec
  wp_start as Hpre
  wp_auto
  wp_apply (wp_adminTarget C K sl ps hEnc hDec) $$ [Hpre] as %j %Hj
  · iframe Hpre
  try wp_auto
  iapply HΦ; ipureintro; exact Hj

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
