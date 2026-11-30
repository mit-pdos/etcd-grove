/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.RemoteCheck`'s proof: it calls `remoteCheck`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.RemoteCheck
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.remoteCheck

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
variable [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

open github_com.hashicorp.raft.examples.hraftnet
open github_com.mit_pdos.etcd_grove.examples.lib.remote

set_option goose.wp.extras true

theorem RemoteCheck.wp_proof (wp_remoteCheck : remoteCheck.spec (GF := GF)) : RemoteCheck.spec (GF := GF) := by
  intro g γp v D ops hops1 hops2 hnc1 hnc2 hrb
  wp_start as Hpre
  wp_auto
  wp_apply (wp_remoteCheck g γp v D ops hops1 hops2 hnc1 hnc2 hrb) $$ [Hpre]
  · iframe Hpre
  try wp_auto
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
