/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.raftConfig`'s proof: `DefaultConfig` with the run's options.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.raftConfig
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerID
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Rnd
public import Dsverify.Spec.github_com.hashicorp.raft.DefaultConfig

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace hraft_ant

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

set_option goose.wp.extras true

theorem raftConfig.wp_proof (wp_DefaultConfig : github_com.hashicorp.raft.DefaultConfig.spec (GF := GF))
    (wp_ServerID : hraftnet.ServerID.spec (GF := GF)) (wp_Rnd : hraftnet.Rnd.spec (GF := GF)) :
    raftConfig.spec (GF := GF) := by
  intro id tm preVote
  wp_start as %Htm
  ihave #Hr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  ihave #Hh : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  have hne : hraftnet.sidOf id ≠ [] := hraftnet.sidOf_ne_nil id
  unfold hraft_ant.timingOk at Htm
  wp_auto
  wp_apply wp_DefaultConfig as %cp Hcp
  wp_apply wp_ServerID
  try wp_auto
  unfold github_com.hashicorp.raft.examples.antithesis.NoSnapshotThreshold
  try wp_auto
  wp_apply (wp_Rnd (W64 2) (by decide)) as %m %Hm
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    unfold hraft_ant.raftCfgOk github_com.hashicorp.raft.cfgOk
    simp only [github_com.hashicorp.raft.defaultConfig]
    (repeat' apply And.intro) <;> first | rfl | exact hne | word
  · try wp_auto
    iapply HΦ
    iexists _
    iframe
    ipureintro
    unfold hraft_ant.raftCfgOk github_com.hashicorp.raft.cfgOk
    simp only [github_com.hashicorp.raft.defaultConfig]
    (repeat' apply And.intro) <;> first | rfl | exact hne | word

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
