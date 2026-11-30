/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.CheckConfig`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.CheckConfig
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.ServerNames
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewConfig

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

theorem CheckConfig.wp_proof (wp_ServerNames : ServerNames.spec (GF := GF))
    (wp_NewConfig : NewConfig.spec (GF := GF) (hG := hG)) : CheckConfig.spec (GF := GF) := by
  intro v D
  wp_start as ⟨#Hr, %Hwf⟩
  ihave #Hr0 := Hr
  iunfold hraft_ant.deployRepr at Hr0
  icases Hr0 with ⟨-, %Hc⟩
  ihave #Hck : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply wp_ServerNames v D $$ [Hr] as %sl Hsl
  · iexact Hr
  imod ownSlice_persist $$ Hsl with #Hsl
  try wp_auto
  have hlen : ((hraft_ant.serverNames D).length : Int) + 1 < 2 ^ 63 := by
    have h1 : (hraft_ant.serverNames D).length = D.kit.ns := by simp [hraft_ant.serverNames]
    have h2 := Hwf.1.ns_le
    have h3 : hraft_dist.maxServers = 255 := rfl
    omega
  wp_apply wp_NewConfig sl (hraft_ant.serverNames D) [] v.PreVote' true $$ [Hsl] as %p #Hp
  · iunfold strsRO
    iframe Hsl
    ipureintro; exact hlen
  rw [Hc.2]
  imodintro
  iapply HΦ
  have hb := hraft_ant.checkCfg_bounded D Hwf
  unfold hraft_ant.checkCfg at hb ⊢
  iframe Hp
  ipureintro; exact hb

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
