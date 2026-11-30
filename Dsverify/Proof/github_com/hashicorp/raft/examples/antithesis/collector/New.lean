/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.New`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.New
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewChecker

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.collector

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

set_option goose.wp.extras true

theorem New.wp_proof (wp_NewChecker : NewChecker.spec (GF := GF) (hG := hG)) : New.spec (GF := GF) := by
  intro n cp cfg dump
  wp_start as ⟨#Hc, %Hb⟩
  obtain ⟨hcfg, hn⟩ := Hb
  ihave #Hck : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_apply (wp_slice_make2 (V := node) n) as %sl ⟨Hsl, -⟩
  · ipureintro; word
  try wp_auto
  wp_apply wp_NewChecker cp cfg $$ [Hc] as %c Hchk
  · iframe Hc; ipureintro; exact hcfg
  try wp_auto
  iStructNamed «$r0»
  ipersist mu
  ipersist nodes
  ipersist c
  ipersist dump
  imodintro
  iapply HΦ
  iexists ⟨«$v0_ptr», sl, c, dump⟩
  have hnodes : (CollState.init (uint.nat n) cfg).nodes.map nodeV = List.replicate (sint.nat n) (zero_val node) := by
    simp only [CollState.init, List.map_replicate]
    rw [show uint.nat n = sint.nat n by word]
    rfl
  iunfold collectorOwn
  rw [hnodes]
  dsimp only [CollState.init]
  isplitr
  · iunfold collectorRO
    isplitr
    · iexact mu
    isplitr
    · iexact nodes
    isplitr
    · iexact c
    iexact dump
  isplitr
  · ipureintro; rfl
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
