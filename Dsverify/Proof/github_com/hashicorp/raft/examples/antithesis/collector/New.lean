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

theorem New.wp_proof (wp_NewChecker : NewChecker.spec (GF := GF) (hG := hG)) (init0_within : Init0Within) :
    New.spec (GF := GF) := by
  intro P n cp cfg dump
  wp_start as ⟨#Hc, HG, %Hb⟩
  obtain ⟨hcfg, hn, hdump⟩ := Hb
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
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  ipersist mu
  ipersist nodes
  ipersist c
  ipersist dump
  have hnodes : (CollState.init (uint.nat n) cfg).nodes.map nodeV = List.replicate (sint.nat n) (zero_val node) := by
    simp only [CollState.init, List.map_replicate]
    rw [show uint.nat n = sint.nat n by word]
    rfl
  ihave Hinv : collLockInv P «$r0_ptr» ⟨«$v0_ptr», sl, c, dump⟩ $$ [k weight full Hsl Hchk HG]
  · iunfold collLockInv
    iexists CollState.init (uint.nat n) cfg
    iunfold collectorOwn
    rw [hnodes]
    dsimp only [CollState.init]
    iframe
    ipureintro
    exact ⟨rfl, by simpa using init0_within cfg hcfg, by decide⟩
  imod sync.init_Mutex (collLockInv P «$r0_ptr» ⟨«$v0_ptr», sl, c, dump⟩) ⊤ «$v0_ptr» $$ «$v0» [Hinv] with #Hlk
  · inext; iexact Hinv
  imodintro
  iapply HΦ
  isplitr; rotate_left
  · ipureintro; exact Hnn
  iunfold isCollector
  iexists ⟨«$v0_ptr», sl, c, dump⟩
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
  · ipureintro; exact hdump
  iexact Hlk

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
