/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.numsOk`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.numsOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.numOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.entriesOk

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

set_option maxHeartbeats 2000000 in
theorem numsOk.wp_proof (wp_numOk : numOk.spec (GF := GF)) (wp_entriesOk : entriesOk.spec (GF := GF)) :
    numsOk.spec (GF := GF) := by
  intro e ev
  wp_start as #He
  iunfold eventRO at He
  icases He with ⟨%g, #Hg, %Hrel, #Hes, #Hq⟩
  iunfold reqRO at Hq
  icases Hq with ⟨%Hqr, #Hqes⟩
  iStructNamed Hg
  iStructNamedPrefix Req "q"
  iStructNamedPrefix Value "v"
  iStructNamedPrefix Resp "r"
  iStructNamedPrefix Entry "n"
  simp only [eventRel, scalarRel, respRel, entryRel] at Hrel
  obtain ⟨-, -, -, -, h1, h2, -, h3, h4, h5, h6, h7, -, ⟨-, -, h8⟩, h9, h10, h11, -, -, -, -,
    ⟨-, -, -, -, h12⟩, h13, h14, ⟨h15, -, -⟩⟩ := Hrel
  obtain ⟨-, -, q1, q2, q3, q4, q5, q6, q7, q8⟩ := Hqr
  wp_auto
  all_goals (repeat (first | (wp_apply wp_numOk; try wp_auto) | (wp_apply wp_entriesOk g.Entries' ev.entries $$ [Hes]; (try iexact Hes); try wp_auto) | (wp_apply wp_entriesOk g.Req'.Entries' ev.req.entries $$ [Hqes]; (try iexact Hqes); try wp_auto) | wp_if_destruct | wp_auto))
  all_goals (iapply HΦ; ipureintro)
  all_goals (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff, Bool.false_eq_true, false_iff, true_iff]; unfold EtcdGrove.HraftCheck.Event.NumsOk EtcdGrove.HraftCheck.Req.NumsOk; simp_all)

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial
