/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Fact.Equal`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Fact__Equal
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Fact.Equal.wp_proof (wp_EntriesEqual : EntriesEqual.spec (GF := GF) (hG := hG)) :
    Fact.Equal.spec (GF := GF) (hG := hG) := by
  intro ga a gb b
  wp_start as ⟨Ha, Hb⟩
  iunfold factRO at Ha Hb
  icases Ha with ⟨%ha, #Hae⟩
  icases Hb with ⟨%hb, #Hbe⟩
  have hiff := Fact_equal_iff ha hb
  wp_auto
  repeat' (wp_if_destruct <;> try wp_auto)
  -- every field equal: `EntriesEqual`
  · wp_apply wp_EntriesEqual $$ [Hae Hbe]
    · iframe Hae Hbe
    iintro -
    try wp_auto
    have he : a.equal b = entriesEqual a.entries b.entries := by
      cases h : entriesEqual a.entries b.entries
      · exact Bool.eq_false_iff.2 (fun h' => by have := (hiff.1 h').2.2.2.2.2.2.2.2.2.2; simp_all)
      · exact hiff.2 (by simp_all)
    rw [he]
    iapply HΦ; ipureintro; trivial
  -- a field differs: `false`
  all_goals
    rw [show a.equal b = false from Bool.eq_false_iff.2 (fun h' => by have := hiff.1 h'; simp_all)]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
