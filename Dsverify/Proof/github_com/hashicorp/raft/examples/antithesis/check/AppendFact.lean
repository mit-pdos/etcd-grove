/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `AppendFact`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.AppendFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__entries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__commit
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem AppendFact.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_pli : Req.prevLogIndex.spec (GF := GF) (hG := hG))
    (wp_plt : Req.prevLogTerm.spec (GF := GF) (hG := hG))
    (wp_es : Req.entries.spec (GF := GF) (hG := hG))
    (wp_c : Req.commit.spec (GF := GF) (hG := hG)) :
    AppendFact.spec (GF := GF) (hG := hG) := by
  intro src dst rp r f
  wp_start as ⟨#Hr, %Hf⟩
  unfold appendFact at Hf
  cases h1 : r.term_ with
  | error _ => rw [h1] at Hf; cases Hf
  | ok t =>
  cases h2 : r.prevLogIndex_ with
  | error _ => rw [h1, h2] at Hf; cases Hf
  | ok pli =>
  cases h3 : r.prevLogTerm_ with
  | error _ => rw [h1, h2, h3] at Hf; cases Hf
  | ok plt =>
  cases h4 : r.entries_ with
  | error _ => rw [h1, h2, h3, h4] at Hf; cases Hf
  | ok es =>
  cases h5 : r.commit_ with
  | error _ => rw [h1, h2, h3, h4, h5] at Hf; cases Hf
  | ok c =>
  rw [h1, h2, h3, h4, h5] at Hf
  cases Hf
  wp_auto
  wp_apply wp_term rp r t $$ [Hr] as %ut %Hut
  · iframe Hr; ipureintro; exact h1
  wp_apply wp_pli rp r pli $$ [Hr] as %ui %Hui
  · iframe Hr; ipureintro; exact h2
  wp_apply wp_plt rp r plt $$ [Hr] as %ul %Hul
  · iframe Hr; ipureintro; exact h3
  wp_apply wp_es rp r es $$ [Hr] as %el #Hel
  · iframe Hr; ipureintro; exact h4
  wp_apply wp_c rp r c $$ [Hr] as %uc %Huc
  · iframe Hr; ipureintro; exact h5
  set_option goose.wp.extras true in wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, Hut, rfl, rfl, Hui, Hul, Huc, rfl⟩
  iexact Hel

end proof

end HraftCheck
end EtcdGrove
end Perennial
