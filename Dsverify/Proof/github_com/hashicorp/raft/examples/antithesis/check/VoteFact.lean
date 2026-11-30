/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `VoteFact`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.VoteFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__lastLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__lastLogTerm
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
theorem VoteFact.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_lli : Req.lastLogIndex.spec (GF := GF) (hG := hG))
    (wp_llt : Req.lastLogTerm.spec (GF := GF) (hG := hG)) :
    VoteFact.spec (GF := GF) (hG := hG) := by
  intro src rp r f
  wp_start as ⟨#Hr, %Hf⟩
  unfold voteFact at Hf
  cases h1 : r.term_ with
  | error _ => rw [h1] at Hf; cases Hf
  | ok t =>
  cases h2 : r.lastLogIndex_ with
  | error _ => rw [h1, h2] at Hf; cases Hf
  | ok lli =>
  cases h3 : r.lastLogTerm_ with
  | error _ => rw [h1, h2, h3] at Hf; cases Hf
  | ok llt =>
  rw [h1, h2, h3] at Hf
  cases Hf
  wp_auto
  try wp_auto
  wp_apply wp_term rp r t $$ [Hr] as %ut %Hut
  · iframe Hr; ipureintro; exact h1
  try wp_auto
  try wp_auto
  wp_apply wp_lli rp r lli $$ [Hr] as %ui %Hui
  · iframe Hr; ipureintro; exact h2
  try wp_auto
  try wp_auto
  wp_apply wp_llt rp r llt $$ [Hr] as %ul %Hul
  · iframe Hr; ipureintro; exact h3
  set_option goose.wp.extras true in wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, Hut, Hui, Hul, rfl, rfl, rfl, rfl⟩
  iapply logRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
