/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `PreGrantFact`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.PreGrantFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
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
theorem PreGrantFact.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG)) :
    PreGrantFact.spec (GF := GF) (hG := hG) := by
  intro src dst rp r f
  wp_start as ⟨#Hr, %Hf⟩
  unfold preGrantFact at Hf
  cases h1 : r.term_ with
  | error _ => rw [h1] at Hf; cases Hf
  | ok t =>
  rw [h1] at Hf
  cases Hf
  wp_auto
  wp_apply wp_term rp r t $$ [Hr] as %ut %Hut
  · iframe Hr; ipureintro; exact h1
  set_option goose.wp.extras true in wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, Hut, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iapply logRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
