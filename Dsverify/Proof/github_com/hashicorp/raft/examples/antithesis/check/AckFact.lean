/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `AckFact`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.AckFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__entries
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
theorem AckFact.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_pli : Req.prevLogIndex.spec (GF := GF) (hG := hG))
    (wp_es : Req.entries.spec (GF := GF) (hG := hG)) :
    AckFact.spec (GF := GF) (hG := hG) := by
  intro src dst rp r f
  wp_start as ⟨#Hr, %Hb, %Hl, %Hf⟩
  unfold ackFact at Hf
  cases h1 : r.term_ with
  | error _ => rw [h1] at Hf; cases Hf
  | ok t =>
  cases h2 : r.prevLogIndex_ with
  | error _ => rw [h1, h2] at Hf; cases Hf
  | ok pli =>
  cases h4 : r.entries_ with
  | error _ => rw [h1, h2, h4] at Hf; cases Hf
  | ok es =>
  rw [h1, h2, h4] at Hf
  cases Hf
  have hpli : pli = r.prevLogIndex := (need_pure_ok h2).2
  have hes : es = r.entries := (need_pure_ok h4).2
  wp_auto
  wp_apply wp_term rp r t $$ [Hr] as %ut %Hut
  · iframe Hr; ipureintro; exact h1
  wp_apply wp_pli rp r pli $$ [Hr] as %ui %Hui
  · iframe Hr; ipureintro; exact h2
  wp_apply wp_es rp r es $$ [Hr] as %el #Hel
  · iframe Hr; ipureintro; exact h4
  ihave %Hlen := logRO_len el es $$ Hel
  set_option goose.wp.extras true in wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, rfl, Hut, rfl, rfl, rfl, rfl, rfl, ?_⟩
    show sint.Z (ui + el.len) = pli + (es.length : Int)
    subst hpli hes
    have hN := numBound_eq
    unfold numOk at Hb
    rw [sint_add (by omega) (by omega)]
    omega
  iapply logRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
