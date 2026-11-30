/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.PreVoteRequest`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PreVoteRequest
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LastTerm
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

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

theorem State.PreVoteRequest.wp_proof (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_LastTerm : State.LastTerm.spec (GF := GF) (hG := hG)) :
    State.PreVoteRequest.spec (GF := GF) (hG := hG) := by
  intro p s i t
  wp_start as ⟨#Hs, %Hi⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log i ⟨Hi.1, by rw [HWf.len_log]; exact Hi.2⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  ihave %Hvl := logRO_len v _ $$ Hv
  wp_auto
  wp_apply wp_name p s i $$ [Hs]
  · iframe Hs; ipureintro; exact Hi
  try wp_auto
  wp_apply wp_load_at _ _ v Hi.1 $$ [Hva]
  · iexact Hva
  try iintro -
  try wp_auto
  wp_apply wp_LastTerm p s i $$ [Hs] as %w %Hw
  · iframe Hs; ipureintro; exact Hi
  try wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    unfold State.preVoteRequest factRel
    simp only
    exact ⟨trivial, trivial, trivial, trivial, Hvl, Hw, rfl, rfl, rfl, rfl⟩
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
