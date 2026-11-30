/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.LastTerm`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LastTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermAt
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

theorem State.LastTerm.wp_proof (wp_TermAt : TermAt.spec (GF := GF) (hG := hG)) :
    State.LastTerm.spec (GF := GF) (hG := hG) := by
  intro p s i
  wp_start as ⟨#Hs, %Hi⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log i ⟨Hi.1, by rw [HWf.len_log]; exact Hi.2⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  wp_auto
  wp_apply wp_load_at _ _ v Hi.1 $$ [Hva]
  · iexact Hva
  try iintro -
  try wp_auto
  wp_apply wp_load_at _ _ v Hi.1 $$ [Hva]
  · iexact Hva
  try iintro -
  try wp_auto
  ihave %Hll := logRO_len v _ $$ Hv
  wp_apply wp_TermAt v _ v.len $$ [Hv] as %r %Hr
  · iexact Hv
  try wp_auto
  iapply HΦ
  ipureintro
  rw [Hr]
  unfold State.lastTerm
  rw [Hll]

end proof

end HraftCheck
end EtcdGrove
end Perennial
