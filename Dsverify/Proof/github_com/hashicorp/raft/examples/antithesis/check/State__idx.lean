/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.idx`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__pos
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

theorem State.idx.wp_proof (wp_pos : State.pos.spec (GF := GF) (hG := hG)) :
    State.idx.spec (GF := GF) (hG := hG) := by
  intro p s nm k
  wp_start as ⟨#Hs, %Hk⟩
  wp_auto
  wp_apply wp_pos p s nm $$ [Hs] as %w %Hw
  · iexact Hs
  unfold State.idx at Hk
  try wp_auto
  wp_if_destruct
  · exfalso
    rw [← Hw, ite_eq_left_of_eq_true _ _ (eq_true (by have := Hif; word))] at Hk
    exact evalError_ne_ok _ _ Hk
  · rw [← Hw, ite_eq_right_of_eq_false _ _ (eq_false (by have := Hif; word))] at Hk
    cases Hk
    try wp_auto
    iapply HΦ
    ipureintro
    have h0 : 0 ≤ sint.Z w := by have := Hif; word
    refine ⟨by omega, ?_⟩
    have hp : s.pos nm = sint.Z w := Hw.symm
    unfold State.pos at hp
    split at hp
    · rename_i j hj
      obtain ⟨hlt, -⟩ := List.idxOf?_eq_some_iff.1 hj
      omega
    · omega

end proof

end HraftCheck
end EtcdGrove
end Perennial
