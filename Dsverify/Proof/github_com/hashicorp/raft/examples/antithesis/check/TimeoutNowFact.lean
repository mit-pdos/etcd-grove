/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `TimeoutNowFact`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TimeoutNowFact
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
theorem TimeoutNowFact.wp_proof : TimeoutNowFact.spec (GF := GF) (hG := hG) := by
  intro src dst
  wp_start
  set_option goose.wp.extras true in wp_auto
  iapply HΦ
  iunfold factRO
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  try unfold timeoutNowFact
  iapply logRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial
