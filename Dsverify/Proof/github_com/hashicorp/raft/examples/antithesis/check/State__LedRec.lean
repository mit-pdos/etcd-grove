/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LedRec`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedRec
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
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
theorem State.LedRec.wp_proof
    (wp_at : At.spec (GF := GF) (hG := hG)) :
    State.LedRec.spec (GF := GF) (hG := hG) := by
  intro p s k c r
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hr⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.ledRec at Hr
  cases h1 : atE (s.log[sint.nat k]!) (sint.Z c) with
  | error _ => rw [h1] at Hr; cases Hr
  | ok x =>
  rw [h1] at Hr
  cases Hr
  have hkl : 0 ≤ sint.Z k ∧ sint.Z k < s.log.length := by rw [HWf.len_log]; exact ⟨Hk0, Hk1⟩
  icases logsRO_at _ _ k hkl $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  wpx
  wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
  · iexact Hlv
  wpx
  wp_apply wp_at lv _ c x $$ [Hl] as %ge %Hge
  · iframe Hl; ipureintro; exact h1
  wpx
  iapply HΦ; ipureintro
  exact ⟨rfl, Hge.1, rfl⟩

end proof

end HraftCheck
end EtcdGrove
end Perennial
