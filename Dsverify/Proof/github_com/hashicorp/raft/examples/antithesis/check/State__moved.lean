/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.moved`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__moved
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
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
theorem State.moved.wp_proof
    (wp_commit : Event.commit.spec (GF := GF) (hG := hG)) :
    State.moved.spec (GF := GF) (hG := hG) := by
  intro p s k e ev b
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hr⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.moved at Hr
  cases h1 : ev.commit_ with
  | error _ => rw [h1] at Hr; cases Hr
  | ok x =>
  rw [h1] at Hr
  cases Hr
  have hkc : 0 ≤ sint.Z k ∧ sint.Z k < s.commitIndex.length := by rw [HWf.len_commitIndex]; exact ⟨Hk0, Hk1⟩
  icases intsRO_at _ _ k hkc $$ HCommitIndex with ⟨%w, #Hw, %Hwv⟩
  wpx
  wp_apply wp_commit e ev x $$ [He] as %u %Hu
  · iframe He; ipureintro; exact h1
  wpx
  wp_apply wp_load_at g.CommitIndex' k w Hk0 $$ [Hw]
  · iexact Hw
  wpx
  have : decide (sint.Z w < sint.Z u) = decide (x > s.commitIndex[sint.nat k]!) := by
    rw [Hu, Hwv]
  rw [this]
  iapply HΦ
  iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
