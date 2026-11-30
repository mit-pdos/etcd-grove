/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.ApplyFollows`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__ApplyFollows
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedCommit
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
theorem State.ApplyFollows.wp_proof
    (wp_lc : State.LedCommit.spec (GF := GF) (hG := hG)) :
    State.ApplyFollows.spec (GF := GF) (hG := hG) := by
  intro p s k c b
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcb, Hb⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.applyFollows notM at Hb
  obtain ⟨x, hx, h1, h2⟩ := andM_ok Hb
  cases hx
  icases intsRO_at _ _ k (by rw [HWf.len_commitIndex]; exact ⟨Hk0, Hk1⟩) $$ HCommitIndex with ⟨%w, #Hw, %Hwv⟩
  wpx
  wp_apply wp_load_at g.CommitIndex' k w Hk0 $$ [Hw]
  · iexact Hw
  wpx
  wp_if_destruct
  · have hb := h1 (by simp only [decide_eq_true_eq]; rw [← Hwv]; omega)
    obtain ⟨y, hy, hb⟩ := bind_ok hb
    cases hb
    wpx
    wp_apply wp_lc p s k c y $$ [Hs]
    · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hcb, hy⟩
    wpx
    iapply HΦ; iempintro
  · rw [h2 (by simp only [decide_eq_false_iff_not]; rw [← Hwv]; omega)]
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
