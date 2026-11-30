/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.JunkAt`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__JunkAt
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
theorem State.JunkAt.wp_proof : State.JunkAt.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hb⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkj : 0 ≤ sint.Z k ∧ sint.Z k < s.junk.length := by rw [HWf.len_junk]; exact ⟨Hk0, Hk1⟩
  icases intsRO_at _ _ k hkj $$ HJunk with ⟨%w, #Hw, %Hwv⟩
  wpx
  wp_apply wp_load_at g.Junk' k w Hk0 $$ [Hw]
  · iexact Hw
  wp_if_destruct
  · wpx
    wp_apply wp_load_at g.Junk' k w Hk0 $$ [Hw]
    · iexact Hw
    wpx
    iapply HΦ; ipureintro
    unfold State.junkAt
    rw [if_pos (by rw [← Hwv]; word)]
    exact Hwv
  · wpx
    wp_apply wp_load_at g.Junk' k w Hk0 $$ [Hw]
    · iexact Hw
    wpx
    iapply HΦ; ipureintro
    unfold State.junkAt
    have hj := Hb
    unfold bigOk at hj
    rw [if_neg (by rw [← Hwv]; word), ← Hwv]
    rw [← Hwv] at hj
    rw [sint_sub (by rw [sint_zero]; omega) (by rw [sint_zero]; omega), sint_zero]

end proof

end HraftCheck
end EtcdGrove
end Perennial
