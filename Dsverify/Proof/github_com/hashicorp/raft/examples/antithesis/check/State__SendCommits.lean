/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.SendCommits`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendCommits
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__RecordedIn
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
theorem State.SendCommits.wp_proof
    (wp_ri : State.RecordedIn.spec (GF := GF) (hG := hG)) :
    State.SendCommits.spec (GF := GF) (hG := hG) := by
  intro p s ll l c t b
  wp_start as ⟨#Hs, #Hl, %Hb⟩
  unfold State.sendCommits notM at Hb
  obtain ⟨x, hx, h1, h2⟩ := andM_ok Hb
  cases hx
  wpx
  wp_if_destruct
  · have hb := h1 (by simp [sint_zero] at Hif ⊢; omega)
    obtain ⟨y, hy, hb⟩ := bind_ok hb
    cases hb
    wpx
    wp_apply wp_ri p s ll l c t y $$ [Hs Hl]
    · iframe Hs Hl; ipureintro; exact hy
    wpx
    iapply HΦ; iempintro
  · rw [h2 (by simp [sint_zero] at Hif ⊢; omega)]
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
