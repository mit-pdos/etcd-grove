/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.observe`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__observe
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.roleName
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__reportRole

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.observe.wp_proof (wp_flushReply : Tracer.flushReply.spec (GF := GF))
    (wp_roleName : roleName.spec (GF := GF)) (wp_reportRole : Tracer.reportRole.spec (GF := GF)) :
    Tracer.observe.spec (GF := GF) := by
  intro t tc γa ob r d s st0
  wp_start as ⟨#Ht, #Hlaw, Hob, Harg, Hrole⟩
  ihave %Hobn := typedPointsto_not_null _ _ _ $$ Hob
  iStructNamed Hob
  wp_auto
  iunfold github_com.hashicorp.raft.obsRole at Hrole
  icases Hrole with (%Hnot | ⟨%st, ⟨%Hd, %Hst⟩, Hw, %k, Hdue, Hk⟩)
  · cases d with
    | nil =>
      wp_auto
      iapply HΦ
      iframe Harg
      isplitl [Raft Data]
      · iapply typedPointsto_combine _ _ _ Hobn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iunfold github_com.hashicorp.raft.obsRole
      ileft; ipureintro; exact Hnot
    | ok i =>
      rcases i with ⟨ty, v⟩
      have hty : ty ≠ github_com.hashicorp.raft.RaftState.ty := by
        intro h; apply Hnot v; rw [h]
      simp only [hty]
      wp_auto
      iapply HΦ
      iframe Harg
      isplitl [Raft Data]
      · iapply typedPointsto_combine _ _ _ Hobn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iunfold github_com.hashicorp.raft.obsRole
      ileft; ipureintro; exact Hnot
  · subst Hd
    simp only [interface.mkOk, ↓reduceIte, _root_.decide_true]
    wp_auto
    -- (#68 H2b, helper hz: §12.8.f T-8) the flush's step and the report's, from the caller's law
    iunfold obsLaw at Hlaw
    ihave ⟨%P', Hfa, Hstep⟩ := Hlaw $$ %s %st %k Harg Hw Hdue Hk
    wp_apply wp_flushReply t tc γa false P' $$ [$Ht $Hfa] as %b ⟨-, HP⟩
    · ileft; ipureintro; rfl
    try wp_auto
    wp_apply wp_roleName st
    ihave Hstep := Hstep $$ HP
    wp_apply wp_reportRole t tc γa (roleNameV (uint.nat st)) _ $$ [$Ht $Hstep] as ⟨Harg, Hw, %k', Hdue, %hk'⟩
    try wp_auto
    iapply HΦ
    iframe Harg
    isplitl [Raft Data]
    · iapply typedPointsto_combine _ _ _ Hobn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iunfold github_com.hashicorp.raft.obsRole
    iright
    iexists st
    iframe Hw
    isplitr
    · ipureintro; exact ⟨rfl, Hst⟩
    iexists k'; iframe Hdue
    unfold github_com.hashicorp.raft.obsDueOk; ipureintro; exact hk'
end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
