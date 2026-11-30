/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedFSM.Apply`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Apply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__await
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.entryOf
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evApply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__CommitIndex

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (isFSM)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem tracedFSM.Apply.wp_proof (wp_await : Tracer.await.spec (GF := GF))
    (wp_syncRole : Tracer.syncRole.spec (GF := GF)) (wp_entryOf : entryOf.spec (GF := GF))
    (wp_CommitIndex : github_com.hashicorp.raft.Raft.CommitIndex.spec (GF := GF) (hG := hG))
    (wp_evApply : evApply.spec (GF := GF)) (wp_Emit : Sink.Emit.spec (GF := GF)) :
    tracedFSM.Apply.spec (GF := GF) := by
  intro f t tc γa s fsmOwn respP snapP l k0 k e
  wp_start as ⟨#Hf, #Hinner, #Hsync, #Happ, Hown, #Hl, %Hk, #Hc, #Hd, #Hnc⟩
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  iunfold isTFSM at Hf
  icases Hf with ⟨#Hin, #Ht, #Htr⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  wp_auto
  wp_apply wp_await t tc γa $$ [$Htr] as #Hatt
  ihave Hs : iprop(|={⊤}=> ∃ st : w32, github_com.hashicorp.raft.roleW tc.rc st ∗
      roleStep tc (roleNameV (uint.nat st)) iprop(True) ∗ (github_com.hashicorp.raft.roleW tc.rc st ={⊤}=∗ True)) $$ []
  · iunfold syncLaw at Hsync
    iapply Hsync $$ %()
  imod Hs with ⟨%st, Hw, Hstep, Hback⟩
  wp_apply wp_syncRole t tc γa st iprop(True) $$ [$Htr $Hw Hstep] as ⟨Hw, -⟩
  · isplit
    · itrivial
    · iexact Hstep
  imod Hback $$ Hw with -
  ihave #Hl' := Hl
  iunfold github_com.hashicorp.raft.logPtr at Hl'
  icases Hl' with ⟨%lv, #Hlv, #His⟩
  iunfold github_com.hashicorp.raft.logIs at His
  icases His with ⟨%Hf, -, -⟩
  obtain ⟨hk, -, -⟩ := Hf
  iStructNamed Hlv
  wp_auto
  wp_apply wp_entryOf l k e $$ [$Hl] as %g %Hg
  iunfold attP at Hatt
  icases Hatt with ⟨%r, #Hr, #Hraft⟩
  wp_auto
  wp_apply wp_CommitIndex r tc.γ tc.rc tc.i $$ [$Hraft] as %c #Hcp
  wp_apply wp_evApply lv.Index' g c (entOf e) $$ [] as %p Hp
  · ipureintro; exact Hg
  have hidx : lv.Index' = W64 (k : Int) := by subst hk; word
  rw [hidx]
  wp_apply wp_Emit sk tc.sc p (evApplyV (W64 (k : Int)) (entOf e) c) (fsmOwn k0) $$ [Hp Hown] as ⟨-, Hown⟩
  · iframe Hsink Hp
    iintro %r'
    iunfold applyLaw at Happ
    iapply Happ $$ %k0 %k %e %c %r' Hown %Hk Hc Hd Hnc Hcp
  try wp_auto
  iunfold isFSM at Hinner
  icases Hinner with ⟨-, -, #HA, -⟩
  wp_bind (App (Val _) (Val #l))
  iapply HA $$ %l %k0 %k %e Hown Hl %Hk Hc Hd Hnc
  iintro %rv Hown Hrv
  wp_auto
  iapply HΦ
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
