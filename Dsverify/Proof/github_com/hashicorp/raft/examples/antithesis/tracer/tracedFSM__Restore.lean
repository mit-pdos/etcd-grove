/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedFSM.Restore`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Restore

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

theorem tracedFSM.Restore.wp_proof : tracedFSM.Restore.spec (GF := GF) := by
  intro f t tc γa s fsmOwn respP snapP k0 x rd R b eof
  wp_start as ⟨#Hf, #Hinner, Hown, %Hk, %Hns, #Heof, #Hrd, HR, Hsp⟩
  iunfold isTFSM at Hf
  icases Hf with ⟨#Hin, -, -⟩
  iunfold isFSM at Hinner
  icases Hinner with ⟨-, -, -, -, #HRs, -⟩
  wp_auto
  wp_bind (App (Val _) (Val #(GoInterface.ok rd)))
  iapply HRs $$ %k0 %x %rd %R %b %eof Hown %Hk %Hns Heof Hrd HR Hsp
  iintro %k0' %rv Hown %Hk0' #Hnc' Hrv
  wp_auto
  iapply HΦ
  iexists k0', rv
  iframe Hown Hrv Hnc'
  ipureintro; exact Hk0'

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
