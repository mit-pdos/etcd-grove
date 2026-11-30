/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedFSM.Snapshot`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Snapshot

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

theorem tracedFSM.Snapshot.wp_proof : tracedFSM.Snapshot.spec (GF := GF) := by
  intro f t tc γa s fsmOwn respP snapP k0 x r
  wp_start as ⟨#Hf, #Hinner, Hown, %Hk, #Hnc, Hr⟩
  iunfold isTFSM at Hf
  icases Hf with ⟨#Hin, -, -⟩
  iunfold isFSM at Hinner
  icases Hinner with ⟨-, -, -, #HS, -⟩
  wp_auto
  wp_bind (App (Val _) (Val #()))
  iapply HS $$ %k0 %x %r Hown %Hk Hnc Hr
  iintro %snap Hown #Hsn
  wp_auto
  iapply HΦ
  iframe Hown Hsn

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
