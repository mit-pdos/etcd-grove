/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.FSM`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__FSM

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

theorem Tracer.FSM.wp_proof : Tracer.FSM.spec (GF := GF) := by
  intro t tc γa s
  wp_start as #Ht
  wp_auto
  wp_alloc f as Hf
  iStructNamed Hf
  ipersist inner
  ipersist t
  try wp_auto
  iapply HΦ
  iunfold isTFSM
  iframe #

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
