/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.Stable`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Stable

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem Tracer.Stable.wp_proof : Tracer.Stable.spec (GF := GF) := by
  intro t tc γa b0 x own Ws Wb Wi Aw Cw Ar Cl
  wp_start as ⟨#Htr, #Hbt, #Hst, #Hsync, #Hlaw, #Hcm⟩
  wp_auto
  wp_alloc s as Hs
  iStructNamed Hs
  ipersist inner
  ipersist t
  try wp_auto
  iapply HΦ
  iunfold isTStable
  iexists t, γa, b0
  iframe #

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
