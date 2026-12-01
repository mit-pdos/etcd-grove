/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.beforeWrite`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeWrite
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__await
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole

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

theorem Tracer.beforeWrite.wp_proof (wp_await : Tracer.await.spec (GF := GF))
    (wp_flushReply : Tracer.flushReply.spec (GF := GF)) (wp_syncRole : Tracer.syncRole.spec (GF := GF)) :
    Tracer.beforeWrite.spec (GF := GF) := by
  intro t tc γa pre Q
  wp_start as ⟨#Htr, HQs⟩
  cases pre
  · wp_auto
    wp_apply wp_await t tc γa $$ [$Htr] as ⟨-, #Hd⟩
    try wp_auto
    wp_apply wp_flushReply t tc γa false iprop(True) $$ [$Htr] as %b -
    · isplitr
      · ileft; ipureintro; rfl
      iapply flushArg_true
    try wp_auto
    wp_apply wp_syncRole t tc γa true Q $$ [$Htr HQs] as HQ
    · isplitr
      · iintro -; iexact Hd
      unfold syncArgPre syncArg
      iexact HQs
    try wp_auto
    iapply HΦ
    iexact HQ
  · wp_auto
    wp_apply wp_flushReply t tc γa false iprop(True) $$ [$Htr] as %b -
    · isplitr
      · ileft; ipureintro; rfl
      iapply flushArg_true
    try wp_auto
    wp_apply wp_syncRole t tc γa false Q $$ [$Htr HQs] as HQ
    · isplitr
      · iapply attDone_false
      unfold syncArgPre syncArg
      iexact HQs
    try wp_auto
    iapply HΦ
    iexact HQ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
