/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.beforeSend`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeSend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__await
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.beforeSend.wp_proof (wp_await : Tracer.await.spec (GF := GF))
    (wp_syncRole : Tracer.syncRole.spec (GF := GF)) : Tracer.beforeSend.spec (GF := GF) := by
  intro t tc γa
  wp_start as ⟨#Htr, #Hsync⟩
  wp_auto
  wp_apply wp_await t tc γa $$ [$Htr] as ⟨#Hatt, -⟩
  ihave Hstep := syncLaw_open tc $$ Hsync
  wp_apply wp_syncRole t tc γa false iprop(True) $$ [$Htr Hstep]
  · isplitr
    · iapply attDone_false
    iapply syncArg_false
    isplit
    · itrivial
    · iexact Hstep
  try wp_auto
  iapply HΦ
  iexact Hatt

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
