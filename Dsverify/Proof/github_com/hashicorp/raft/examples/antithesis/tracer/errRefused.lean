/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.errRefused`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.errRefused
public import Perennial.Proof.errors.NewVar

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

theorem errRefused.wp_proof : errRefused.spec (GF := GF) := by
  wp_start as -
  wp_auto
  wp_apply errors.wp_New_errorString as %x ⟨-, #HE⟩
  try wp_auto
  iapply HΦ
  iunfold errStr
  iexists x, _
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %Ψ HΨ
  iapply HE
  iexact HΨ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
