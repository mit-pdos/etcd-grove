/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.AppendEntriesPipeline`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport__AppendEntriesPipeline
public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws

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

theorem tracedTransport.AppendEntriesPipeline.wp_proof :
    tracedTransport.AppendEntriesPipeline.spec (GF := GF) := by
  intro tt id j
  wp_start as -
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  ihave ⟨%e, #He⟩ := github_com.hashicorp.raft.isRaftErr_of_init (GF := GF) .pipelineReplicationNotSupported $$ Hpr
  ihave #Hg := github_com.hashicorp.raft.isRaftErr_global .pipelineReplicationNotSupported e $$ He
  ihave #He' := He
  iunfold github_com.hashicorp.raft.isRaftErr at He'
  icases He' with ⟨%f, #Hv, %Hf⟩
  icases github_com.hashicorp.raft.errVals_elem f .pipelineReplicationNotSupported $$ Hv with ⟨-, #Hnv⟩
  icases github_com.hashicorp.raft.examples.hraftnet.rpctransport.newVar_errOk _ _ $$ Hnv with ⟨%e2, #Hg2, #Hok⟩
  icombine Hg Hg2 gives %Heq
  subst Heq
  ihave #Hg' : globalAddr github_com.hashicorp.raft.ErrPipelineReplicationNotSupported ↦□ e $$ [Hg]
  · have h : github_com.hashicorp.raft.RaftErr.pipelineReplicationNotSupported.var =
        github_com.hashicorp.raft.ErrPipelineReplicationNotSupported := rfl
    rw [← h]
    iexact Hg
  wp_auto
  iapply HΦ
  iframe Hok He

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
