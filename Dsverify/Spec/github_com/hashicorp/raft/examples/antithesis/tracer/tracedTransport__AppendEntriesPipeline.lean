/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.AppendEntriesPipeline`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis.tracer
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (errStr)

/-- `tt.AppendEntriesPipeline(id, j)`: no pipeline, raft's `ErrPipelineReplicationNotSupported`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.AppendEntriesPipeline.spec : Prop :=
  ∀ (tt : Loc) (id : GoString) (j : github_com.hashicorp.raft.proto.SID),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (App (Val (tt @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.ty @!! go!"AppendEntriesPipeline")) (Val #id)) (Val #(j : GoString)))
  {{ (p err : GoInterface), RET (PairV #p #err); github_com.hashicorp.raft.errOk err ∗
      github_com.hashicorp.raft.isRaftErr .pipelineReplicationNotSupported err }}

end spec

end Perennial
