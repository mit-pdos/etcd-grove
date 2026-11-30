/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedTransport.EncodePeer`'s spec.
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

/-- `tt.EncodePeer(id, a)`: the inner transport's. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.EncodePeer.spec : Prop :=
  ∀ (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) (id a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTT tt t tc γa inner snapP wa W C ch }}
    (App (App (Val (tt @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.ty @!! go!"EncodePeer")) (Val #id)) (Val #a))
  {{ (s : GoSlice), RET #s; s ↦* (a : List w8) }}

end spec

end Perennial
