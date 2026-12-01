/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedTransport.deliverOne`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.RxDefs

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

open github_com.hashicorp.raft.examples.antithesis.tracer
open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

/-- `tt.deliverOne(rpc)`: a request off the kit's channel (the wire's annotations `wa`): an install refused at
once; any other reported (the caller's `rxLaws`: an append's and a TimeoutNow's `rpc.recv`, after the role,
`syncLaw`), handed to raft on the traced consumer with raft's annotations and a response channel of the
tracer's, recorded as the request in flight (`flightCell`: its reply reported and passed on by `flushReply`),
returning once it is no longer in flight. (helper rxb) The delivering goroutine's token `dlTok` (at `true`: the idle
token in hand, which the delivery's law takes and the reply's obligation gives back). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.deliverOne.spec : Prop :=
  ∀ (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc) (rpc : github_com.hashicorp.raft.RPC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTT tt t tc γa inner snapP wa W C ch ∗ syncLaw tc ∗ rxLaws tc wa ∗
      github_com.hashicorp.raft.rpcP tc.γ (wa tc.i) snapP tc.i rpc ∗ dlTok t tc true ∗ attDone t tc γa }}
    (App (Val (tt @!! go.GoType.PointerType tracedTransport.ty @!! go!"deliverOne")) (Val #rpc))
  {{ RET #(); dlTok t tc true }}

end spec

end Perennial
