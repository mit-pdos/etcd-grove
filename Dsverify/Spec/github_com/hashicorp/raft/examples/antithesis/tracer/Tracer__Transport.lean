/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.Transport`'s spec.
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

/-- `t.Transport(inner)`: a `*tracedTransport` over the kit's transport `inner`, as a `raft.Transport`, its
consumer a new channel with raft's annotations, its delivering goroutine started (`deliver`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.Transport.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF)
    (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (W : net.rpc.RpcWorld GF)
    (C : net.rpc.CodecSpec GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗
      github_com.hashicorp.raft.examples.hraftnet.rpctransport.isTrans inner tc.γ snapP wa tc.i W C ∗
      syncLaw tc ∗ rxLaws tc wa ∗ dlTok t tc true }}
    (App (Val (t @!! go.GoType.PointerType Tracer.ty @!! go!"Transport")) (Val #inner))
  {{ (tt ch : Loc), RET #(interface.mkOk (go.GoType.PointerType tracedTransport.ty) #tt);
      isTT tt t tc γa inner snapP wa W C ch }}

end spec

end Perennial
