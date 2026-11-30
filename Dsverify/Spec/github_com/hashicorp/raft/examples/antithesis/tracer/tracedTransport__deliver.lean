/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.tracedTransport.deliver`'s spec.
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

/-- `tt.deliver()`: once `Attach` has run, delivers every request of the kit's channel (`deliverOne`); never
returns. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedTransport.deliver.spec : Prop :=
  ∀ (tt t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (inner : Loc) (snapP : Nat → List w8 → IProp GF) (wa : github_com.hashicorp.raft.proto.SID → github_com.hashicorp.raft.ChanAnn GF) (W : net.rpc.RpcWorld GF) (C : net.rpc.CodecSpec GF) (ch : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTT tt t tc γa inner snapP wa W C ch ∗ syncLaw tc ∗ rxLaws tc wa ∗
      dlTok t tc true }}
    (App (Val (tt @!! go.GoType.PointerType tracedTransport.ty @!! go!"deliver")) (Val #()))
  {{ RET #(); False }}

end spec

end Perennial
