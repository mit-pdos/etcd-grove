/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.Logs`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoreDefs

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

/-- `t.Logs(x)`: a `*tracedLogs` over the store `x`, as a `raft.LogStore` (the caller's laws given). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.Logs.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (x : GoInterfaceOk) (own : LogAbs → IProp GF)
    (Wl Wi Aw Cw Ar Cl : LogOp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ isLogStore x own Wi ∗ syncLaw tc ∗ logWriteLaw tc Wl Wi Aw Cw ∗ logDelLaw tc Wl Wi Aw Cw ∗
      commitLaw Wi Wl Aw Ar Cl Cw }}
    (App (Val (t @!! go.GoType.PointerType Tracer.ty @!! go!"Logs")) (Val #(GoInterface.ok x)))
  {{ (s : Loc), RET #(interface.mkOk (go.GoType.PointerType tracedLogs.ty) #s); isTLogs s tc x own Wl Ar Cl }}

end spec

end Perennial
