/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.FSM`'s spec.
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

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis.tracer
open github_com.hashicorp.raft (isFSM)

/-- `t.FSM(s)`: a `*tracedFSM` over the kit's store `s`, as a `raft.FSM`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.FSM.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"FSM")) (Val #s))
  {{ (f : Loc), RET #(interface.mkOk (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM.ty) #f); isTFSM f t tc γa s }}

end spec

end Perennial
