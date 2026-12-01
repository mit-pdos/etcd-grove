/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ty): `tracer.Tracer.beforeWrite`'s spec.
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

open github_com.hashicorp.raft.examples.antithesis.tracer
open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN logPtr getLogPost isNotFoundErr Log)
open github_com.hashicorp.raft.proto (RLog)

/-- `t.beforeWrite(pre)`: unless `pre`, once `Attach` has run; then the reply in flight reported if raft has
given it (`flushReply`, (helper ha) with the caller's step `flushArg tc P'`, a writer's deposit), and the node's role (`syncRole`, the caller's step `syncArg`: (helper rp) the caller's
`Q` after the sync, e.g. a write's window with the role reported pinned to it; unless `pre`, `Attach` has run,
so the sync is made). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.beforeWrite.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (pre : Bool) (P' Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗
      flushArg tc P' ∗ (P' -∗ syncArgPre tc pre Q) }}
    (App (Val (t @!! go.GoType.PointerType Tracer.ty @!! go!"beforeWrite")) (Val #pre))
  {{ RET #(); Q }}

end spec

end Perennial
