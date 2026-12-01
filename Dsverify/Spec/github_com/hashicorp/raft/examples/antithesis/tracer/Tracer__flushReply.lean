/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.flushReply`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TracerDefs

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
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

/-- (helper tx) `t.flushReply()`: under `replyMu`, the request in flight's answer, if raft gave it, is
reported (`flightCell`'s step) and passed on to the transport; it returns whether no request is in flight
any more. (helper rxb) The delivering goroutine (`dl`) holds its token `dlTok` at `false` (waiting for its
reply) and gets it back at the result `b` (at `true`, with the idle token). (helper rxc) The caller's step
`flushArg tc P'` (a writer's: before the select, the producer's token of an answer sent, so that the select is
ready) ends in `P'`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.flushReply.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (dl : Bool) (P' : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗
      (⌜dl = false⌝ ∨ dlTok t tc false) ∗ flushArg tc P' }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"flushReply")) (Val #()))
  {{ (b : Bool), RET #b; (⌜dl = false⌝ ∨ dlTok t tc b) ∗ P' }}

end spec

end Perennial
