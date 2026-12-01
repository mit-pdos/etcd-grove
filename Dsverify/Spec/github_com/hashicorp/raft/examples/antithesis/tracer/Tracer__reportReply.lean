/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.reportReply`'s spec.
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

/-- (helper tx) `t.reportReply(rpc, resp)`: raft's answer `resp` to `rpc`, reported or not as the caller's
`replyStep` says (an error is not; an answer to an append, vote, pre-vote or TimeoutNow request is, as
`rpc.reply`, with the commit index read through `commitIndex`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.reportReply.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (rpc : github_com.hashicorp.raft.RPC)
    (resp : github_com.hashicorp.raft.RPCResponse) (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ replyStep t tc rpc resp Q }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"reportReply")) (Val #rpc)) (Val #resp))
  {{ RET #(); Q }}

end spec

end Perennial
