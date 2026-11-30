/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.preVoteReq`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs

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

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.tracer 

/-- `preVoteReq(v)` of a pre-vote request `rq` (`pvReqV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.preVoteReq.spec : Prop :=
  ∀ (a : Loc) (dq : DFrac) (rq : github_com.hashicorp.raft.RequestPreVoteRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ a ↦{dq} rq }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.preVoteReq)) (Val #a))
  {{ (g : G.Req), RET #g; a ↦{dq} rq ∗ reqRO g (pvReqV rq) }}

end spec

end Perennial
