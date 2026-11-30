/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.appendReq`'s spec.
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

/-- `appendReq(a)` of an AppendEntries request `rq` whose entries hold `ents` (`aeReqV`): the reported request. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.appendReq.spec : Prop :=
  ∀ (a : Loc) (dq : DFrac) (rq : github_com.hashicorp.raft.AppendEntriesRequest) (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ a ↦{dq} rq ∗ logPtrsAt rq.Entries' k0 ents }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.appendReq)) (Val #a))
  {{ (g : G.Req), RET #g; a ↦{dq} rq ∗ reqRO g (aeReqV rq ents) }}

end spec

end Perennial
