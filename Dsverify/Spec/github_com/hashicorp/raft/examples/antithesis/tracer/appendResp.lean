/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.appendResp`'s spec.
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

/-- `appendResp(r)` of an AppendEntries response `rp` (`aeRespV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.appendResp.spec : Prop :=
  ∀ (r : Loc) (dq : DFrac) (rp : github_com.hashicorp.raft.AppendEntriesResponse),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ r ↦{dq} rp }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.appendResp)) (Val #r))
  {{ (g : G.Resp), RET #g; r ↦{dq} rp ∗ ⌜respRel g (aeRespV rp)⌝ }}

end spec

end Perennial
