/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.syncRole`'s spec.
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

/-- `t.syncRole()`: before `Attach`, nothing (`Q`, the left of the caller's choice); after, under `roleMu`,
the server's role `st` (read with the caller's quarter of it, `roleW`: raft's `State` strong spec) reported
if it is not the one last reported (`roleStep`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.syncRole.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (st : w32) (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ github_com.hashicorp.raft.roleW tc.rc st ∗
      (Q ∧ roleStep tc (roleNameV (uint.nat st)) Q) }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"syncRole")) (Val #()))
  {{ RET #(); github_com.hashicorp.raft.roleW tc.rc st ∗ Q }}

end spec

end Perennial
