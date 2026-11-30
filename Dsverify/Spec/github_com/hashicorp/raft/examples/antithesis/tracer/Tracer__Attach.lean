/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.Attach`'s spec.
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
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

/-- (helper tx) `t.Attach(r)`: the role observer registered (its filter `observe`), `t.r` set and published
(`attached` closed: every waiting wrapper is released, with `isRaft`), then the role reported (`syncRole`,
the caller's `syncLaw`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.Attach.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (r : Loc) (nm : github_com.hashicorp.raft.RNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ attachTok t tc γa ∗ ⌜r ≠ null⌝ ∗ github_com.hashicorp.raft.isRaft r tc.γ { tc.rc with names := nm } tc.i ∗
      obsLaw tc ∗ syncLaw tc }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"Attach")) (Val #r))
  {{ RET #(); True }}

end spec

end Perennial
