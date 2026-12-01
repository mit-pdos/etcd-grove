/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.New`'s spec.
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

/-- `New(s)`: a tracer of `tc` reporting through `s` (its role last reported `"follower"`, no request in
flight; (helper rxd) the null cell's token `cellR`), with what `Attach` needs, and the `bootTerm` field for `Boot`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.New.spec : Prop :=
  ∀ (s : Loc) (tc : TracerCtx GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTraceSink s tc.sc ∗ tc.roleR go!"follower" ∗ tc.flightR null ∗ tc.cellR none }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.New)) (Val #s))
  {{ (t : Loc), RET #t; ∃ γa, isTracer t tc γa ∗ attachTok t tc γa ∗ dlTok t tc true ∗
      t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"bootTerm"] ↦ W64 0 }}

end spec

end Perennial
