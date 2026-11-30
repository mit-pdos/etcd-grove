/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.Begin`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs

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

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

/-- `s.Begin(p)`: reports `ev` as `Emit` does, and keeps the sink's lock (`sinkHeld`, at the report's
number) for the step the caller then makes before `End`; the report state stays with the caller (in `Q`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Sink.Begin.spec : Prop :=
  ∀ (s : Loc) (sc : SinkCtx GF) (p : Loc) (ev : Event) (Q : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTraceSink s sc ∗ EtcdGrove.HraftTrace.eventOwn p ev ∗ (∀ r, emitStep sc ev r Q) }}
    (App (Val (s @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Sink.ty @!! go!"Begin")) (Val #p))
  {{ RET #(); ∃ r, sinkHeld s r ∗ EtcdGrove.HraftTrace.eventOwn p (EtcdGrove.HraftSim.atNode sc.name ev) ∗ Q r }}

end spec

end Perennial
