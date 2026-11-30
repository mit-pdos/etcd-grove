/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.End`'s spec.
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

/-- `s.End()`: releases the lock `Begin` kept, with the report state at its sequence number. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Sink.End.spec : Prop :=
  ∀ (s : Loc) (sc : SinkCtx GF) (r : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTraceSink s sc ∗ sinkHeld s r ∗ sc.R r }}
    (App (Val (s @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Sink.ty @!! go!"End")) (Val #()))
  {{ RET #(); True }}

end spec

end Perennial
