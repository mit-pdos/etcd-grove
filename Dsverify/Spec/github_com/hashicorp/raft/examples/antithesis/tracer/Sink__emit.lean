/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Sink.emit`'s spec.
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

/-- `s.emit(p)` (the lock held, at sequence number `r`): sets the event's node, numbers it `r + 1` and
sends it, the caller's step (`emitStep`) registering it and taking the acknowledgment. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Sink.emit.spec : Prop :=
  ∀ (s : Loc) (sc : SinkCtx GF) (p : Loc) (ev : Event) (r : Nat) (Q : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTraceSink s sc ∗
      s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"seq"] ↦ W64 r ∗ ⌜r < 2 ^ 64⌝ ∗ sc.R r ∗ EtcdGrove.HraftTrace.eventOwn p ev ∗ emitStep sc ev r Q }}
    (App (Val (s @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Sink.ty @!! go!"emit")) (Val #p))
  {{ RET #(); s.[github_com.hashicorp.raft.examples.antithesis.tracer.Sink, go!"seq"] ↦ W64 (r + 1) ∗ ⌜r + 1 < 2 ^ 64⌝ ∗ EtcdGrove.HraftTrace.eventOwn p (EtcdGrove.HraftSim.atNode sc.name ev) ∗ Q (r + 1) }}

end spec

end Perennial
