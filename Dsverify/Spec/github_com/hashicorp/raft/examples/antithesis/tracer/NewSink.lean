/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.NewSink`'s spec.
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

/-- `NewSink(id, name, gen, out)`: the sink of node `id` (`name`), generation `gen`, delivering through the
sender `out` of `P`, its report state `R` at no report (`R 0`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.NewSink.spec : Prop :=
  ∀ (P : ReportProto GF) (id : w64) (name : GoString) (gen : w64) (x : GoInterfaceOk) (R : Nat → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isSender x P ∗ R 0 }}
    (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.NewSink)) (Val #id)) (Val #name)) (Val #gen)) (Val #(GoInterface.ok x)))
  {{ (s : Loc), RET #s; isTraceSink s ⟨P, id, name, gen, R⟩ }}

end spec

end Perennial
