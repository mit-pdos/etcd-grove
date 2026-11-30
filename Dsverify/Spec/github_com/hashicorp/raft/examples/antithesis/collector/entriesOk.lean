/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.entriesOk`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.collector EtcdGrove.HraftCollect

/-- `entriesOk(es)` of a slice holding `l`: every term within the bound (`HraftCheck.entriesOk`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.entriesOk.spec : Prop :=
  ∀ (sl : GoSlice) (l : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ logRO sl l }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.collector.entriesOk)) (Val #sl))
  {{ RET #(decide (EtcdGrove.HraftCheck.entriesOk l)); True }}

end spec

end Perennial
