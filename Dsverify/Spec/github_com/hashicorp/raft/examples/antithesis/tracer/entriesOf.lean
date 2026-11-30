/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.entriesOf`'s spec.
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

/-- `entriesOf(logs)` of a `[]*raft.Log` holding the protocol entries `ents` (at raft indexes
`k0, ...`, the slice at any fraction `dq`, given back; helper ty: a store's `StoreLogs` lends its slice): a
new slice holding `entsOf ents` (read-only from then on). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.entriesOf.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (ptrs : List Loc) (k0 : Nat) (ents : List github_com.hashicorp.raft.proto.Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ sl ↦*{dq} ptrs ∗
      ⌜ptrs.length = ents.length⌝ ∗
      [∗list] j ↦ p ∈ ptrs, ∃ e, ⌜ents[j]? = some e⌝ ∗ github_com.hashicorp.raft.logPtr p (k0 + j) e }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.entriesOf)) (Val #sl))
  {{ (out : GoSlice), RET #out; sl ↦*{dq} ptrs ∗ logRO out (entsOf ents) }}

end spec

end Perennial
