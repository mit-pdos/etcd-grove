/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.noSnapshots.List`'s spec.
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

/-- `s.List()`: no snapshot (a new empty slice), no error; (R8) a later credit from the call's steps, with
which a caller commits an atomic update at the return (raft's `isSnapStore`: `SnapStore.lean`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.List.spec : Prop :=
  ∀ (s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (Val #(methods (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.ty) go!"List" #s)) (Val #()))
  {{ (sl : GoSlice), RET (PairV #sl #interface.nil); sl ↦* ([] : List Loc) ∗ £ 1 }}

end spec

end Perennial
