/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.noSnapshots.Open`'s spec.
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

/-- `s.Open(id)`: no snapshot, no reader, an error (`errNoSnapshots`); (R8) a later credit from the call's
steps, with which a caller commits an atomic update at the return (raft's `isSnapStore`: `SnapStore.lean`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.Open.spec : Prop :=
  ∀ (s : Loc) (id : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (Val #(methods (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.ty) go!"Open" #s)) (Val #id))
  {{ (x : Loc), RET (PairV (PairV #null #interface.nil) #(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x)); £ 1 }}

end spec

end Perennial
