/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.errNoSnapshots`'s spec.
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

/-- `errNoSnapshots()`: a new `errors.New` error (not nil), whose `Error()` returns a string. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.errNoSnapshots.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.errNoSnapshots)) (Val #()))
  {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x);
      □ ∀ Ψ : val → IProp GF, ▷ (∀ str : GoString, Ψ #str) -∗
        WP (App (Val #(methods (go.GoType.PointerType errors.errorString.ty) go!"Error" #x)) (Val #())) {{ Ψ }} }}

end spec

end Perennial
