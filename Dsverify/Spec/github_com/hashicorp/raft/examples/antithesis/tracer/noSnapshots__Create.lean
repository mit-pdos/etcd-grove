/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.noSnapshots.Create`'s spec.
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

/-- `s.Create(...)`: no sink, an error (`errNoSnapshots`, whose `Error()` returns a string): no snapshot is ever made. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.Create.spec : Prop :=
  ∀ (s : Loc) (ver idx term cfgIdx : w64) (cfg : github_com.hashicorp.raft.Configuration) (trans : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (App (App (App (App (App (Val #(methods (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.noSnapshots.ty) go!"Create" #s)) (Val #ver)) (Val #idx)) (Val #term))
      (Val #cfg)) (Val #cfgIdx)) (Val #trans))
  {{ (x : Loc), RET (PairV #interface.nil #(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x));
      □ ∀ Ψ : val → IProp GF, ▷ (∀ str : GoString, Ψ #str) -∗
        WP (App (Val #(methods (go.GoType.PointerType errors.errorString.ty) go!"Error" #x)) (Val #())) {{ Ψ }} }}

end spec

end Perennial
