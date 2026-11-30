/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.errRefused`'s spec.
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

/-- `errRefused()`: a new `errors.New` error (not nil). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.errRefused.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.collector.errRefused)) (Val #()))
  {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x); True }}

end spec

end Perennial
