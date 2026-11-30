/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.Name`'s spec.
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

/-- `Name(id)`: the checker's name of kit server ID `id` (`nameV`: `"raft" + id`, `""` for `""`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Name.spec : Prop :=
  ∀ (id : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.Name)) (Val #id))
  {{ RET #(nameV id); True }}

end spec

end Perennial
