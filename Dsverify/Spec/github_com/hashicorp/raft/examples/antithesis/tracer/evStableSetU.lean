/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evStableSetU`'s spec.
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

/-- `evStableSetU(key, v)` (`evStableSetUV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evStableSetU.spec : Prop :=
  ∀ (key : GoString) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evStableSetU)) (Val #key)) (Val #v))
  {{ (p : Loc), RET #p; eventOwn p (evStableSetUV key v) }}

end spec

end Perennial
