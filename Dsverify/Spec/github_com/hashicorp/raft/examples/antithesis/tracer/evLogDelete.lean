/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evLogDelete`'s spec.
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

/-- `evLogDelete(from, to, first)` (`evLogDeleteV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evLogDelete.spec : Prop :=
  ∀ (frm : w64) (to : w64) (first : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evLogDelete)) (Val #frm)) (Val #to)) (Val #first))
  {{ (p : Loc), RET #p; eventOwn p (evLogDeleteV frm to first) }}

end spec

end Perennial
