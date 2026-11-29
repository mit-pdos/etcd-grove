/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `a = b` on entry sequences: `entriesEqual`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `a = b` on entry sequences: `entriesEqual`. -/
abbrev EntriesEqual.spec : Prop :=
  ∀ (al : GoSlice) (a : List Entry) (bl : GoSlice) (b : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO al a ∗
      logRO bl b }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual)) (Val #al)) (Val #bl))
  {{ RET #(entriesEqual a b); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
