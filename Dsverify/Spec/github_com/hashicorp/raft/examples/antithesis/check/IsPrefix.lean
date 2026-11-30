/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 72 `IsPrefix(a, b)`: `isPrefix`.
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

/-- M 72 `IsPrefix(a, b)`: `isPrefix`. -/
abbrev IsPrefix.spec : Prop :=
  ∀ (al : GoSlice) (a : List Entry) (bl : GoSlice) (b : List Entry) (r : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO al a ∗
      logRO bl b ∗
      ⌜isPrefix a b = .ok r⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.IsPrefix)) (Val #al)) (Val #bl))
  {{ RET #r; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
