/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 378-379 `Installable(m)`: `installable`.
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

/-- M 378-379 `Installable(m)`: `installable`. -/
abbrev Installable.spec : Prop :=
  ∀ (g : G.Fact) (m : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      factRO g m }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Installable)) (Val #g))
  {{ RET #(installable m); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
