/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 715-727 with M 77-95 `Init`: `init0`, owned.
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

/-- B 715-727 with M 77-95 `Init`: `init0`, owned. -/
abbrev Init0.spec : Prop :=
  ∀ (cp : Loc) (cfg : Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      configRO cp cfg ∗
      ⌜Config.Bounded cfg⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Init0)) (Val #cp))
  {{ (p : Loc), RET #p; stateOwn p (init0 cfg) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
