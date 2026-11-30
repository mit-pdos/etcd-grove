/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The checker at `Init0` (no verdict).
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

/-- The checker at `Init0` (no verdict). -/
abbrev NewChecker.spec : Prop :=
  ∀ (cp : Loc) (cfg : Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      configRO cp cfg ∗
      ⌜Config.Bounded cfg⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.NewChecker)) (Val #cp))
  {{ (p : Loc), RET #p; checkerOwn p { state := init0 cfg } }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
