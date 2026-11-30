/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The configuration of a binding `.cfg` file, nil for another name: `configByName`.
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

/-- The configuration of a binding `.cfg` file, nil for another name: `configByName`. -/
abbrev ConfigByName.spec : Prop :=
  ∀ (name : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.ConfigByName)) (Val #name))
  {{ (p : Loc), RET #p; configPtrRO p (configByName name) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
