/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The configuration with the given servers: `newConfig`.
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

/-- The configuration with the given servers: `newConfig`. -/
abbrev NewConfig.spec : Prop :=
  ∀ (sl : GoSlice) (servers : List Str) (nilID : Str) (preVote snapshots : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl servers ∗
      ⌜(servers.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.NewConfig)) (Val #sl)) (Val #nilID)) (Val #preVote)) (Val #snapshots))
  {{ (p : Loc), RET #p; configRO p (newConfig servers nilID preVote snapshots) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
