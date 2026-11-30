/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 98-100, `Recovered`'s conjuncts before its LET: `recoveredHead`, where defined.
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

/-- B 98-100, `Recovered`'s conjuncts before its LET: `recoveredHead`, where defined. -/
abbrev recoveredHead.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (t vt : w64) (vf : Str) (snl : GoSlice) (sn : List Entry) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev ∗
      logRO snl sn ∗
      ⌜recoveredHead ev (sint.Z t) (sint.Z vt) vf sn = .ok b⌝ }}
    (App (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.recoveredHead)) (Val #e)) (Val #t)) (Val #vt)) (Val #vf)) (Val #snl))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
