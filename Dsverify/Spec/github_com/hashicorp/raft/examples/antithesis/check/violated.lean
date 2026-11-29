/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The invariants `s` breaks, as TLC reports them: `violated` (Go: `nil` for none).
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

/-- The invariants `s` breaks, as TLC reports them: `violated` (Go: `nil` for none). -/
abbrev violated.spec : Prop :=
  ∀ (p : Loc) (s : State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.violated)) (Val #p))
  {{ (u : GoSlice), RET #u; strsRO u (violated s) ∗ ⌜violated s = [] → u = slice.nil⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
