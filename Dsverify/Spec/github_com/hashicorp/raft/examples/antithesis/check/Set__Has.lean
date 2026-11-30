/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `x \in s`: `SSet.has`.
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

/-- `x \in s`: `SSet.has`. -/
abbrev Set.Has.spec : Prop :=
  ∀ (sl : GoSlice) (xs : SSet) (x : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl xs }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.Set'.ty @!! go!"Has")) (Val #x))
  {{ RET #(SSet.has xs x); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
