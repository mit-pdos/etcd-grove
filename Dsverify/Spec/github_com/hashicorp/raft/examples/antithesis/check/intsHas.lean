/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `x \in s` on integers: `intsHas`.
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

/-- `x \in s` on integers: `intsHas`. -/
abbrev intsHas.spec : Prop :=
  ∀ (sl : GoSlice) (xs : List Int) (x : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      intsRO sl xs }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.intsHas)) (Val #sl)) (Val #x))
  {{ RET #(intsHas xs (sint.Z x)); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
