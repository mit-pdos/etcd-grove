/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `SetRemove(s, x)`: `setRemove` (a new slice, or `s` itself).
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

/-- `SetRemove(s, x)`: `setRemove` (a new slice, or `s` itself). -/
abbrev SetRemove.spec : Prop :=
  ∀ (sl : GoSlice) (xs : SSet) (x : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl xs ∗
      ⌜(xs.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.SetRemove)) (Val #sl)) (Val #x))
  {{ (u : GoSlice), RET #u; strsRO u (setRemove xs x) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
