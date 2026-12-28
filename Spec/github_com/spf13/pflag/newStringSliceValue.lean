/-
`newStringSliceValue(v, p)`: stores `v` in the variable at `p`, and returns a new value that points to it.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.github_com.spf13.pflag.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- See the file header. -/
abbrev pflag.newStringSliceValue.spec : Prop :=
  ∀ (sl : GoSlice) (p : Loc) (v0 : GoSlice),
  {{ (p ↦ v0 : IProp GF) }}
    (App (App (Val (@! _root_.Perennial.github_com.spf13.pflag.newStringSliceValue)) (Val #sl)) (Val #p))
  {{ (q : Loc), RET #q; q ↦ _root_.Perennial.github_com.spf13.pflag.stringSliceValue.mk p false ∗ p ↦ sl }}

end spec

end EtcdGrove
end Perennial
