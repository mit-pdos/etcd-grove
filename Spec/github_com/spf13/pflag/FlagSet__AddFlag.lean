/-
`(*FlagSet).AddFlag(flag)`, for a flag without a shorthand whose name is new in the set (Go panics on a name
that is there): adds it to the set.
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
abbrev pflag.FlagSet.AddFlag.spec : Prop :=
  ∀ (f fl : Loc) (names : List GoString) (v : _root_.Perennial.github_com.spf13.pflag.Flag) (hs : v.Shorthand' = go!"") (hf : v.Name' ∉ names),
  {{ pflag.ownFlagSet (GF := GF) f names ∗ fl ↦ v }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.FlagSet.ty @!! go!"AddFlag")) (Val #fl))
  {{ RET #(); pflag.ownFlagSet f (names ++ [v.Name']) ∗ fl ↦ v }}

end spec

end EtcdGrove
end Perennial
