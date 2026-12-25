/-
`(*FlagSet).normalizeFlagName(name)`: the name itself, since the set has no normalization function.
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
abbrev pflag.FlagSet.normalizeFlagName.spec : Prop :=
  ∀ (f : Loc) (names : List GoString) (name : GoString),
  {{ pflag.ownFlagSet (GF := GF) f names }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.FlagSet.ty @!! go!"normalizeFlagName")) (Val #name))
  {{ RET #name; pflag.ownFlagSet f names }}

end spec

end EtcdGrove
end Perennial
