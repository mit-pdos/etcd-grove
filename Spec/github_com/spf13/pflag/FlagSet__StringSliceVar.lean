/-
`(*FlagSet).StringSliceVar(p, name, v, usage)`, for a new name and a default within `writeAsCSV`'s scope: adds a flag that keeps its value
in the variable at `p`, set to `v`. The variable and the strings stay the caller's.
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
abbrev pflag.FlagSet.StringSliceVar.spec : Prop :=
  ∀ (f : Loc) (names : List GoString) (p : Loc) (name usage : GoString) (sl v0 : GoSlice) (vs : List GoString) (dq : DFrac) (hf : name ∉ names) (hv : csv.fits vs 4096),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.pflag ∗ pflag.ownFlagSet (GF := GF) f names ∗ p ↦ v0 ∗ sl ↦*{dq} vs }}
    (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.FlagSet.ty @!! go!"StringSliceVar")) (Val #p)) (Val #name)) (Val #sl)) (Val #usage))
  {{ RET #(); pflag.ownFlagSet f (names ++ [name]) ∗ p ↦ sl ∗ sl ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
