/-
`(*stringSliceValue).String()`: some text; reads the value, the variable it points to and the strings (`writeAsCSV`'s scope).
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
abbrev pflag.stringSliceValue.String.spec : Prop :=
  ∀ (q p : Loc) (sl : GoSlice) (vs : List GoString) (dq : DFrac) (b : Bool) (hv : csv.fits vs 4096),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.pflag ∗ q ↦ _root_.Perennial.github_com.spf13.pflag.stringSliceValue.mk p b ∗ p ↦ sl ∗ sl ↦*{dq} vs }}
    (App (Val (q @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.stringSliceValue.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; q ↦ _root_.Perennial.github_com.spf13.pflag.stringSliceValue.mk p b ∗ p ↦ sl ∗ sl ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
