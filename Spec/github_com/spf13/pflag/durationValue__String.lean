/-
`(*durationValue).String()`: some text; reads the variable.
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
abbrev pflag.durationValue.String.spec : Prop :=
  ∀ (p : Loc) (v : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.pflag ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.durationValue.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; p ↦ v }}

end spec

end EtcdGrove
end Perennial
