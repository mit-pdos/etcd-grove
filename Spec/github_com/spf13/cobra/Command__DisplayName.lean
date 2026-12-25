/-
`(*Command).DisplayName()`, for a command without annotations: `Name()`.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.github_com.spf13.cobra.Defs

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
variable [package_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- See the file header. -/
abbrev cobra.Command.DisplayName.spec : Prop :=
  ∀ (c : Loc) (v : _root_.Perennial.github_com.spf13.cobra.Command) (hv : cobra.commandOk v),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ c ↦ v }}
    (App (Val (c @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty @!! go!"DisplayName")) (Val #()))
  {{ (s : GoString), RET #s; c ↦ v }}

end spec

end EtcdGrove
end Perennial
