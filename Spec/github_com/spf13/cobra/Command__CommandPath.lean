/-
`(*Command).CommandPath()`: the names from the root command to this one (the spec says only: some text), for a command without annotations
and with at most one command above it.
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
abbrev cobra.Command.CommandPath.spec : Prop :=
  ∀ (x : Loc) (w : _root_.Perennial.github_com.spf13.cobra.Command) (up : Option (Loc × _root_.Perennial.github_com.spf13.cobra.Command)) (hw : cobra.commandOk w),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ x ↦ w ∗ cobra.ownParent w.parent' up }}
    (App (Val (x @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty @!! go!"CommandPath")) (Val #()))
  {{ (s : GoString), RET #s; x ↦ w ∗ cobra.ownParent w.parent' up }}

end spec

end EtcdGrove
end Perennial
