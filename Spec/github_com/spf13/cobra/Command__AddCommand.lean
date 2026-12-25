/-
`(*Command).AddCommand(x)`, for one command `x` and a command `c` without a parent: `x`'s parent is now `c`. (That `x ≠ c`, or Go panics, comes
from owning both.)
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
abbrev cobra.Command.AddCommand.spec : Prop :=
  ∀ (c x px : Loc) (sl : GoSlice) (names names' : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ sl ↦* [x] ∗ cobra.ownCommand c names null ∗ cobra.ownCommand x names' px }}
    (App (Val (c @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty @!! go!"AddCommand")) (Val #sl))
  {{ RET #(); cobra.ownCommand c names null ∗ cobra.ownCommand x names' c }}

end spec

end EtcdGrove
end Perennial
