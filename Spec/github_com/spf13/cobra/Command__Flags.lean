/-
`(*Command).Flags()`: the command's flag set, made on the first call. The set is lent: with the set back, under whatever names, the
command has these.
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
abbrev cobra.Command.Flags.spec : Prop :=
  ∀ (c : Loc) (names : List GoString) (parent : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.spf13.cobra ∗ cobra.ownCommand c names parent }}
    (App (Val (c @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.cobra.Command.ty @!! go!"Flags")) (Val #()))
  {{ (f : Loc), RET #f; pflag.ownFlagSet f names ∗ (∀ names', pflag.ownFlagSet f names' -∗ cobra.ownCommand c names' parent) }}

end spec

end EtcdGrove
end Perennial
