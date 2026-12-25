/-
`(*FlagSet).VarP(value, name, "", usage)`: `VarPF` without its result.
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
abbrev pflag.FlagSet.VarP.spec : Prop :=
  ∀ (f : Loc) (names : List GoString) (value : GoInterface) (name usage : GoString) (P : IProp GF) (hf : name ∉ names),
  {{ pflag.ownFlagSet (GF := GF) f names ∗ pflag.valueOk value P ∗ P }}
    (App (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.FlagSet.ty @!! go!"VarP")) (Val #value)) (Val #name)) (Val #go!"")) (Val #usage))
  {{ RET #(); pflag.ownFlagSet f (names ++ [name]) ∗ P }}

end spec

end EtcdGrove
end Perennial
