/-
`(*FlagSet).SetOutput(w)`: sets where errors are printed, which the state does not say.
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
abbrev pflag.FlagSet.SetOutput.spec : Prop :=
  ∀ (f : Loc) (names : List GoString) (w : GoInterface),
  {{ pflag.ownFlagSet (GF := GF) f names }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.FlagSet.ty @!! go!"SetOutput")) (Val #w))
  {{ RET #(); pflag.ownFlagSet f names }}

end spec

end EtcdGrove
end Perennial
