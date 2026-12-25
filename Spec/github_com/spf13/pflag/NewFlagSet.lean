/-
`NewFlagSet(name, errorHandling)`: a new flag set with no flags.
(Neither argument shows in the state: only failing paths read them.)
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
abbrev pflag.NewFlagSet.spec : Prop :=
  ∀ (name : GoString) (eh : w64),
  {{ (True : IProp GF) }}
    (App (App (Val (@! _root_.Perennial.github_com.spf13.pflag.NewFlagSet)) (Val #name)) (Val #eh))
  {{ (f : Loc), RET #f; ⌜f ≠ null⌝ ∗ pflag.ownFlagSet f [] }}

end spec

end EtcdGrove
end Perennial
