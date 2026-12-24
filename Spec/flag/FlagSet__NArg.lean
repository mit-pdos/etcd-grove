/-
`(*FlagSet).NArg()`: the number of arguments left after the flags.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flag.FlagSet.NArg.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"NArg")) (Val #()))
  {{ RET #(W64 st.args.length); flag.ownFlagSet f st }}

end spec

end EtcdGrove
end Perennial
