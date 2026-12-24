/-
`(*FlagSet).Args()`: the arguments left after the flags, in a slice nothing writes any more.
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
abbrev flag.FlagSet.Args.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Args")) (Val #()))
  {{ (sl : GoSlice), RET #sl; flag.ownFlagSet f st ∗ sl ↦*□ st.args }}

end spec

end EtcdGrove
end Perennial
