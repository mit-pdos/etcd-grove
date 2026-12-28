/-
`(*FlagSet).Lookup(name)`: the registered flag of that name (`isFlagPtr`, for good), or nil.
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
abbrev flag.FlagSet.Lookup.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (name : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Lookup")) (Val #name))
  {{ (l : Loc), RET #l; flag.ownFlagSet f st ∗
      match st.flags.find? (fun fl => decide (fl.Name' = name)) with
      | some fl => flag.isFlagPtr l fl
      | none => iprop(⌜l = null⌝) }}

end spec

end EtcdGrove
end Perennial
