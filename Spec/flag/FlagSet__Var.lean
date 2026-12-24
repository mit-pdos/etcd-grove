/-
`(*FlagSet).Var(value, name, usage)` registers a flag: `value.String()` gives its default text, and the new
`Flag` joins the set. It panics on a name that begins with `-`, has a `=`, or is registered already: the two
premises. The value stays its owner's: `P` is whatever its `String` needs, given back.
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
abbrev flag.FlagSet.Var.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (value : GoInterface) (name usage text : GoString) (P : IProp GF),
  flag.nameOk name → name ∉ st.flags.map (·.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ flag.isFlagValue value ∗
      flag.valueString value text P ∗ P }}
    (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Var")) (Val #value)) (Val #name)) (Val #usage))
  {{ RET #(); flag.ownFlagSet f (st.add ⟨name, usage, value, text⟩) ∗ P }}

/-- `Var` of a value whose text is not known: some text with `T` (`valueText`). `Var.spec` is its case of one text. -/
abbrev flag.FlagSet.Var.specText : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (value : GoInterface) (name usage : GoString) (T : GoString → Prop) (P : IProp GF),
  flag.nameOk name → name ∉ st.flags.map (·.Name') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ flag.isFlagValue value ∗
      flag.valueText value T P ∗ P }}
    (App (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Var")) (Val #value)) (Val #name)) (Val #usage))
  {{ (text : GoString), RET #(); ⌜T text⌝ ∗ flag.ownFlagSet f (st.add ⟨name, usage, value, text⟩) ∗ P }}

end spec

end EtcdGrove
end Perennial
