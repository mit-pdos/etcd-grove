/-
`(*FlagSet).Set(name, value)` on a registered flag whose value accepts the text (`valueSet`): the value's `Set` ran
once, the flag counts as set, and the error is nil. (A scope restriction: an unregistered name and a `Set` that
fails return an error; no caller verified here gets there.)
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
abbrev flag.FlagSet.Set.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (s : GoString) (P Q : IProp GF),
  fl ∈ st.flags →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ flag.valueSet fl.Value' s P Q ∗ P }}
    (App (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Set")) (Val #fl.Name')) (Val #s))
  {{ RET #(GoInterface.nil); flag.ownFlagSet f (st.setAll [fl.Name']) ∗ Q }}

end spec

end EtcdGrove
end Perennial
