/-
`(*FlagSet).parseOne()`, one step of `Parse`: on a first argument `--name=value` of a registered flag that
accepts the value, it sets the flag, drops the argument and returns `true, nil`; when the arguments are
used up or the next one is not a flag, it returns `false, nil` and changes nothing.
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
abbrev flag.FlagSet.parseOne.spec : Prop :=
  (∀ (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (s : GoString) (rest : List GoString)
      (P Q : IProp GF),
    fl ∈ st.flags → fl.Name' ≠ [] → st.args = flag.argText fl.Name' s :: rest →
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗ flag.valueSet fl.Value' s P Q ∗ P }}
      (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"parseOne")) (Val #()))
    {{ RET (PairV #true #(GoInterface.nil));
        flag.ownFlagSet f { st.setAll [fl.Name'] with args := rest } ∗ Q }}) ∧
  (∀ (f : Loc) (st : flag.FlagSetSt), flag.stopsParse st.args →
    {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st }}
      (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"parseOne")) (Val #()))
    {{ RET (PairV #false #(GoInterface.nil)); flag.ownFlagSet f st }})

end spec

end EtcdGrove
end Perennial
