/-
`(*FlagSet).Parse(arguments)` on arguments `--name=value`, each for a registered flag that accepts its value
(`valueSets`), followed by arguments that are not flags (`rest`, often empty): each value's `Set` ran once, in
order, no other value was touched, the flags named count as set, `Args` is `rest`, and the error is nil. The
caller's resources go through a chain `P 0`, `P 1`, ...: a flag may be given twice and two flags may share
state. (`flag.valueSets_each`, `Proof/flag/ParseEach.lean`: the same with one pre and one post per argument.)

The premise on the arguments is a scope restriction: `-name=value`, `--name value`, `--flag` for a boolean and
`--` are not covered, nor are the errors.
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
abbrev flag.FlagSet.Parse.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (arguments : GoSlice) (sets : List (GoString × GoString))
    (rest : List GoString) (P : Nat → IProp GF),
  flag.stopsParse rest →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ flag.ownFlagSet f st ∗
      arguments ↦*□ (sets.map (fun a => flag.argText a.1 a.2) ++ rest) ∗
      flag.valueSets st.flags P sets ∗ P 0 }}
    (App (Val (f @!! go.GoType.PointerType _root_.Perennial.flag.FlagSet.ty @!! go!"Parse")) (Val #arguments))
  {{ RET #(GoInterface.nil);
      flag.ownFlagSet f { st.setAll (sets.map Prod.fst) with args := rest, parsed := true } ∗
      P sets.length }}

end spec

end EtcdGrove
end Perennial
