/-
The pin gate's own tests (`etc/pin-check.py --selftest`, run by `etc/gates.sh`): each axiom below is
walked by `etc/PinCheck.lean --test=` and its findings (`concl` rows: `unpinned`, `dyn`, `dyn-cb`)
compared with its name:

- `clear_*`: no finding;
- `flag_<M>_*`: a `dyn`/`dyn-cb` finding for the interface method `.M` (other findings allowed).

The `flag_` axioms are the negative tests of the rules that clear rows: each is a `clear_` axiom with
the one thing changed that makes the rule inapplicable (no class fixing the entry or the method set,
no fact, a fact about another variable, a fact out of scope, a guard the method set does not decide;
for G-3, a type fact in one disjunct only or on a sibling wand's left side).
Not part of the lakefile; never imported. These axioms are tests of the tool, not assumptions.
-/
import Perennial.Proof.errors.Base
import Spec.fmt.ErrorfWrap

noncomputable section

namespace Perennial
namespace PinTest

open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `ei.Error()` returns (a method claim of the `GoInterfaceOk` bound inside). -/
def errMethod (ei : GoInterfaceOk) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, ▷ (∀ s : GoString, Φ #s) -∗
      WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }}))

/-- The `errStrOk` shape: `∃ ei, ⌜e = ok ei⌝ ∗ …`. -/
def errSaysEx (e : GoInterface) : IProp GF :=
  iprop(∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗ errMethod ei)

/-- The `statusErrOk` shape: `□ ∀ ei, ⌜e = ok ei⌝ → …`. -/
def errSaysAll (e : GoInterface) : IProp GF :=
  iprop(□ ∀ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ → errMethod ei)

/-- The `fmtErrorOkOrNil` shape: a `match`. -/
def errSaysMatch : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ei => errMethod ei

abbrev esTy : go.GoType := go.PointerType errors.errorString.ty
abbrev unknownTy : go.GoType := go.PointerType (go.GoType.Named go!"pintest.T" [])
abbrev isSig : go.signature := go.Signature [go.error] false [go.bool]

/-! ### G-1: a type fact on a `GoInterface` reaches the predicate binding its `GoInterfaceOk` -/

axiom clear_g1_exists [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, ∃ l : Loc, ⌜err = interface.mkOk esTy #l⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

axiom clear_g1_forall [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, ∃ l : Loc, ⌜err = interface.mkOk esTy #l⌝ ∗ errSaysAll (GF := GF) err) : IProp GF)

axiom clear_g1_match [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, ∃ l : Loc, ⌜err = interface.mkOk esTy #l⌝ ∗ errSaysMatch (GF := GF) err) : IProp GF)

axiom clear_g1_okty [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (y : GoInterfaceOk), ⌜err = GoInterface.ok y ∧ y.ty = esTy⌝ ∗
    errSaysEx (GF := GF) err) : IProp GF)

axiom clear_g1_wandleft [errors.Assumptions] (err : GoInterface) (l : Loc) :
  ⊢ (iprop(⌜err = interface.mkOk esTy #l⌝ -∗ errSaysAll (GF := GF) err) : IProp GF)

/-- no class pins `*errors.errorString.Error`: the typed entry is unpinned, the row stays -/
axiom flag_Error_g1_noclass :
  ⊢ (iprop(∃ err : GoInterface, ∃ l : Loc, ⌜err = interface.mkOk esTy #l⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

/-- no type fact -/
axiom flag_Error_g1_nofact [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, errSaysEx (GF := GF) err) : IProp GF)

/-- the fact is about another variable -/
axiom flag_Error_g1_othervar [errors.Assumptions] :
  ⊢ (iprop(∃ (err err2 : GoInterface) (l : Loc), ⌜err2 = interface.mkOk esTy #l⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

/-- the fact holds in one alternative only -/
axiom flag_Error_g1_disj [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (l : Loc), ⌜err = interface.mkOk esTy #l ∨ True⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

/-- the fact is out of scope (inside a wand's left side beside the claim) -/
axiom flag_Error_g1_scope [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (l : Loc), (⌜err = interface.mkOk esTy #l⌝ -∗ emp) ∗ errSaysEx (GF := GF) err) : IProp GF)

/-- `err = ok y` with no type for `y`: nothing learnt -/
axiom flag_Error_g1_okuntyped [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (y : GoInterfaceOk), ⌜err = GoInterface.ok y⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

/-- the type is an unknown one, whose `Error` no class pins -/
axiom flag_Error_g1_unknownty [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (l : Loc), ⌜err = interface.mkOk unknownTy #l⌝ ∗ errSaysEx (GF := GF) err) : IProp GF)

/-! ### G-2: a method under a method-set guard the type's exact method set decides false -/

axiom clear_g2_walknode [errors.Assumptions] (S : GoError → Prop) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) (l : Loc) :
  ⊢ (iprop(errors.errorWalkNode (GF := GF) S I U target (interface.mk esTy #l)) : IProp GF)

axiom clear_g2_walknode_fact [errors.Assumptions] (S : GoError → Prop) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ ii : GoInterfaceOk, ⌜ii.ty = esTy⌝ ∗ errors.errorWalkNode (GF := GF) S I U target ii) : IProp GF)

axiom clear_g2_imp [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜ii.ty = esTy⌝ -∗ ⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-- no class fixes `*errors.errorString`'s method set -/
axiom flag_Is_g2_noclass (S : GoError → Prop) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) (l : Loc) :
  ⊢ (iprop(errors.errorWalkNode (GF := GF) S I U target (interface.mk esTy #l)) : IProp GF)

/-- a type no class gives a method set of -/
axiom flag_Unwrap_g2_unknownty [errors.Assumptions] (S : GoError → Prop) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) (l : Loc) :
  ⊢ (iprop(errors.errorWalkNode (GF := GF) S I U target (interface.mk unknownTy #l)) : IProp GF)

/-- the receiver's type is not fixed -/
axiom flag_Is_g2_untyped [errors.Assumptions] (S : GoError → Prop) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ ii : GoInterfaceOk, errors.errorWalkNode (GF := GF) S I U target ii) : IProp GF)

/-- the guard names a method the type has (`Error`), not the one claimed -/
axiom flag_Is_g2_present [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜ii.ty = esTy⌝ -∗
    ⌜methodSet ii.ty !! go!"Error" = some (go.Signature [] false [go.string])⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-- a guard of another form (`= none`) is not decided -/
axiom flag_Is_g2_none [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜ii.ty = esTy⌝ -∗ ⌜methodSet ii.ty !! go!"Is" = none⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-! ### G-3: a held method-set condition contradicted by a type fact found later on the path -/

abbrev unwrapSig : go.signature := go.Signature [] false [go.error]

/-- the guard comes first, the type fact later (an inner wand's left side): `grpcErrMethodsOk`'s shape -/
axiom clear_g3_later [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗ ⌜ii.ty = esTy⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-- the type fact comes from one alternative of a disjunction on the path (`descIs`'s shape): that
alternative pruned, the other has no method claim -/
axiom clear_g3_disjpath [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗
    ((⌜ii.ty = esTy⌝ ∗ WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) ∨ emp)) : IProp GF)

/-- `fmt.wrapErrIs`, which asserts `methodSet ii.ty !! "Unwrap" = some _`, of an `ii` of type
`*errors.errorString` (no `Unwrap`): the scope is contradictory -/
axiom clear_g3_wraperr [errors.Assumptions] :
  ⊢ (iprop(∃ (ii : GoInterfaceOk) (inner : GoInterface) (pre : GoString), ⌜ii.ty = esTy⌝ ∗
    EtcdGrove.fmt.wrapErrIs (GF := GF) ii inner pre) : IProp GF)

/-- the type fact holds in one disjunct only, beside the guarded claim: the other path stays -/
axiom flag_Is_g3_disj [errors.Assumptions] :
  ⊢ (iprop(∃ ii : GoInterfaceOk, (⌜ii.ty = esTy⌝ ∨ emp) ∗ (⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }})) : IProp GF)

/-- the type fact is on the left side of a sibling wand: not in force -/
axiom flag_Is_g3_wandside [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗
    ((⌜ii.ty = esTy⌝ -∗ emp) ∗ WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }})) : IProp GF)

/-- the held condition names a method the type has (`Error`) -/
axiom flag_Is_g3_present [errors.Assumptions] :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜methodSet ii.ty !! go!"Error" = some (go.Signature [] false [go.string])⌝ -∗
    ⌜ii.ty = esTy⌝ -∗ WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-- no class fixes `*errors.errorString`'s method set -/
axiom flag_Is_g3_noclass :
  ⊢ (iprop(∀ ii : GoInterfaceOk, ⌜methodSet ii.ty !! go!"Is" = some isSig⌝ -∗ ⌜ii.ty = esTy⌝ -∗
    WP (App (Val #(methods ii.ty go!"Is" ii.v)) (Val #())) {{ fun _ => iprop(True) }}) : IProp GF)

/-- `fmt.wrapErrIs` of an `ii` whose type is not fixed: its `Unwrap` claim stays -/
axiom flag_Unwrap_g3_wraperr_untyped [errors.Assumptions] :
  ⊢ (iprop(∃ (ii : GoInterfaceOk) (inner : GoInterface) (pre : GoString),
    EtcdGrove.fmt.wrapErrIs (GF := GF) ii inner pre) : IProp GF)

end PinTest
end Perennial
