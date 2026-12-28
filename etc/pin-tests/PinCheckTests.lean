/-
The pin gate's own tests (`etc/pin-check.py --selftest`, run by `etc/gates.sh`): each axiom below is
walked by `etc/PinCheck.lean --test=` and its findings (`concl` rows: `unpinned`, `dyn`, `dyn-cb`)
compared with its name:

- `clear_*`: no finding;
- `flag_<M>_*`: a `dyn`/`dyn-cb` finding for the interface method `.M` (other findings allowed);
- `unpin_*`: an `unpinned` finding and no `dyn`;
- `closure_*`: a finding of the translate-closure rule (`closure`), and none with `--no-closure`;
- `cs_<M>_*`: a `cs` finding (G-8) for `.M`, and no `dyn`/`dyn-cb` one; the predicate some name is
  checked too (`etc/pin-check.py`, `CS_WANT_VIA`).
- `ireach_*`: an `interp-reach` finding (G-6: reaches an interpreted opaque only through definitions,
  without a witness).

G-6 (shared interpretations): `flag_<M>_g6u_*` with `--no-unit` has no finding; the rejection reasons
and the `interpUnit`/`interpBad` records of some are checked too (`etc/pin-check.py`, `G6_WANT`).

Controls (`etc/pin-check.py --selftest`): `clear_g1_*` with `--no-tyeq`/`--no-subst` and `clear_g2_*`
with `--no-msguard` have a `dyn` finding; `flag_<M>_ul_*` with `--no-uly-iface` an `unpinned` one and
no `dyn`; `closure_*` with `--no-closure` none; `clear_g7_*` with `--no-treetypes` a `dyn` finding;
`cs_*` with `--no-cs` a `dyn`/`dyn-cb` finding.

The `flag_` axioms are the negative tests of the rules that clear rows: each is a `clear_` axiom with
the one thing changed that makes the rule inapplicable (no class fixing the entry or the method set,
no fact, a fact about another variable, a fact out of scope, a guard the method set does not decide;
for G-3, a type fact in one disjunct only or on a sibling wand's left side; for G-7, a `TreeTypes` fact
in one disjunct only, on a sibling wand's left side, about another predicate or over a list that is not
a literal, or a type of the list whose method set no class fixes; for G-8, a method outside the marker;
for G-5, an `ExtSemantics`
declared outside an extension's module, or a table claim beside the semantics; for the witness
restriction, a witness that replaces an opaque predicate).
Not part of the lakefile; never imported. These axioms are tests of the tool, not assumptions.
-/
import Perennial.Proof.errors.Base
import Spec.fmt.ErrorfWrap
import Perennial.GooseLang.Ext.Reflect.Impl

noncomputable section

namespace Perennial

namespace PinTest

open Iris Iris.BI

/-! Sealed predicates for G-6's tests (declared before the section's variables, so that their types
and their interpretations' take no section instance): `g6P`, `g6Q`, `g6R`, `g6U`, `g6V` with an
interpretation, `g6S` with a `g6S.interp` of another type, `g6T` with none; `g6PDef` reaches `g6P`
through its body. -/

opaque g6P : Nat → Prop
/-- `g6P n` means that `n` is itself (a test interpretation) -/
def g6P.interp : Nat → Prop := fun n => n = n
opaque g6Q : Nat → Prop
def g6Q.interp : Nat → Prop := fun n => n = n
opaque g6R : Nat → Prop
def g6R.interp : Nat → Prop := fun n => n = n
opaque g6S : Nat → Prop
def g6S.interp (_ : Bool) : Nat → Prop := fun n => n = n
opaque g6T : Nat → Prop
opaque g6U : Nat → Prop
def g6U.interp : Nat → Prop := fun n => n = n
opaque g6V : Nat → Prop
def g6V.interp : Nat → Prop := fun n => n = n
def g6PDef (n : Nat) : Prop := g6P n

/-! G-6, interpretations depending on opaques (#94 7776002453 ruling 3): `g6W.interp` names `g6X`,
which has no interpretation; `g6W2.interp` reaches it through a definition; `g6Y.interp` names `g6Z`,
whose interpretation is a unit; `g6C1.interp` and `g6C2.interp` name each other's opaque. -/

opaque g6X : Nat → Prop
def g6XDef (n : Nat) : Prop := g6X n
opaque g6W : Nat → Prop
def g6W.interp : Nat → Prop := fun n => g6X n
opaque g6W2 : Nat → Prop
def g6W2.interp : Nat → Prop := fun n => g6XDef n
opaque g6Z : Nat → Prop
def g6Z.interp : Nat → Prop := fun n => n = n
opaque g6Y : Nat → Prop
def g6Y.interp : Nat → Prop := fun n => g6Z n ∧ n = n
opaque g6C1 : Nat → Prop
opaque g6C2 : Nat → Prop
def g6C1.interp : Nat → Prop := fun n => g6C2 n
def g6C2.interp : Nat → Prop := fun n => g6C1 n
/-- the QuePaxa registry's shape: `g6Reg.interp` returns the record `g6Rec`, which the axioms naming
`g6Reg` name too, and whose body names an opaque without interpretation (`g6Tag`, an address tag) -/
opaque g6Tag : Nat → Nat
def g6Rec : Nat := g6Tag 0
opaque g6Reg : Nat → Option Nat
def g6Reg.interp : Nat → Option Nat := fun n => if n = 0 then some g6Rec else none

/-- G-6: an axiom naming `g6P` with no finding (its witness, keeping `g6P`, is looked for all the same:
it is part of `g6P`'s unit; here, so that the theorem takes no section instance) -/
axiom clear_g6_nodyn : ∀ n : Nat, g6P n → n = n
theorem clear_g6_nodyn_witness : ∀ n : Nat, g6P n → n = n := fun _ _ => rfl
/-- G-6, axioms reaching `g6P` only through a definition (#94 7776002453 ruling 1): without a witness,
an `interp-reach` finding (`ireach_`); with one (which keeps `g6P`, so holds for every reading), none -/
axiom ireach_g6_reach : ∀ n : Nat, g6PDef (n + 1) → n = n
axiom clear_g6_reachw : ∀ n : Nat, g6PDef n → n = n
theorem clear_g6_reachw_witness : ∀ n : Nat, g6PDef n → n = n := fun _ _ => rfl
/- ... and one reaching it only through an opaque's type (#94 7786436695): `g6Hide`, the shape of
`irreducible_def`, hides `g6PDef` behind an opaque whose type carries it, so `g6Hide.1` is provably
`g6PDef`. `g6HideP` reads it with a primitive projection (`Expr.proj`, as definitions made by tactics
can hold), which names neither `Subtype.val` nor its predicate: its value names `g6Hide` alone, so
only `g6Hide`'s type leads to `g6PDef`. Without a witness, an `interp-reach` finding. -/
opaque g6Hide : {p : Nat → Prop // p = g6PDef} := ⟨g6PDef, rfl⟩
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let hideP : DefinitionVal := {
    name := `Perennial.PinTest.g6HideP
    levelParams := []
    type := .forallE `n (.const ``Nat []) (.sort .zero) .default
    value := .proj ``Subtype 0 (.const `Perennial.PinTest.g6Hide [])
    hints := .abbrev
    safety := .safe }
  addDecl (.defnDecl hideP)
axiom ireach_g6_hide : ∀ n : Nat, g6HideP (n + 1) → n = n

/-! Functions for the translate-closure rule's tests: `ptop` calls `pmid`, which calls `pleaf`
(translated bodies: definitions outside `TrustedCode`); `popq.impl` an `opaque` body; `pT.M` a method
whose body calls `pleaf`. -/

noncomputable def pleaf [GooseExts] [GoGlobalContext] : GoString := go!"pintest.leaf"
noncomputable def pmid [GooseExts] [GoGlobalContext] : GoString := go!"pintest.mid"
noncomputable def ptop [GooseExts] [GoGlobalContext] : GoString := go!"pintest.top"
noncomputable def pleaf.impl [GooseExts] [GoGlobalContext] : val := (LamV "x" (Var "x"))
noncomputable def pmid.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "x" (App (Val (GoInstruction (FuncResolve pleaf []))) (Var "x")))
noncomputable def ptop.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "x" (App (Val (GoInstruction (FuncResolve pmid []))) (Var "x")))
opaque popq.impl [GooseExts] [GoGlobalContext] : val
noncomputable def pT.ty [GooseExts] [GoGlobalContext] : go.GoType := go.GoType.Named go!"pintest.T" []
noncomputable def pT.M.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "r" (LamV "x" (App (Val (GoInstruction (FuncResolve pleaf []))) (Var "x"))))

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

/-! ### Named interface types: `MethodResolve` on a type a class gives an interface underlying type -/

abbrev ifTy : go.GoType := go.GoType.Named go!"pintest.I" []
abbrev sliceNamedTy : go.GoType := go.GoType.Named go!"pintest.S" []

/-- `reflectlite.Type`'s underlying type (an interface) is fixed by `«Type».TypeAssumptions`, inside
`reflectlite.Assumptions`: the call is a dynamic dispatch (the `errors` initializer's `.Elem()`) -/
axiom flag_Elem_ul_class [internal.reflectlite.Assumptions] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve internal.reflectlite.Type'.ty go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the underlying-type fact as the axiom's own class -/
axiom flag_Elem_ul_direct [go.UnderlyingDirectedEq ifTy (go.GoType.InterfaceType [])] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve ifTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- no class fixes `reflectlite.Type`'s underlying type: the table entry, unpinned -/
axiom unpin_ul_noclass (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve internal.reflectlite.Type'.ty go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the underlying type the class gives is not an interface type -/
axiom unpin_ul_notiface [go.UnderlyingDirectedEq sliceNamedTy (go.GoType.SliceType go.error)] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve sliceNamedTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-! #### Chains of named types, and generic interface types -/

abbrev chainTy : go.GoType := go.GoType.Named go!"pintest.C" []
abbrev chainTy2 : go.GoType := go.GoType.Named go!"pintest.C2" []
def genTy (a b : go.GoType) : go.GoType := go.GoType.Named go!"pintest.G" [a, b]

/-- `type C I`, `type I interface{}` (`type DepthLoggerV2 internal.DepthLoggerV2`): the chain of facts
gives `C` an interface underlying type -/
axiom flag_Elem_ul_chain [go.UnderlyingDirectedEq chainTy ifTy]
    [go.UnderlyingDirectedEq ifTy (go.GoType.InterfaceType [])] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a chain of two named types (`type C2 C`, `UnderlyingEq` for the second step) -/
axiom flag_Elem_ul_chain2 [go.UnderlyingDirectedEq chainTy2 chainTy] [go.UnderlyingEq chainTy ifTy]
    [go.UnderlyingDirectedEq ifTy (go.GoType.InterfaceType [])] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy2 go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the chain ends at a type the classes give a non-interface underlying type -/
axiom unpin_ul_chain_notiface [go.UnderlyingDirectedEq chainTy sliceNamedTy]
    [go.UnderlyingDirectedEq sliceNamedTy (go.GoType.SliceType go.error)] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the chain ends at a type no class gives an underlying type -/
axiom unpin_ul_chain_open [go.UnderlyingDirectedEq chainTy ifTy] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a step by `IsUnderlying` (`underlying C = I`, the named type itself: no equation of underlying
types) is no edge -/
axiom unpin_ul_chain_isu [go.IsUnderlying chainTy ifTy]
    [go.UnderlyingDirectedEq ifTy (go.GoType.InterfaceType [])] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a cycle of named types, no interface: the walk terminates, the entry stays -/
axiom unpin_ul_chain_cycle [go.UnderlyingDirectedEq chainTy chainTy2]
    [go.UnderlyingDirectedEq chainTy2 chainTy] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Elem"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a generic interface type (`grpc.BidiStreamingClient[Req, Res]`): the `∀` fact's instance at the
call's type arguments -/
axiom flag_Send_ul_gen [∀ a b : go.GoType, go.UnderlyingDirectedEq (genTy a b) (go.GoType.InterfaceType [])]
    (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy ifTy chainTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the same, with type arguments the walk cannot name (a bound variable) -/
axiom flag_Send_ul_genvar [∀ a b : go.GoType, go.UnderlyingDirectedEq (genTy a b) (go.GoType.InterfaceType [])]
    (t : go.GoType) (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy t ifTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a chain ending at a generic interface type's instance (`type C G[I, I]`) -/
axiom flag_Recv_ul_genchain [go.UnderlyingDirectedEq chainTy (genTy ifTy ifTy)]
    [∀ a b : go.GoType, go.UnderlyingDirectedEq (genTy a b) (go.GoType.InterfaceType [])] (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve chainTy go!"Recv"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the `∀` fact covers only the instances with a fixed second argument -/
axiom unpin_ul_gen_partial [∀ a : go.GoType, go.UnderlyingDirectedEq (genTy a ifTy) (go.GoType.InterfaceType [])]
    (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy ifTy chainTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the `∀` fact covers only the instances with equal arguments -/
axiom unpin_ul_gen_diag [∀ a : go.GoType, go.UnderlyingDirectedEq (genTy a a) (go.GoType.InterfaceType [])]
    (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy ifTy chainTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- the generic type's underlying type is not an interface type -/
axiom unpin_ul_gen_notiface [∀ a b : go.GoType, go.UnderlyingDirectedEq (genTy a b) (go.GoType.SliceType a)]
    (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy ifTy chainTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-- a fact under a hypothesis (a class on the type parameters) is not an instance at every argument -/
axiom unpin_ul_gen_cond [∀ a b : go.GoType, [go.NotNamed a] → go.UnderlyingDirectedEq (genTy a b) (go.GoType.InterfaceType [])]
    (v : val) :
  ⊢ (WP (App (App (Val (GoInstruction (MethodResolve (genTy ifTy chainTy) go!"Send"))) (Val v)) (Val #()))
      {{ fun _ => iprop(True) }} : IProp GF)

/-! ### The translate-closure rule: a pinned translated body's callees are pinned too -/

/-- every function of the call graph pinned -/
axiom clear_cl_allpinned [FuncUnfold ptop [] ptop.impl] [FuncUnfold pmid [] pmid.impl]
    [FuncUnfold pleaf [] pleaf.impl] :
  ⊢ (WP (App (Val #(functions ptop [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- `pleaf`, which `pmid`'s body calls, is pinned by no class -/
axiom closure_leaf [FuncUnfold ptop [] ptop.impl] [FuncUnfold pmid [] pmid.impl] :
  ⊢ (WP (App (Val #(functions ptop [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- `pmid`, which `ptop`'s body calls, is pinned by no class (and `pleaf` is not reached) -/
axiom closure_mid [FuncUnfold ptop [] ptop.impl] :
  ⊢ (WP (App (Val #(functions ptop [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- a method pinned to a translated body calling an unpinned function -/
axiom closure_meth [MethodUnfold pT.ty go!"M" pT.M.impl] :
  ⊢ (WP (App (Val #(methods pT.ty go!"M" #())) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- a pin to an `opaque` body: not walked -/
axiom clear_cl_opaque [FuncUnfold ptop [] popq.impl] :
  ⊢ (WP (App (Val #(functions ptop [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- `ptop` itself unpinned: its body is not followed (only the `unpinned` row) -/
axiom unpin_cl_top :
  ⊢ (WP (App (Val #(functions ptop [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-! #### Interface calls inside pinned translated bodies (`dyn-closure`, a report; coordinator-E #94
7780689502 item 2): `pdyn`'s body calls `Close` through an interface type, `pdynN`'s `Flush` on a named type
(`pintest.J`) a class may give an interface underlying type, `pdir`'s `M` directly on `pT` -/

noncomputable def pdyn : GoString := go!"pintest.dyn"
noncomputable def pdyn.impl : val :=
  (LamV "x" (App (App (Val (GoInstruction (MethodResolve (go.GoType.InterfaceType []) go!"Close"))) (Var "x")) (Val #())))
abbrev jTy : go.GoType := go.GoType.Named go!"pintest.J" []
noncomputable def pdynN : GoString := go!"pintest.dynN"
noncomputable def pdynN.impl : val :=
  (LamV "x" (App (App (Val (GoInstruction (MethodResolve jTy go!"Flush"))) (Var "x")) (Val #())))
noncomputable def pdir : GoString := go!"pintest.dir"
noncomputable def pdir.impl : val :=
  (LamV "x" (App (App (Val (GoInstruction (MethodResolve pT.ty go!"M"))) (Var "x")) (Val #())))

/-- a pinned body calling through an interface type: a `dyn-closure` entry `.Close` via `pintest.dyn`,
no finding -/
axiom dyncl_Close_iface [FuncUnfold pdyn [] pdyn.impl] :
  ⊢ (WP (App (Val #(functions pdyn [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- through a named interface type (the named-interface rule, in a body): `pintest.J.Flush` -/
axiom dyncl_Flush_named [FuncUnfold pdynN [] pdynN.impl]
    [go.UnderlyingDirectedEq jTy (go.GoType.InterfaceType [])] :
  ⊢ (WP (App (Val #(functions pdynN [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- the same with no class fixing `pintest.J`'s underlying type: the method is an entry, unpinned
(`closure`), and no `dyn-closure` -/
axiom closure_dyncl_nofact [FuncUnfold pdynN [] pdynN.impl] :
  ⊢ (WP (App (Val #(functions pdynN [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

/-- a direct call of a pinned method: no finding and no `dyn-closure` -/
axiom clear_cl_direct [FuncUnfold pdir [] pdir.impl] [MethodUnfold pT.ty go!"M" pT.M.impl]
    [FuncUnfold pleaf [] pleaf.impl] :
  ⊢ (WP (App (Val #(functions pdir [])) (Val #())) {{ fun _ => iprop(True) }} : IProp GF)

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

/-! ### G-7: a hypothesis `S (ok ii)` split by a `TreeTypes S Ts` fact in force -/

/-- the `errTreeTerm` shape: a tree over a predicate `S` the producer chooses, with its types -/
axiom clear_g7_split [errors.Assumptions] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S [esTy]⌝ ∗ errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- two types, each of whose method set a class fixes (neither has `Is` nor `Unwrap`) -/
axiom clear_g7_two [errors.Assumptions] [go.MethodSetIs unknownTy []] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S [esTy, unknownTy]⌝ ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- `Ts = []`: the hypothesis is false, its scope not walked -/
axiom clear_g7_empty (I : GoInterfaceOk → Bool → Prop) (U : GoInterfaceOk → List GoError → Prop)
    (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S ([] : List go.GoType)⌝ ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- the fact as the axiom's own hypothesis, about its predicate binder -/
axiom clear_g7_hyp [errors.Assumptions] (S : GoError → Prop) (h : errors.TreeTypes S [esTy])
    (I : GoInterfaceOk → Bool → Prop) (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- the hypothesis `S (ok ii)` first, the `TreeTypes` fact later on the path; a typed `Error` the class pins -/
axiom clear_g7_later [errors.Assumptions] :
  ⊢ (iprop(∀ S : GoError → Prop, ∀ ii : GoInterfaceOk, ⌜S (interface.ok ii)⌝ -∗
    ⌜errors.TreeTypes S [esTy]⌝ -∗ errMethod (GF := GF) ii) : IProp GF)

/-- the fact holds in one alternative only: the other path stays -/
axiom flag_Is_g7_disj [errors.Assumptions] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S [esTy] ∨ True⌝ ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- the fact is on the left side of a sibling wand: not in force -/
axiom flag_Is_g7_wandside [errors.Assumptions] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, (⌜errors.TreeTypes S [esTy]⌝ -∗ emp) ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- the fact is about another predicate -/
axiom flag_Is_g7_otherS [errors.Assumptions] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ (S S' : GoError → Prop), ⌜errors.TreeTypes S' [esTy]⌝ ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- the list is not a literal -/
axiom flag_Is_g7_nonlit [errors.Assumptions] (Ts : List go.GoType) (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S Ts⌝ ∗ errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- one type of the list whose method set no class fixes: its alternative stays -/
axiom flag_Is_g7_unknown [errors.Assumptions] (I : GoInterfaceOk → Bool → Prop)
    (U : GoInterfaceOk → List GoError → Prop) (target : GoError) :
  ⊢ (iprop(∃ S : GoError → Prop, ⌜errors.TreeTypes S [esTy, unknownTy]⌝ ∗
    errors.errorWalkTree (GF := GF) S I U target) : IProp GF)

/-- one type of the list whose `Error` no class pins -/
axiom flag_Error_g7_unknown [errors.Assumptions] :
  ⊢ (iprop(∀ S : GoError → Prop, ⌜errors.TreeTypes S [esTy, unknownTy]⌝ -∗ ∀ ii : GoInterfaceOk,
    ⌜S (interface.ok ii)⌝ -∗ errMethod (GF := GF) ii) : IProp GF)

/-! ### G-8: an interface method inside `callerSupplied` is `cs`, naming the predicate -/

/-- a caller-supplied error passed on (the `cs` rows' predicate) -/
def passOn (e : GoInterface) : IProp GF := callerSupplied (errSaysEx (GF := GF) e)

/-- the same, nested in another marked predicate: the innermost names the row -/
def passOnTwice (e : GoInterface) : IProp GF := callerSupplied (passOn (GF := GF) e)

/-- an untyped error passed on: `cs .Error via PinTest.passOn`, not `dyn` -/
axiom cs_Error_g8_untyped [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, passOn (GF := GF) err) : IProp GF)

/-- the marker written in the statement itself: `via -` -/
axiom cs_Error_g8_stmt [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, callerSupplied (errSaysEx (GF := GF) err)) : IProp GF)

/-- nested markers: the innermost (`passOn`'s) names the row -/
axiom cs_Error_g8_nested [errors.Assumptions] :
  ⊢ (iprop(∃ err : GoInterface, passOnTwice (GF := GF) err) : IProp GF)

/-- a typed occurrence whose type is not pinned stays a finding, `cs` -/
axiom cs_Error_g8_typedunpinned :
  ⊢ (iprop(∃ (err : GoInterface) (l : Loc), ⌜err = interface.mkOk esTy #l⌝ ∗ passOn (GF := GF) err) : IProp GF)

/-- a typed occurrence inside the marker, pinned by the class: no finding -/
axiom clear_g8_typed [errors.Assumptions] :
  ⊢ (iprop(∃ (err : GoInterface) (l : Loc), ⌜err = interface.mkOk esTy #l⌝ ∗ passOn (GF := GF) err) : IProp GF)

/-- a producer-side claim outside the marker, beside a passed-on one: still `dyn` -/
axiom flag_Error_g8_outside [errors.Assumptions] :
  ⊢ (iprop(∃ (err err2 : GoInterface), passOn (GF := GF) err ∗ errSaysEx (GF := GF) err2) : IProp GF)

/-! ### G-5: an extension's `ExtSemantics` instance is not unfolded -/

/-- an extension list with the reflection extension, whose step resolves `FuncResolve f ts` for an
`f` it quantifies over (`ReflectOpStep`) -/
@[reducible] def tExts : GooseExts := ⟨[reflectExt]⟩
@[reducible] def tSem : @GooseSemantics tExts := letI := tExts; ⟨(reflect_semantics, ⟨⟩)⟩

axiom clear_g5_reflect : @GooseSemantics.sems tExts tSem = @GooseSemantics.sems tExts tSem

/-- an extension declared here, outside an extension's module, whose step names a function: unfolded,
its entry found -/
def tExtL : GooseExt where
  name := "pintest"
  Val := Empty
  LocalState := Unit
  GlobalState := Unit

def tExtLSem : ExtSemantics tExtL where
  step := fun _ _ _ _ _ _ e' _ _ _ => e' = Val (GoInstruction (FuncResolve go!"pintest.F" []))
  crash _ _ := True

@[reducible] def tExtsL : GooseExts := ⟨[tExtL]⟩
@[reducible] def tSemL : @GooseSemantics tExtsL := letI := tExtsL; ⟨(tExtLSem, ⟨⟩)⟩

axiom unpin_g5_local : @GooseSemantics.sems tExtsL tSemL = @GooseSemantics.sems tExtsL tSemL

/-- the reflection semantics beside a claim about the entry `pintest.G`: the claim is still found -/
axiom unpin_g5_beside (v : val) :
  @GooseSemantics.sems tExts tSem = @GooseSemantics.sems tExts tSem ∧
  (⊢ (iprop(WP (App (Val (GoInstruction (FuncResolve go!"pintest.G" []))) (Val v)) {{ fun _ => iprop(True) }}) : IProp GF))

/-! ### Witnesses replace only function bodies (`val` opaques)

(The axioms take the section's `[GooseSemantics]` explicitly: a theorem includes it, an axiom only
when used, and a witness taking a class its axiom lacks is rejected for that.) -/

opaque wImpl [GooseExts] [GoGlobalContext] : val
opaque wPred : Prop
opaque wPredOf [GooseExts] [GoGlobalContext] : val → Prop

/-- a witness replacing the body `wImpl` -/
axiom clear_w3_val [GooseSemantics] : ∀ ei : GoInterfaceOk, wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True
theorem clear_w3_val_witness : ∀ ei : GoInterfaceOk, (#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True :=
  fun _ => Or.inr trivial

/-- a witness replacing the body and keeping the predicate as it is -/
axiom clear_w3_keep [GooseSemantics] : ∀ ei : GoInterfaceOk, (wPred → wImpl = #(methods ei.ty go!"Error" ei.v)) ∨ True
theorem clear_w3_keep_witness : ∀ ei : GoInterfaceOk, (wPred → (#() : val) = #(methods ei.ty go!"Error" ei.v)) ∨ True :=
  fun _ => Or.inr trivial

/-- the body as an argument of an opaque predicate: replaced there, the predicate kept -/
axiom clear_w3_inner [GooseSemantics] : ∀ ei : GoInterfaceOk, wPredOf wImpl ∨ (#(methods ei.ty go!"Error" ei.v) = #(methods ei.ty go!"Error" ei.v))
theorem clear_w3_inner_witness : ∀ ei : GoInterfaceOk, wPredOf (#() : val) ∨ (#(methods ei.ty go!"Error" ei.v) = #(methods ei.ty go!"Error" ei.v)) :=
  fun _ => Or.inr rfl

/-- a "witness" replacing the opaque predicate `wPred` by `True`: proves another statement, rejected -/
axiom flag_Error_w3_pred [GooseSemantics] : ∀ ei : GoInterfaceOk, wPred ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_w3_pred_witness : ∀ ei : GoInterfaceOk, True ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl trivial

/-! ### G-6: shared interpretations of sealed opaques

A witness may read a non-`val` opaque `c` as `c.interp`, accepted only as a unit: every axiom of the
run naming `c` has a valid witness (under `c.interp`, or keeping `c`). The `clear_w3_g6*` axioms have
a `dyn` finding without their witnesses (the `clear_w3_` control); the `flag_*_g6u_*` ones are
rejected by the unit rule alone, and have no finding with `--no-unit` (control). -/

/-- `g6P`'s unit: two axioms witnessed under `g6P.interp`, ... -/
axiom clear_w3_g6a [GooseSemantics] : ∀ ei : GoInterfaceOk, g6P 0 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem clear_w3_g6a_witness : ∀ ei : GoInterfaceOk, g6P.interp 0 ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl rfl
axiom clear_w3_g6b [GooseSemantics] : ∀ ei : GoInterfaceOk, g6P 1 ∨ #(methods ei.ty go!"Error" ei.v) = (#() : val)
theorem clear_w3_g6b_witness : ∀ ei : GoInterfaceOk, g6P.interp 1 ∨ #(methods ei.ty go!"Error" ei.v) = (#() : val) :=
  fun _ => Or.inl rfl
/-- ... one that only assumes `g6P`, witnessed keeping it, ... -/
axiom clear_w3_g6pre [GooseSemantics] : ∀ ei : GoInterfaceOk, g6P 2 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem clear_w3_g6pre_witness : ∀ ei : GoInterfaceOk, g6P 2 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial
/- ... one with no finding, whose witness (keeping `g6P`) is looked for all the same
(`clear_g6_nodyn`, above the section's variables), ... -/
/- ... and two reaching `g6P` only through a definition (`ireach_g6_reach`, `clear_g6_reachw`, above the
section's variables). -/

/-- (a) `g6Q`'s unit is broken by an unwitnessed axiom naming it: the other's witness is rejected -/
axiom flag_Error_g6u_a [GooseSemantics] : ∀ ei : GoInterfaceOk, g6Q 0 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6u_a_witness : ∀ ei : GoInterfaceOk, g6Q.interp 0 ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl rfl
axiom flag_Error_g6_a_nowit [GooseSemantics] : ∀ ei : GoInterfaceOk, g6Q 1 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)

/-- (b) `g6R` replaced by a term other than `g6R.interp` -/
axiom flag_Error_g6_other [GooseSemantics] : ∀ ei : GoInterfaceOk, g6R 0 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6_other_witness : ∀ ei : GoInterfaceOk, True ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl trivial

/-- (c) `g6S.interp` of another type than `g6S`: no interpretation -/
axiom flag_Error_g6_badty [GooseSemantics] : ∀ ei : GoInterfaceOk, g6S 0 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6_badty_witness : ∀ ei : GoInterfaceOk, g6S.interp true 0 ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl rfl

/-- (d) no `g6T.interp`: `g6T` replaced, rejected as before G-6 -/
axiom flag_Error_g6_none [GooseSemantics] : ∀ ei : GoInterfaceOk, g6T 0 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6_none_witness : ∀ ei : GoInterfaceOk, True ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl trivial

/-- (e) the fixpoint: `g6U`'s unit is broken (`flag_Error_g6_fix_nowit`), which rejects `fix1`'s witness
(it reads `g6U` and `g6V`), which breaks `g6V`'s unit, which rejects `fix2`'s -/
axiom flag_Error_g6u_fix1 [GooseSemantics] : ∀ ei : GoInterfaceOk, (g6U 0 ∧ g6V 0) ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6u_fix1_witness : ∀ ei : GoInterfaceOk, (g6U.interp 0 ∧ g6V.interp 0) ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl ⟨rfl, rfl⟩
axiom flag_Error_g6u_fix2 [GooseSemantics] : ∀ ei : GoInterfaceOk, g6V 1 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem flag_Error_g6u_fix2_witness : ∀ ei : GoInterfaceOk, g6V.interp 1 ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl rfl
axiom flag_Error_g6_fix_nowit [GooseSemantics] : ∀ ei : GoInterfaceOk, g6U 1 ∨ wImpl = #(methods ei.ty go!"Error" ei.v)

/-- an interpretation naming an opaque whose interpretation is a unit (`g6Z`, read by
`clear_w3_g6z`'s witness): accepted -/
axiom clear_w3_g6dep [GooseSemantics] : ∀ ei : GoInterfaceOk, g6Y 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem clear_w3_g6dep_witness : ∀ ei : GoInterfaceOk, g6Y.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial
axiom clear_w3_g6z [GooseSemantics] : ∀ ei : GoInterfaceOk, g6Z 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem clear_w3_g6z_witness : ∀ ei : GoInterfaceOk, g6Z.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial

/-- an interpretation reaching an opaque without interpretation (`g6Tag`) only through a definition the
axioms naming the opaque name too (`g6Rec`, the unit's vocabulary): accepted -/
axiom clear_w3_g6vocab [GooseSemantics] : ∀ ei : GoInterfaceOk, g6Reg 0 = some g6Rec ∨ wImpl = #(methods ei.ty go!"Error" ei.v)
theorem clear_w3_g6vocab_witness : ∀ ei : GoInterfaceOk, g6Reg.interp 0 = some g6Rec ∨ (#() : val) = #(methods ei.ty go!"Error" ei.v) :=
  fun _ => Or.inl rfl

/-- an interpretation naming an opaque without an interpretation (`g6X`): rejected -/
axiom flag_Error_g6u_dep [GooseSemantics] : ∀ ei : GoInterfaceOk, g6W 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem flag_Error_g6u_dep_witness : ∀ ei : GoInterfaceOk, g6W.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial
/-- the same through a definition (`g6XDef`): rejected -/
axiom flag_Error_g6u_depdef [GooseSemantics] : ∀ ei : GoInterfaceOk, g6W2 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem flag_Error_g6u_depdef_witness : ∀ ei : GoInterfaceOk, g6W2.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial
/-- two interpretations depending on each other (both units otherwise): rejected -/
axiom flag_Error_g6u_cyc1 [GooseSemantics] : ∀ ei : GoInterfaceOk, g6C1 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem flag_Error_g6u_cyc1_witness : ∀ ei : GoInterfaceOk, g6C1.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial
axiom flag_Error_g6u_cyc2 [GooseSemantics] : ∀ ei : GoInterfaceOk, g6C2 0 → (wImpl = #(methods ei.ty go!"Error" ei.v) ∨ True)
theorem flag_Error_g6u_cyc2_witness : ∀ ei : GoInterfaceOk, g6C2.interp 0 → ((#() : val) = #(methods ei.ty go!"Error" ei.v) ∨ True) :=
  fun _ _ => Or.inr trivial

/-! ### The domain of the logic's `∀` is an assumption (2026-12-28)

`∀ _ : φ, P` in the logic with `φ` a proposition assumes `φ`, as `⌜φ⌝ → P` does; an `∃ _ : φ, P` claims it. -/

axiom clear_fa_dom : ⊢ (iprop(∀ (ei : GoInterfaceOk) (_ : wImpl = #(methods ei.ty go!"Error" ei.v)), True) : IProp GF)
/-- a claim in the body stays one -/
axiom flag_Error_fa_body : ⊢ (iprop(∀ (ei : GoInterfaceOk) (_ : ei.ty = ei.ty), errMethod (GF := GF) ei) : IProp GF)
/-- an assumption of the assumption is a claim (through a flip pair) -/
axiom flag_Error_fa_pre :
  ⊢ (iprop(∀ (ei : GoInterfaceOk) (_ : wImpl = #(methods ei.ty go!"Error" ei.v) → False), True) : IProp GF)
/-- an `∃` claims its domain -/
axiom flag_Error_fa_ex : ⊢ (iprop(∀ ei : GoInterfaceOk, ∃ _ : wImpl = #(methods ei.ty go!"Error" ei.v), True) : IProp GF)

end PinTest
end Perennial
