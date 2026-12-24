/-
**Go's `flag` package as its specs see it** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart).

A `FlagSet` holds flags whose values belong to other packages: `embed.Config.AddFlags` registers about
120 of them, bound to fields of a `Config`, to package variables and to `flag.Value`s of etcd's own. So
`ownFlagSet f st` owns the set's own memory and nothing of the values: who registers a value keeps what
it owns, and hands it over where the set calls the value's methods.

* `FlagSetSt`: the set's state: `flags`, the registered flags (Go's `Flag` structs) in the order they were
  registered; `wasSet`, the names set so far, in order; `args`, the arguments left after `Parse`; `parsed`.
* `ownFlagSet f st`: the set `f` in the state `st` (exclusive). The registered names are distinct, begin
  with no `-` and have no `=`; every name set is registered.
* `isFlagPtr l fl`: `l` points to the registered `Flag` struct `fl`, never written again (persistent): what
  `Lookup` and `Visit` give.
* the contract of a `flag.Value` `v`, in three persistent parts, over resources its owner chooses:
  `isFlagValue v`: `v` is not nil, and its `IsBoolFlag`, if it has one, returns;
  `valueString v t P`: with `P`, `v.String()` returns `t`;
  `valueSet v s P Q`: `v.Set(s)` returns nil and takes `P` to `Q`.
* `argText n s`: the argument `--n=s`; `valueSets flags P sets`: setting `sets` in order succeeds, taking
  `P 0` to `P 1` and so on.
* `visitOrder fls xs`: `fls` is `xs` sorted by name (Go's `sortFlags`).

Out of scope, as the premises of the specs say: a `Set` that fails, an argument that is not `--name=value`, a
name that is not registered. Those paths print the usage message or read `runtime.Caller`.
-/
module

public import GeneratedProof.flag
public import Proof.flag.PkgInit
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

namespace flag

/-- **The state of a `FlagSet`** (see the file header). -/
structure FlagSetSt [GooseExts] where
  /-- the registered flags, in the order of registration -/
  flags : List _root_.Perennial.flag.Flag := []
  /-- the names set so far, in order -/
  wasSet : List GoString := []
  /-- the arguments left after `Parse` -/
  args : List GoString := []
  /-- `Parse` was called -/
  parsed : Bool := false

/-- The state after registering `fl`. -/
def FlagSetSt.add [GooseExts] (st : FlagSetSt) (fl : _root_.Perennial.flag.Flag) : FlagSetSt :=
  { st with flags := st.flags ++ [fl] }

/-- The state after setting the flags named `ns`, in order. -/
def FlagSetSt.setAll [GooseExts] (st : FlagSetSt) (ns : List GoString) : FlagSetSt :=
  { st with wasSet := st.wasSet ++ ns }

/-- The registered flags that were set. -/
def FlagSetSt.visited [GooseExts] (st : FlagSetSt) : List _root_.Perennial.flag.Flag :=
  st.flags.filter (fun fl => decide (fl.Name' ∈ st.wasSet))

/-- A name `Var` accepts: it does not begin with `-` and has no `=`. -/
def nameOk (n : GoString) : Prop := ¬ go!"-" <+: n ∧ ¬ go!"=" <:+: n

/-- The names registered are distinct and accepted; every name set is registered. -/
structure FlagSetSt.wf [GooseExts] (st : FlagSetSt) : Prop where
  nodup : (st.flags.map (·.Name')).Nodup
  names : ∀ fl ∈ st.flags, nameOk fl.Name'
  sets : ∀ n ∈ st.wasSet, n ∈ st.flags.map (·.Name')

/-- `fls` is `xs` in the order of `sortFlags`: sorted by name. -/
def visitOrder [GooseExts] (fls xs : List _root_.Perennial.flag.Flag) : Prop :=
  fls.Perm xs ∧ fls.Pairwise (fun a b => go.GoStringLt a.Name' b.Name')

/-- The argument `--n=s`. -/
def argText (n s : GoString) : GoString := go!"--" ++ (n ++ (go!"=" ++ s))

/-- An argument list at which `Parse` stops: it is empty, or its first argument is not a flag. -/
def stopsParse (rest : List GoString) : Prop :=
  ∀ s, rest.head? = some s → s.length < 2 ∨ s.head? ≠ some (W8 45)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open _root_.Perennial.flag

/-- **`l` points to the registered flag `fl`**, for good (persistent; see the file header). -/
def isFlagPtr (l : Loc) (fl : Flag) : IProp GF := typedPointsto l fl DFrac.discard

instance isFlagPtr_persistent (l : Loc) (fl : Flag) : Persistent (isFlagPtr (GF := GF) l fl) := by
  unfold isFlagPtr; infer_instance

/-- **`v` can be a flag's value** (persistent): it is not nil, and its method `IsBoolFlag`, if its type has
the methods of `boolFlag`, returns some boolean. (`parseOne` calls it; with `--name=value` the answer changes
nothing.) -/
def isFlagValue (v : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜v = GoInterface.ok ii⌝ ∗
    (⌜go.typeSetContains ii.ty boolFlag.ty = true⌝ →
      {{ True }} (App (Val #(methods ii.ty go!"IsBoolFlag" ii.v)) (Val #())) {{ (b : Bool), RET #b; True }}))

instance isFlagValue_persistent (v : GoInterface) : Persistent (isFlagValue (GF := GF) v) := by
  unfold isFlagValue; infer_instance

/-- **`v.String()` returns `t`** while its owner holds `P` (persistent). -/
def valueString (v : GoInterface) (t : GoString) (P : IProp GF) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜v = GoInterface.ok ii⌝ ∗
    {{ P }} (App (Val #(methods ii.ty go!"String" ii.v)) (Val #())) {{ RET #t; P }})

instance valueString_persistent (v : GoInterface) (t : GoString) (P : IProp GF) :
    Persistent (valueString v t P) := by
  unfold valueString; infer_instance

/-- **`v.String()` returns some text with `T`** while its owner holds `P` (persistent): for a value whose text is not
known (`durationValue`). -/
def valueText (v : GoInterface) (T : GoString → Prop) (P : IProp GF) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜v = GoInterface.ok ii⌝ ∗
    {{ P }} (App (Val #(methods ii.ty go!"String" ii.v)) (Val #())) {{ (t : GoString), RET #t; ⌜T t⌝ ∗ P }})

instance valueText_persistent (v : GoInterface) (T : GoString → Prop) (P : IProp GF) :
    Persistent (valueText v T P) := by
  unfold valueText; infer_instance

theorem valueText_of_string (v : GoInterface) (t : GoString) (P : IProp GF) :
    valueString v t P ⊢ valueText v (fun t' => t' = t) P := by
  unfold valueString valueText
  iintro ⟨%ii, %hii, #H⟩
  iexists ii
  isplitr
  · ipureintro; exact hii
  iintro !> %Φ HP HΦ
  iapply H $$ HP
  inext
  iintro HP
  iapply HΦ
  iframe HP
  ipureintro; rfl

/-- **`v.Set(s)` succeeds**, taking what its owner holds from `P` to `Q` (persistent). -/
def valueSet (v : GoInterface) (s : GoString) (P Q : IProp GF) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜v = GoInterface.ok ii⌝ ∗
    {{ P }} (App (Val #(methods ii.ty go!"Set" ii.v)) (Val #s)) {{ RET #(GoInterface.nil); Q }})

instance valueSet_persistent (v : GoInterface) (s : GoString) (P Q : IProp GF) :
    Persistent (valueSet v s P Q) := by
  unfold valueSet; infer_instance

/-- **Setting the flags `sets` (name, value) in order succeeds** (persistent): each name is a nonempty
registered one, and its value's `Set` takes `P i` to `P (i + 1)`. -/
def valueSets (flags : List Flag) (P : Nat → IProp GF) (sets : List (GoString × GoString)) : IProp GF :=
  iprop(□ ∀ (i : Nat) (a : GoString × GoString), ⌜sets[i]? = some a⌝ →
    ∃ fl, ⌜fl ∈ flags ∧ fl.Name' = a.1 ∧ a.1 ≠ []⌝ ∗ valueSet fl.Value' a.2 (P i) (P (i + 1)))

instance valueSets_persistent (flags : List Flag) (P : Nat → IProp GF) (sets : List (GoString × GoString)) :
    Persistent (valueSets flags P sets) := by
  unfold valueSets; infer_instance

/-- The Go map at `r` holds `m`; the nil map holds nothing. -/
def ownMapN (r : Loc) (m : GMap GoString Loc) : IProp GF :=
  iprop((⌜r = map.nil ∧ m = ∅⌝) ∨ r ↦$ m)

/-- **The flag set `f` in the state `st`** (exclusive; see the file header). -/
def ownFlagSet (f : Loc) (st : FlagSetSt) : IProp GF :=
  iprop(∃ (v : FlagSet) (fm am : GMap GoString Loc),
    "Hf" ∷ f ↦ v ∗
    "Hformal" ∷ ownMapN v.formal' fm ∗
    "Hactual" ∷ ownMapN v.actual' am ∗
    "#Hargs" ∷ ownSlice v.args' st.args DFrac.discard ∗
    "%Hv" ∷ ⌜v.undef' = map.nil ∧ v.parsed' = st.parsed ∧ st.wf⌝ ∗
    "%Hfm" ∷ ⌜∀ n, (fm !! n).isSome ↔ n ∈ st.flags.map (·.Name')⌝ ∗
    "%Ham" ∷ ⌜∀ n l, am !! n = some l ↔ fm !! n = some l ∧ n ∈ st.wasSet⌝ ∗
    "#Hptrs" ∷ (□ ∀ n l, ⌜fm !! n = some l⌝ → ∃ fl, ⌜fl ∈ st.flags ∧ fl.Name' = n⌝ ∗ isFlagPtr l fl) ∗
    "#Hvals" ∷ (□ ∀ fl, ⌜fl ∈ st.flags⌝ → isFlagValue fl.Value'))

/-- **The field `Usage`**, which a client writes directly. -/
theorem ownFlagSet_usage (f : Loc) (st : FlagSetSt) :
    ownFlagSet (GF := GF) f st ⊢ ∃ u : GoFunc, typedPointsto (structFieldRef FlagSet go!"Usage" f) u (DFrac.own 1) ∗
      (∀ u' : GoFunc, typedPointsto (structFieldRef FlagSet go!"Usage" f) u' (DFrac.own 1) -∗ ownFlagSet f st) := by
  unfold ownFlagSet
  iintro H
  icases H with ⟨%v, %fm, %am, H⟩
  iNamed H
  iexists v.Usage'
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hf
  iStructNamed Hf
  iframe Usage
  iintro %u' Usage
  iexists { v with Usage' := u' }, fm, am
  unfold named
  iframe #
  iframe Hformal Hactual
  isplitl
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · ipureintro
    exact ⟨Hv, Hfm, Ham⟩

end defs

end flag

end EtcdGrove
end Perennial
