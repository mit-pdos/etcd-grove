/-
Lean-first (no Rocq counterpart).

# `reflect.Value`: the predicates of its specs (2026-10-22, `notes/k8s-etcd3-plan.md`; reflect S0
2026-11-24)

Perennial models `reflect` (`goose/model/overlay/reflect`) and translates it with bodies.
Its `Value` is `{typ_ any; ptr any; flag}`, `typ_` the token of the value's type. The predicates the specs here are stated in:

- `reflElem v T p`, `reflPtr w T p`, `reflType rt T` (abbreviations of Perennial's
  `Perennial/Proof/reflect/Values.lean`, over the model's `Value`): `v` is the addressable `reflect.Value` of the `T` at `p`
  (what `Elem()` of a non-nil `*T` gives), `w` the `Value` of the pointer `p : *T`, `rt` the
  `reflect.Type` of `T`;
- Perennial's `v.holds T dq x` (`Perennial/Proof/reflect/Holds.lean`): `v` is a `Value` of the type `T`
  that holds `x`, directly or in a variable owned with the fraction `dq`. The specs of `Zero`,
  `MakeSlice` and `Append` give it, those of `Value.Set` and `Copy` take it, with
  `v.flag' &&& W64 96 = W64 0`: `v` is not read-only.

The specs are proved over Perennial's bodies; those of `DeepEqual` and `rtype.String`, `opaque`
there, are trust-boundary axioms.
-/
module

public import Perennial.Proof.reflect.Values
public import Perennial.Proof.reflect.HoldsLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace reflectM

open Iris Iris.BI

section vocab
variable [GooseExts] [go_gctx : GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `v` is the addressable `reflect.Value` of the `T` at `p` (`Elem()` of the `Value` of a non-nil
`*T`): Perennial's `reflect.reflElem`. -/
abbrev reflElem (v : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc) : Prop :=
  _root_.Perennial.reflect.reflElem v T p

/-- `w` is the `reflect.Value` of the pointer `p : *T` (`reflect.ValueOf(any(p))`): Perennial's
`reflect.reflPtr`. -/
abbrev reflPtr (w : _root_.Perennial.reflect.Value) (T : go.GoType) (p : Loc) : Prop :=
  _root_.Perennial.reflect.reflPtr w T p

/-- `rt` is the `reflect.Type` of `T`: Perennial's `reflect.reflType`. -/
abbrev reflType (rt : _root_.Perennial.reflect.Type') (T : go.GoType) : Prop :=
  _root_.Perennial.reflect.reflType rt T

/-- `x` is a non-nil interface whose dynamic type is not the model's `reflect.rtype`: the values
`reflect.TypeOf` of the model is defined at (it is stuck on the values of reflect's own `Type`). -/
def notRType (x : GoInterface) : Prop :=
  ∃ (t : go.GoType) (v : val), x = interface.mkOk t v ∧ t ≠ _root_.Perennial.reflect.rtype.ty

/-- A pointer is not an `rtype`. -/
theorem notRType_ptr (T : go.GoType) (v : val) : notRType (interface.mkOk (go.PointerType T) v) :=
  ⟨_, v, rfl, by simp [_root_.Perennial.reflect.rtype.ty]⟩

/-- A kind is below 27. -/
theorem kindOf_lt {u : go.GoType} {k : Nat} (h : go.kindOf u = some k) : k < 27 := by
  unfold go.kindOf at h
  split at h <;> try (cases h; omega)
  simp only [List.find?] at h
  repeat (first | (split at h <;> try (cases h; omega)) | (simp at h; omega))
  all_goals simp_all

/-- The flag bits of a `reflElem` of kind `k`: its kind bits, non-zero, not a method value; and
`Elem()` of a `reflPtr` builds it. -/
theorem elemFlag_bits (k : Nat) (hk : k < 27) :
    (W64 k ||| W64 128 ||| W64 256) &&& W64 31 = W64 k ∧
    (W64 k ||| W64 128 ||| W64 256) ≠ W64 0 ∧
    (W64 k ||| W64 128 ||| W64 256) &&& W64 512 = W64 0 ∧
    W64 22 &&& W64 96 ||| W64 128 ||| W64 256 ||| W64 k = W64 k ||| W64 128 ||| W64 256 := by
  revert k
  decide

/-- A type that has a kind is not untyped `nil`. -/
theorem not_untypedNil {u : go.GoType} {k : Nat} (hk : go.kindOf u = some k) :
    go.isUntypedNil u = false := by
  have hN : go.kindOf (go.Named go!"untyped nil" []) = none := by
    simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
      go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
      go.complex64, go.complex128, go.string, «unsafe».Pointer]
  cases hn : go.isUntypedNil u
  · rfl
  · exfalso
    unfold go.isUntypedNil at hn
    split at hn
    · obtain rfl := of_decide_eq_true hn
      rw [hN] at hk
      cases hk
    · cases hn

/-- A type that `isDirectIface` has an answer for has a kind. -/
theorem kindOf_of_directIfaceN {n : Nat} {T : go.GoType} {b : Bool}
    (h : _root_.Perennial.reflect.directIfaceN n T = some b) :
    ∃ k, go.kindOf (_root_.Perennial.underlying T) = some k := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [_root_.Perennial.reflect.directIfaceN,
      _root_.Perennial.reflect.notLayoutModelled_of_directIfaceN h, Bool.false_eq_true,
      ↓reduceIte] at h
    generalize _root_.Perennial.underlying T = u at *
    split at h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 h
      exact ⟨k, hk⟩

end vocab

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A slice type is not an interface type. -/
theorem slice_not_interface (E : go.GoType) :
    go.isInterfaceType (_root_.Perennial.underlying (go.SliceType E)) = false := by
  rw [go.is_underlying]; rfl

/-- The addressable `Value` of the variable `p` (`reflElem`) holds what `p` holds, and nothing else:
the converse of Perennial's `reflect.reflElem_holds`. -/
theorem reflElem_holds_inv {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    {v : _root_.Perennial.reflect.Value} {p : Loc} (h : reflElem v T p) (dq : DFrac) (x : V) :
    v.holds (GF := GF) T dq x ⊢ p ↦{dq} x := by
  have hb : ∀ k : Nat, k < 27 → (W64 k ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0 := by decide
  obtain ⟨k, hk, hv⟩ := h
  have h1 := hb k (kindOf_lt hk)
  subst hv
  unfold _root_.Perennial.reflect.Value.holds
  iintro ⟨-, H⟩
  icases H with (%hd | ⟨%q, %hq, Hq⟩)
  · exact absurd hd.2.1 h1
  · have hq2 := ((interface_mkOk_inj _ _ _ _).1 hq.2).2
    obtain rfl := go.intoVal_inj hq2
    iexact Hq

/-- The `Value` that `MakeSlice` and `Append` return, of a variable `q : *[]E`, holds the slice `q`
holds, and is not read-only. -/
theorem sliceValue_holds {E : go.GoType} (q : Loc) (dq : DFrac) (s : GoSlice) :
    q ↦{dq} s ⊢ ((_root_.Perennial.reflect.Value.mk (go.tok (go.SliceType E))
        (interface.mkOk (go.PointerType (go.SliceType E)) #q) (W64 23 ||| W64 128)).holds
          (go.SliceType E) dq s : IProp GF) := by
  unfold _root_.Perennial.reflect.Value.holds
  iintro Hq
  isplitr
  · ipureintro
    exact ⟨rfl, ⟨23, by rw [go.is_underlying]; rfl,
      (show (W64 23 ||| W64 128 : w64) &&& W64 31 = W64 ((23 : Nat) : Int) by decide)⟩,
      (show (W64 23 ||| W64 128 : w64) &&& W64 512 = W64 0 by decide)⟩
  iright
  iexists q
  isplitr
  · ipureintro; exact ⟨(show (W64 23 ||| W64 128 : w64) &&& W64 128 ≠ W64 0 by decide), rfl⟩
  iexact Hq

end defs

end reflectM
end EtcdGrove
end Perennial
