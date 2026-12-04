/-
The proof of `ptrCodec` (`Spec/encoding/json/Codec/ptrCodec.lean`): `t.Kind()` (`rtype.Kind`); for
a pointer `*E`, `reflect.Zero(t).Interface()` is the nil `*E` (`Zero`, a direct pointer type, and
`Value.Interface`), whose assertion to `modelElem` is `*E`'s method set; then `elemCodec(t.Elem())`
(`rtype.Elem`).
-/
module

public import Spec.encoding.json.Codec.ptrCodec
public import Spec.encoding.json.Codec.elemCodec
public import Perennial.Spec.reflect.Zero
public import Perennial.Spec.reflect.Value__Interface
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.reflect.rtype__Elem

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions] [reflect.Assumptions]

theorem kindOf_pointer (E : go.GoType) : go.kindOf (go.PointerType E) = some 22 := by
  simp [go.kindOf]

theorem directIfaceN_pointer (E : go.GoType) :
    reflect.directIfaceN 1 (go.PointerType E) = some true := by
  simpa [reflect.directKind] using
    reflect.directIfaceN_of_kind (t := go.PointerType E) (u := go.PointerType E) 0
      (kindOf_pointer E) (by omega) (by omega)

theorem typeQuery_elem_pointer (E : go.GoType) :
    go.typeQuery .elem (go.PointerType E) 0 = some #(go.tok E) := by
  have h : underlying (go.PointerType E) = go.PointerType E := go.is_underlying
  simp [go.typeQuery, h, go.layoutModelled]


/-- `go.tok`, folded back. -/
theorem tok_fold (t : go.GoType) : interface.mkOk (go.PointerType t) #null = go.tok t := rfl

theorem ptrCodec.wp_proof (wp_Zero : reflect.Zero.spec (GF := GF) (hG := hG))
    (wp_Interface : reflect.Value.Interface.spec (GF := GF) (hG := hG))
    (wp_rtype_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_rtype_Elem : reflect.rtype.Elem.spec (GF := GF) (hG := hG))
    (wp_elemCodec : elemCodec.spec (GF := GF) (hG := hG)) :
    ptrCodec.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T uT _ _ k hk h22
    wp_start as #Hinit
    wp_auto
    unfold go.tok
    wp_apply wp_rtype_Kind (T := T) (u := uT) k null hk
    have hne : (W64 k ≠ W64 22) := by
      have := reflect.kindOf_lt hk
      intro h; apply h22; word
    simp only [hne, decide_false, Bool.not_false]
    wp_auto
    iapply HΦ
    itrivial
  · intro E hE
    wp_start as #Hinit
    wp_auto
    unfold go.tok
    wp_apply wp_rtype_Kind (T := go.PointerType E) (u := go.PointerType E) 22 null
      (kindOf_pointer E)
    try wp_auto
    simp only [tok_fold]
    wp_apply wp_Zero.2 (V := Loc) (T := go.PointerType E) (u := go.PointerType E) 22 1
      (kindOf_pointer E) (directIfaceN_pointer E) (by simp [go.isInterfaceType])
      (by simp [go.isUntypedNil])
    wp_apply wp_Interface _ E (zero_val Loc) rfl rfl
      (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
    simp only [hE]
    wp_auto
    iapply HΦ
    itrivial
  · intro V _ _ E _ hE
    wp_start as #Hinit
    wp_auto
    unfold go.tok
    wp_apply wp_rtype_Kind (T := go.PointerType E) (u := go.PointerType E) 22 null
      (kindOf_pointer E)
    try wp_auto
    simp only [tok_fold]
    wp_apply wp_Zero.2 (V := Loc) (T := go.PointerType E) (u := go.PointerType E) 22 1
      (kindOf_pointer E) (directIfaceN_pointer E) (by simp [go.isInterfaceType])
      (by simp [go.isUntypedNil])
    wp_apply wp_Interface _ E (zero_val Loc) rfl rfl
      (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
    simp only [hE]
    wp_auto
    unfold go.tok
    wp_apply wp_rtype_Elem (T := go.PointerType E) (u := go.PointerType E) E null
      (typeQuery_elem_pointer E)
    wp_apply wp_elemCodec (V := V) (E := E) as %p Hp
    simp only [hE, ↓reduceIte]
    try wp_auto
    iapply HΦ
    iframe Hp

end proof

end encoding.json
end Perennial
