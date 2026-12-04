/-
The proof of `unmarshalElems`' no-route case (`Spec/encoding/json/Codec/unmarshalElems.lean`): a nil
`v` returns at once; else `reflect.ValueOf(v)` of the pointer `*T` (direct) has kind `Pointer`,
`rv.Type().Elem()` is `T`, and by `T`'s kind the switch finds no `modelElem` (`ptrCodec`,
`elemCodec`), so `ok` is false and it returns `false`, `nil`.
-/
module

public import Spec.encoding.json.Codec.unmarshalElems
public import Spec.encoding.json.Codec.ptrCodec
public import Spec.encoding.json.Codec.elemCodec
public import Perennial.Spec.reflect.ValueOf
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__Type
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.reflect.rtype__Elem
public import Proof.encoding.json.Codec.ptrCodec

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

theorem typeQuery_elem_slice (T E : go.GoType) [T ↓u go.SliceType E] [go.NotLayoutModelled T] :
    go.typeQuery .elem T 0 = some #(go.tok E) := by
  have h : underlying T = go.SliceType E := go.is_underlying
  have hm : go.layoutModelled T = false := go.NotLayoutModelled.not_layout_modelled
  simp [go.typeQuery, h, hm]

theorem kindOf_slice (E : go.GoType) : go.kindOf (go.SliceType E) = some 23 := by
  simp [go.kindOf]

theorem zero_bool : zero_val Bool = false := rfl

theorem unmarshalElems.wp_proof (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG))
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_Type : reflect.Value.Type.spec (GF := GF) (hG := hG))
    (wp_rtype_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_rtype_Elem : reflect.rtype.Elem.spec (GF := GF) (hG := hG))
    (wp_ptrCodec : ptrCodec.spec (GF := GF) (hG := hG))
    (wp_elemCodec : elemCodec.spec (GF := GF) (hG := hG)) :
    unmarshalElems.spec (GF := GF) (hG := hG) := by
  intro data ptr hnone
  rcases ptr with ⟨P, x⟩ | _
  · simp only [elemsNone] at hnone
    obtain ⟨T, rfl⟩ : ∃ T, P = go.PointerType T := by
      cases hnone <;> exact ⟨_, rfl⟩
    wp_start as #Hinit
    try wp_auto
    wp_apply wp_ValueOf.1 (t := go.PointerType T) (u := go.PointerType T) 22 1 x
      (kindOf_pointer T) (directIfaceN_pointer T)
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Kind")]
    wp_call
    try wp_auto
    wp_apply wp_Kind
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
    wp_call
    try wp_auto
    wp_apply wp_Type _ (by show W64 22 ≠ W64 0; decide) (by show W64 22 &&& W64 512 = W64 0; decide)
    try wp_auto
    unfold go.tok
    wp_apply wp_rtype_Elem (T := go.PointerType T) (u := go.PointerType T) T null
      (typeQuery_elem_pointer T)
    try wp_auto
    cases hnone with
    | other _ uT k hk h22 h23 =>
      unfold go.tok
      wp_apply wp_rtype_Kind (T := T) (u := uT) k null hk
      try wp_auto
      have hlt := reflect.kindOf_lt hk
      have n22 : W64 (k : Int) ≠ W64 22 := by intro he; apply h22; word
      have n23 : W64 (k : Int) ≠ W64 23 := by intro he; apply h23; word
      rw [decide_eq_false n22]
      try wp_auto
      try rw [decide_eq_false n23]
      try wp_auto
      try simp only [zero_bool, Bool.not_false]
      try wp_auto
      try wp_auto
      iapply HΦ
      itrivial
    | ptr E hE =>
      unfold go.tok
      wp_apply wp_rtype_Kind (T := go.PointerType E) (u := go.PointerType E) 22 null
        (kindOf_pointer E)
      try wp_auto
      simp only [tok_fold]
      wp_apply wp_ptrCodec.2.1 E hE
      try wp_auto
      iapply HΦ
      itrivial
    | slicePtr _ E hE =>
      unfold go.tok
      wp_apply wp_rtype_Kind (T := T) (u := go.SliceType (go.PointerType E)) 23 null
        (kindOf_slice _)
      try wp_auto
      wp_apply wp_rtype_Elem (T := T) (u := go.SliceType (go.PointerType E)) (go.PointerType E)
        null (typeQuery_elem_slice T (go.PointerType E))
      try wp_auto
      unfold go.tok
      wp_apply wp_rtype_Kind (T := go.PointerType E) (u := go.PointerType E) 22 null
        (kindOf_pointer E)
      try wp_auto
      simp only [tok_fold]
      wp_apply wp_ptrCodec.2.1 E hE
      try wp_auto
      iapply HΦ
      itrivial
    | slice _ E uE kE V hkE h22 hE =>
      unfold go.tok
      wp_apply wp_rtype_Kind (T := T) (u := go.SliceType E) 23 null (kindOf_slice _)
      try wp_auto
      wp_apply wp_rtype_Elem (T := T) (u := go.SliceType E) E null (typeQuery_elem_slice T E)
      try wp_auto
      unfold go.tok
      wp_apply wp_rtype_Kind (T := E) (u := uE) kE null hkE
      try wp_auto
      have hlt := reflect.kindOf_lt hkE
      have n22 : W64 (kE : Int) ≠ W64 22 := by intro he; apply h22; word
      try rw [decide_eq_false n22]
      try wp_auto
      simp only [tok_fold]
      wp_apply wp_elemCodec (V := V) (E := E) as %p -
      simp only [hE, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
  · wp_start as #Hinit
    try wp_auto
    iapply HΦ
    itrivial

end proof

end encoding.json
end Perennial
