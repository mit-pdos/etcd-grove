/-
The proof of `unmarshalElems`' no-route case (`Spec/encoding/json/Codec/unmarshalElems.lean`): a nil
`v` returns at once; else `reflect.ValueOf(v)` of the pointer `*T` (direct) has kind `Pointer`,
`rv.Type().Elem()` is `T`, and by `T`'s kind the switch finds no `modelElem` (`ptrCodec`,
`elemCodec`), so `ok` is false and it returns `false`, `nil`; so it does, earlier, when `v` has
`UnmarshalJSON` or `UnmarshalText` (the 2026-12-04 review's CX1).
-/
module

public import Spec.encoding.json.Codec.unmarshalElems
public import Proof.encoding.json.ReflectLemmas
public import Spec.encoding.json.Codec.ptrCodec
public import Perennial.Spec.reflect.ValueOf
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__Type
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.reflect.rtype__Elem
public import Spec.encoding.json.Codec.validBy
public import Spec.encoding.json.Codec.unmarshalPtr
public import Spec.encoding.json.Codec.unmarshalSlice
public import Proof.encoding.json.ElemsScan
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.reflect.Results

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

theorem unmarshalElems.wp_proof [HasExt reflectExt] (wp_ValueOf : reflect.ValueOf.spec (GF := GF) (hG := hG))
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_Type : reflect.Value.Type.spec (GF := GF) (hG := hG))
    (wp_rtype_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_rtype_Elem : reflect.rtype.Elem.spec (GF := GF) (hG := hG))
    (wp_ptrCodec : ptrCodec.spec (GF := GF) (hG := hG))
    (wp_validBy : validBy.spec (GF := GF) (hG := hG))
    (wp_unmarshalPtr : unmarshalPtr.spec (GF := GF) (hG := hG))
    (wp_unmarshalSlice : unmarshalSlice.spec (GF := GF) (hG := hG)) :
    unmarshalElems.spec (GF := GF) (hG := hG) := by
  refine ⟨?hnone, ?hptr, ?hslice⟩
  case hslice =>
    intro J V _ _ T _ q data dq bs Ψ hT hid
    wp_start as ⟨#Hok, Hq, Hs, Hdec⟩
    ihave %Hqnn := typedPointsto_not_null _ _ _ $$ Hq
    unfold elemOk
    icases Hok with ⟨#Hsc, #Hun⟩
    try wp_auto
    have hu : go.typeSetContains (go.PointerType (go.SliceType (go.PointerType T)))
        Unmarshaler.ty = false := by
      go_type_set
    have ht : go.typeSetContains (go.PointerType (go.SliceType (go.PointerType T)))
        textUnmarshaler.ty = false := by
      go_type_set
    try simp only [hu, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    try simp only [ht, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_ValueOf.1 (t := go.PointerType (go.SliceType (go.PointerType T)))
      (u := go.PointerType (go.SliceType (go.PointerType T))) 22 1 #q
      (kindOf_pointer _) (directIfaceN_pointer _)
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
    wp_apply wp_rtype_Elem (T := go.PointerType (go.SliceType (go.PointerType T)))
      (u := go.PointerType (go.SliceType (go.PointerType T))) (go.SliceType (go.PointerType T)) null
      (typeQuery_elem_pointer (go.SliceType (go.PointerType T)))
    try wp_auto
    unfold go.tok
    wp_apply wp_rtype_Kind (T := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) 23 null (kindOf_slice _)
    try wp_auto
    wp_apply wp_rtype_Elem (T := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) (go.PointerType T)
      null (typeQuery_elem_slice (go.SliceType (go.PointerType T)) (go.PointerType T))
    try wp_auto
    simp only [tok_fold]
    wp_apply wp_ptrCodec.2.2 (V := V) (E := T) hT as %pm Hpm
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"IsNil")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_IsNil.1 _ (t := go.PointerType (go.SliceType (go.PointerType T)))
      (e := go.SliceType (go.PointerType T)) q (by show W64 22 &&& W64 31 = W64 22; decide)
      (by show W64 22 &&& W64 640 = W64 0; decide) rfl
    simp only [Hqnn, decide_false]
    try wp_auto
    wp_apply wp_validBy JsonScan.scanF T pm data dq bs $$ [$Hs] as Hs
    · iapply Hsc
    by_cases hv : models_lab.jsoncodec.jsonValid JsonScan.scanF bs
    · rw [decide_eq_true hv]
      try wp_auto
      unfold go.tok
      wp_apply wp_rtype_Kind (T := go.SliceType (go.PointerType T))
        (u := go.SliceType (go.PointerType T)) 23 null (kindOf_slice _)
      try wp_auto
      try simp only [tok_fold, Nat.cast_ofNat]
      try wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Elem")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Elem_reflPtr
        (reflect.Value.mk (interface.mkOk (go.PointerType (go.PointerType
            (go.SliceType (go.PointerType T)))) #null)
          (interface.mkOk (go.PointerType (go.SliceType (go.PointerType T))) #q)
          (W64 ((22 : Nat) : Int)))
        (go.SliceType (go.PointerType T)) q 23 (by unfold reflect.reflPtr; rfl)
        (by rw [show _root_.Perennial.underlying (go.SliceType (go.PointerType T)) =
          go.SliceType (go.PointerType T) from go.is_underlying]; exact kindOf_slice _)
        Hqnn as %ev %Hev
      wp_apply wp_unmarshalSlice J (V := V) (T := T) pm ev q data dq bs Ψ Hev hid hT hv
        $$ [$Hq $Hs $Hdec] as %err ⟨Hs, Hret⟩
      · unfold elemOk; imodintro; isplitr
        · iexact Hsc
        · iexact Hun
      try wp_auto
      iapply HΦ
      iframe Hs
      unfold sliceUnmarshalRet
      simp only [hv, ↓reduceIte]
      iexact Hret
    · rw [decide_eq_false hv]
      try wp_auto
      wp_alloc e as He
      try wp_auto
      iapply HΦ
      iframe Hs
      unfold sliceUnmarshalRet
      simp only [hv, ↓reduceIte]
      iframe
      ipureintro
      simp
  case hptr =>
    intro J F V _ _ T _ q p0 data dq bs Ψ hT hid hF
    wp_start as ⟨#Hok, Hq, Hs, Hdec⟩
    ihave %Hqnn := typedPointsto_not_null _ _ _ $$ Hq
    unfold elemOk
    icases Hok with ⟨#Hsc, #Hun⟩
    try wp_auto
    have hu : go.typeSetContains (go.PointerType (go.PointerType T)) Unmarshaler.ty = false := by
      go_type_set
    have ht : go.typeSetContains (go.PointerType (go.PointerType T)) textUnmarshaler.ty =
        false := by
      go_type_set
    try simp only [hu, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    try simp only [ht, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_ValueOf.1 (t := go.PointerType (go.PointerType T))
      (u := go.PointerType (go.PointerType T)) 22 1 #q
      (kindOf_pointer _) (directIfaceN_pointer _)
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
    wp_apply wp_rtype_Elem (T := go.PointerType (go.PointerType T))
      (u := go.PointerType (go.PointerType T)) (go.PointerType T) null
      (typeQuery_elem_pointer (go.PointerType T))
    try wp_auto
    unfold go.tok
    wp_apply wp_rtype_Kind (T := go.PointerType T) (u := go.PointerType T) 22 null
      (kindOf_pointer T)
    try wp_auto
    simp only [tok_fold]
    wp_apply wp_ptrCodec.2.2 (V := V) (E := T) hT as %pm Hpm
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"IsNil")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_IsNil.1 _ (t := go.PointerType (go.PointerType T))
      (e := go.PointerType T) q (by show W64 22 &&& W64 31 = W64 22; decide)
      (by show W64 22 &&& W64 640 = W64 0; decide) rfl
    simp only [Hqnn, decide_false]
    try wp_auto
    wp_apply wp_validBy F T pm data dq bs $$ [$Hs] as Hs
    · iapply Hsc
    by_cases hv : models_lab.jsoncodec.jsonValid F bs
    · rw [decide_eq_true hv]
      try wp_auto
      unfold go.tok
      wp_apply wp_rtype_Kind (T := go.PointerType T) (u := go.PointerType T) 22 null
        (kindOf_pointer T)
      try wp_auto
      try simp only [tok_fold, Nat.cast_ofNat]
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Elem")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Elem_reflPtr
        (reflect.Value.mk (interface.mkOk (go.PointerType (go.PointerType (go.PointerType T))) #null)
          (interface.mkOk (go.PointerType (go.PointerType T)) #q) (W64 ((22 : Nat) : Int)))
        (go.PointerType T) q 22 (by unfold reflect.reflPtr; rfl)
        (by rw [show _root_.Perennial.underlying (go.PointerType T) = go.PointerType T from
          go.is_underlying]; exact kindOf_pointer T) Hqnn as %ev %Hev
      wp_apply wp_unmarshalPtr.1 J F (V := V) (T := T) ev q p0 data dq bs Ψ Hev hid hT
        (leadSpace_lt_of_valid hF hv) $$ [$Hq $Hs $Hdec] as %err ⟨Hs, Hret⟩
      · unfold elemOk; imodintro; isplitr
        · iexact Hsc
        · iexact Hun
      try wp_auto
      iapply HΦ
      iframe Hs
      unfold ptrUnmarshalRet
      simp only [hv, ↓reduceIte]
      iexact Hret
    · rw [decide_eq_false hv]
      try wp_auto
      wp_alloc e as He
      try wp_auto
      iapply HΦ
      iframe Hs
      unfold ptrUnmarshalRet
      simp only [hv, ↓reduceIte]
      iframe
      ipureintro
      simp
  intro data ptr hnone
  rcases ptr with ⟨P, x⟩ | _
  · simp only [elemsNone] at hnone
    obtain ⟨T, rfl⟩ : ∃ T, P = go.PointerType T := by
      cases hnone <;> exact ⟨_, rfl⟩
    wp_start as #Hinit
    try wp_auto
    cases hu : go.typeSetContains (go.PointerType T) Unmarshaler.ty
    case true =>
      try simp only [hu, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
    try simp only [hu, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    cases ht : go.typeSetContains (go.PointerType T) textUnmarshaler.ty
    case true =>
      try simp only [ht, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
    try simp only [ht, Bool.false_eq_true, ↓reduceIte]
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
      simp only [tok_fold]
      wp_apply wp_ptrCodec.2.1 E hE
      try wp_auto
      iapply HΦ
      itrivial
    | slice _ E uE kE hkE h22 =>
      unfold go.tok
      wp_apply wp_rtype_Kind (T := T) (u := go.SliceType E) 23 null (kindOf_slice _)
      try wp_auto
      wp_apply wp_rtype_Elem (T := T) (u := go.SliceType E) E null (typeQuery_elem_slice T E)
      try wp_auto
      simp only [tok_fold]
      wp_apply wp_ptrCodec.1 E uE kE hkE h22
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
