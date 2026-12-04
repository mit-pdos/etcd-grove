/-
The proof of `unmarshalPtr` (`Spec/encoding/json/Codec/unmarshalPtr.lean`): `isNull`; for `null`,
`pv.Set(reflect.Zero(pv.Type()))`; else, if `pv.IsNil()`, `pv.Set(reflect.New(pv.Type().Elem()))`,
then `pv.Interface()`, asserted to `modelElem`, and its `JSONModelUnmarshal`, under `unmarshalAt`.
The reflect calls by Perennial's results on an addressable pointer `Value` (`reflElem`).
-/
module

public import Spec.encoding.json.Codec.unmarshalPtr
public import Spec.encoding.json.Codec.isNull
public import Proof.encoding.json.ReflectLemmas
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.reflect.Results

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

theorem indirFlag_ne : (W64 22 ||| W64 128 ||| W64 256 : w64) ≠ W64 0 := by decide
theorem indirFlag_512 : (W64 22 ||| W64 128 ||| W64 256 : w64) &&& W64 512 = W64 0 := by decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions] [reflect.Assumptions]

theorem unmarshalPtr.wp_proof [HasExt reflectExt] (wp_isNull : isNull.spec (GF := GF) (hG := hG)) :
    unmarshalPtr.spec (GF := GF) (hG := hG) := by
  refine ⟨?main, ?null⟩
  case null =>
    intro T pv q p0 data dq bs hpv hid hlt hn
    have hv := reflect.reflElem_ptr_eq hpv
    have htyp : pv.typ_' = go.tok (go.PointerType T) := by rw [hv]
    have hflag : pv.flag' = W64 22 ||| W64 128 ||| W64 256 := by rw [hv]
    wp_start as ⟨Hq, Hs⟩
    wp_auto
    wp_apply wp_isNull data dq bs hlt $$ Hs as Hs
    rw [hn]
    try simp only [↓reduceIte]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Type pv (by rw [hflag]; exact indirFlag_ne) (by rw [hflag]; exact indirFlag_512)
    rw [htyp]
    wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType T) (u := go.PointerType T) 22 1
      (kindOf_pointer T) (directIfaceN_pointer T) (by simp [go.isInterfaceType])
      (by simp [go.isUntypedNil])
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Set")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Set_reflElem_ptr pv T q p0 null _ hpv rfl hid $$ [$Hq] as Hq
    try wp_auto
    iapply HΦ
    iframe
  intro J F V _ _ T _ pv q p0 data dq bs Ψ hpv hid hT hlt
  have hv := reflect.reflElem_ptr_eq hpv
  have htyp : pv.typ_' = go.tok (go.PointerType T) := by rw [hv]
  have hflag : pv.flag' = W64 22 ||| W64 128 ||| W64 256 := by rw [hv]
  wp_start as ⟨#Hok, Hq, Hs, Hdec⟩
  unfold elemOk
  icases Hok with ⟨-, #Hun⟩
  wp_auto
  wp_apply wp_isNull data dq bs hlt $$ Hs as Hs
  cases hn : isNullB bs
  · -- not null: a nil `*q` gets a new `T`, then `*T`'s `JSONModelUnmarshal`
    try simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"IsNil")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_IsNil_reflElem_ptr pv T q (DFrac.own 1) p0 hpv $$ [$Hq] as Hq
    by_cases hp0 : p0 = null
    · subst hp0
      unfold ptrDec
      simp only [↓reduceIte, decide_true]
      wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Type pv (by rw [hflag]; exact indirFlag_ne) (by rw [hflag]; exact indirFlag_512)
      rw [htyp]; unfold go.tok
      wp_apply reflect.rtype.wp_Elem (T := go.PointerType T) (u := go.PointerType T) T null
        (typeQuery_elem_pointer T)
      try wp_auto
      try simp only [tok_fold]
      wp_apply reflect.wp_New (V := V) (T := T) as %p Hp
      try wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Set")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Set_reflElem_ptr pv T q null p _ hpv rfl hid $$ [$Hq] as Hq
      ispecialize Hdec $$ %p Hp
      try wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Interface")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Interface_reflElem_ptr pv T q (DFrac.own 1) p hpv $$ [$Hq] as Hq
      try wp_auto
      try simp only [hT, ↓reduceIte]
      try wp_auto
      unfold unmarshalAt
      wp_bind (App (App (Val #(methods _ _ _)) _) _)
      iapply Hun $$ %p %data %dq %bs %(Ψ p) %_ Hs Hdec
      inext
      iintro %err Hs Hret
      wp_auto
      iapply HΦ
      iframe Hs
      unfold ptrRet
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      iexists p
      iframe Hq Hret
      ipureintro; intro h; exact absurd rfl h
    · unfold ptrDec
      simp only [hp0, ↓reduceIte, decide_false]
      wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Interface")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Interface_reflElem_ptr pv T q (DFrac.own 1) p0 hpv $$ [$Hq] as Hq
      try wp_auto
      try simp only [hT, ↓reduceIte]
      try wp_auto
      unfold unmarshalAt
      wp_bind (App (App (Val #(methods _ _ _)) _) _)
      iapply Hun $$ %p0 %data %dq %bs %(Ψ p0) %_ Hs Hdec
      inext
      iintro %err Hs Hret
      wp_auto
      iapply HΦ
      iframe Hs
      unfold ptrRet
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      iexists p0
      iframe Hq Hret
      ipureintro; intro _; rfl
  · -- null: `*q` set to nil
    try simp only [↓reduceIte]
    wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Type pv (by rw [hflag]; exact indirFlag_ne) (by rw [hflag]; exact indirFlag_512)
    rw [htyp]
    wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType T) (u := go.PointerType T) 22 1
      (kindOf_pointer T) (directIfaceN_pointer T) (by simp [go.isInterfaceType])
      (by simp [go.isUntypedNil])
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Set")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Set_reflElem_ptr pv T q p0 null _ hpv rfl hid $$ [$Hq] as Hq
    try wp_auto
    iapply HΦ
    iframe Hs
    unfold ptrRet
    simp only [hn, ↓reduceIte]
    iframe
    try (ipureintro; rfl)

end proof

end encoding.json
end Perennial
