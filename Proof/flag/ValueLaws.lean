/-
The contracts of the built-in flag values (`Proof/flag/Values.lean`), from their methods' specs: `_ok`
(`isFlagValue`), `_string` (`valueString`; a duration's text is not known, `valueText`) and `_set` (`valueSet`).
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Values
public import Spec.flag.boolValue__String
public import Spec.flag.intValue__String
public import Spec.flag.int64Value__String
public import Spec.flag.uintValue__String
public import Spec.flag.uint64Value__String
public import Spec.flag.stringValue__String
public import Spec.flag.durationValue__String
public import Spec.flag.boolValue__IsBoolFlag
public import Spec.flag.boolValue__Set
public import Spec.flag.stringValue__Set
public import Spec.flag.uintValue__Set
public import Spec.flag.uint64Value__Set
public import Spec.flag.int64Value__Set
public import Spec.flag.durationValue__Set

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section values
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.boolValue_ok (wp_IsBoolFlag : flag.boolValue.IsBoolFlag.spec (GF := GF) (hG := hG)) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.boolValue.ty p) := by
  iintro #Hpkg
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.boolValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro - !> %Φ - HΦ
  iapply wp_IsBoolFlag p $$ Hpkg
  inext
  iintro -
  iapply HΦ
  itrivial

theorem flag.intValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.intValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.intValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.int64Value_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.int64Value.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.int64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.uintValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.uintValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uintValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.uint64Value_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.uint64Value.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uint64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.stringValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.stringValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.stringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.durationValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.flag.durationValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.durationValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flag.boolValue_string (wp_String : flag.boolValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.boolValue.ty p) (if v then go!"true" else go!"false") iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.boolValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.intValue_string (wp_String : flag.intValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.intValue.ty p) (_root_.Perennial.internal.strconv.fmtInt v (W64 10)) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.intValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.int64Value_string (wp_String : flag.int64Value.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.int64Value.ty p) (_root_.Perennial.internal.strconv.fmtInt v (W64 10)) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.int64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.uintValue_string (wp_String : flag.uintValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.uintValue.ty p) (_root_.Perennial.internal.strconv.fmtUint v (W64 10)) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uintValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.uint64Value_string (wp_String : flag.uint64Value.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.uint64Value.ty p) (_root_.Perennial.internal.strconv.fmtUint v (W64 10)) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uint64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.stringValue_string (wp_String : flag.stringValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.flag.stringValue.ty p) (v) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.stringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro Hp
  iapply HΦ 
  iframe Hp


theorem flag.durationValue_string (wp_String : flag.durationValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : _root_.Perennial.time.Duration) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueText (flag.ptrValue _root_.Perennial.flag.durationValue.ty p) (fun _ => True) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueText
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.durationValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iintro %t Hp
  iapply HΦ $$ %t
  iframe Hp

theorem flag.boolValue_set (wp_Set : flag.boolValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v v' : Bool) (s : GoString)
    (hs : _root_.Perennial.internal.strconv.parseBool s = some v') :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.boolValue.ty p) s iprop(p ↦ v) iprop(p ↦ v') := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.boolValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v v' s hs $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

theorem flag.stringValue_set (wp_Set : flag.stringValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v s : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.stringValue.ty p) s iprop(p ↦ v) iprop(p ↦ s) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.stringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v s $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

theorem flag.uintValue_set (wp_Set : flag.uintValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v n : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.uintValue.ty p) (_root_.Perennial.internal.strconv.fmtUint n (W64 10)) iprop(p ↦ v) iprop(p ↦ n) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uintValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v n $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

theorem flag.uint64Value_set (wp_Set : flag.uint64Value.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v n : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.uint64Value.ty p) (_root_.Perennial.internal.strconv.fmtUint n (W64 10)) iprop(p ↦ v) iprop(p ↦ n) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.uint64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v n $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

theorem flag.int64Value_set (wp_Set : flag.int64Value.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v n : w64)
    (hn : 0 ≤ sint.Z n) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.int64Value.ty p) (_root_.Perennial.internal.strconv.fmtInt n (W64 10)) iprop(p ↦ v) iprop(p ↦ n) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.int64Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v n hn $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

theorem flag.durationValue_set (wp_Set : flag.durationValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (v d : _root_.Perennial.time.Duration)
    (hd : 0 ≤ sint.Z d) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.flag.durationValue.ty p) (time.durationText (sint.nat d)) iprop(p ↦ v) iprop(p ↦ d) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.flag.durationValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p v d hd $$ [Hp]
  · iframe Hp; iexact Hpkg
  inext
  iexact HΦ

end values

end EtcdGrove
end Perennial
