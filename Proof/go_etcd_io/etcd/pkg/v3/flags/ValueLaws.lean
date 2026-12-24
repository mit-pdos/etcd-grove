/-
The values of `pkg/v3/flags` as flags of a `flag.FlagSet`: for each type, that its pointer can be a flag's value
(`flag.isFlagValue`), what its `String` returns (`flag.valueString`) and what its `Set` does (`flag.valueSet`), over the
type's predicate (`Defs.lean`): what `FlagSet.Var` and `FlagSet.Parse` ask of a value. `IgnoredFlag` is a boolean flag.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag__IsBoolFlag
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__Set
public import Spec.go_etcd_io.etcd.pkg.v3.flags.StringsValue__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.uint32Value__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__Set
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs__String
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs__Set

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section values
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.SelectiveStringValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flags.StringsValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flags.uint32Value_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flags.UniqueStringsValue_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flags.UniqueURLs_ok (p : Loc) : ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty p) := by
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %h
  exfalso
  revert h
  go_type_set
  simp

theorem flags.IgnoredFlag_ok (wp_IsBoolFlag : flags.IgnoredFlag.IsBoolFlag.spec (GF := GF) (hG := hG)) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢ flag.isFlagValue (GF := GF) (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty p) := by
  iintro #Hpkg
  unfold flag.isFlagValue
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro - !> %Φ - HΦ
  iapply wp_IsBoolFlag p $$ Hpkg
  inext
  iintro -
  iapply HΦ
  itrivial

theorem flags.IgnoredFlag_string (wp_String : flags.IgnoredFlag.String.spec (GF := GF) (hG := hG)) (p : Loc) 
    :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty p) go!"" iprop(True) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p  $$ Hpkg HΦ

theorem flags.SelectiveStringValue_string (wp_String : flags.SelectiveStringValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (valids : List GoString) (v : GoString)
    :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty p) v (flags.ownSelective p valids v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p valids v $$ [Hp] HΦ
  iframe Hp Hpkg

theorem flags.StringsValue_string (wp_String : flags.StringsValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (ss : List GoString)
    (hj : (flags.joinComma ss).length < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty p) (flags.joinComma ss) (flags.ownStrings p ss) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p ss hj $$ [Hp] HΦ
  iframe Hp Hpkg

theorem flags.uint32Value_string (wp_String : flags.uint32Value.String.spec (GF := GF) (hG := hG)) (p : Loc) (v : w32)
    :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty p) (_root_.Perennial.internal.strconv.fmtUint (W64 (uint.Z v)) (W64 10)) iprop(p ↦ v) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p v $$ [Hp] HΦ
  iframe Hp Hpkg

theorem flags.UniqueStringsValue_string (wp_String : flags.UniqueStringsValue.String.spec (GF := GF) (hG := hG)) (p : Loc) (l : List GoString)
    (hl : l.length ≤ 2 ^ 62) (hj : (flags.joinComma l).length < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty p) (flags.joinComma l) (flags.ownUniqueStrings p l) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p l hl hj $$ [Hp] HΦ
  iframe Hp Hpkg

theorem flags.UniqueURLs_string (wp_String : flags.UniqueURLs.String.spec (GF := GF) (hG := hG)) (p : Loc) (st : flags.URLsSt)
    (hl : st.texts.length ≤ 2 ^ 62) (hj : (flags.joinComma st.texts).length < 2 ^ 61) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueString (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty p) (flags.joinComma st.texts) (flags.ownUniqueURLs p st) := by
  iintro #Hpkg
  unfold flag.valueString
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_String p st hl hj $$ [Hp] HΦ
  iframe Hp Hpkg

theorem flags.SelectiveStringValue_set (wp_Set : flags.SelectiveStringValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (valids : List GoString) (v s : GoString)
    (hs : s ∈ valids) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty p) s (flags.ownSelective p valids v)
        (flags.ownSelective p valids s) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p valids v s hs $$ [Hp]
  · iframe Hp Hpkg
  inext
  iintro H
  iapply HΦ
  iexact H

theorem flags.UniqueStringsValue_set (wp_Set : flags.UniqueStringsValue.Set.spec (GF := GF) (hG := hG)) (p : Loc) (l0 : List GoString) (s : GoString)
    :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty p) s (flags.ownUniqueStrings p l0)
        iprop(∃ l, ⌜flags.sortedSet l (_root_.Perennial.strings.split s go!",")⌝ ∗ flags.ownUniqueStrings p l) := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p l0 s $$ [Hp]
  · iframe Hp Hpkg
  inext
  iintro %x H
  iapply HΦ
  iexists x
  iexact H

theorem flags.UniqueURLs_set (wp_Set : flags.UniqueURLs.Set.spec (GF := GF) (hG := hG)) (p : Loc) (st : flags.URLsSt) (s : GoString)
    (hs : s ∈ st.texts ∨ s ∈ st.allowed ∨ types.plainPeerURL s) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ⊢
      flag.valueSet (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty p) s (flags.ownUniqueURLs p st)
        iprop(∃ st', ⌜flags.urlsSet st s st'⌝ ∗ flags.ownUniqueURLs p st') := by
  iintro #Hpkg
  unfold flag.valueSet
  iexists ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ Hp HΦ
  iapply wp_Set p st s hs $$ [Hp]
  · iframe Hp Hpkg
  inext
  iintro %x H
  iapply HΦ
  iexists x
  iexact H

end values

end EtcdGrove
end Perennial
