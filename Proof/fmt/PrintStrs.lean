/-
**`%q` of a `[]string` by the real printer** (`fmt/print.go`): `printArg` finds no case of its type switch and no method,
and calls `printValue(reflect.ValueOf(ss), 'q', 0)`, whose slice case writes `[`, each element by `printValue` at depth 1
(`handleMethods` of the string, then `fmtString`), and `]`. Perennial's `printValue` and `handleMethods` specs have neither
the slice case, nor depth above 0, nor a `string` (they leave it to `printArg`'s type switch), and its
`reflect.Value.Interface` spec has pointers only: the four calls are proved here from Perennial's specs of their callees.
Nothing is said of the text written. Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.fmt.SprintfOne
public import Perennial.Proof.reflect
public import Perennial.Golang.Theory.TypeSet

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem fmt.kindOf_string [GooseExts] [GoGlobalContext] : go.kindOf go.string = some 24 := by
  simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32,
    go.uint64, go.uintptr, go.float32, go.float64, go.complex64, go.complex128, go.string]

section reflect
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `Value.Interface()` of an indirect `Value` of a `string` variable `q`: its string. -/
theorem reflect.Value.wp_Interface_str [HasExt reflectExt] (v : reflect.Value) (q : Loc) (dq : DFrac) (s : GoString)
    (htyp : v.typ_' = go.tok go.string) (hptr : v.ptr' = interface.mkOk (go.PointerType go.string) #q)
    (hk : v.flag' &&& W64 31 = W64 24) (hf : v.flag' &&& W64 608 = W64 0) (hi : v.flag' &&& W64 128 ≠ W64 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! reflect.Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk go.string #s); q ↦{dq} s }} := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  have h0 : v.flag' ≠ W64 0 := by intro h; rw [h] at hk; simp at hk
  have hro : v.flag' &&& W64 96 = W64 0 := by
    rw [show W64 96 = W64 608 &&& W64 96 by decide, ← BitVec.and_assoc, hf]; simp
  have hm : v.flag' &&& W64 512 = W64 0 := by
    rw [show W64 512 = W64 608 &&& W64 512 by decide, ← BitVec.and_assoc, hf]; simp
  wp_start as Hq
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
  wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
  wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
  wp_apply reflect.flag.wp_kind
  rw [hk]
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_method_call; wp_call
  wp_auto
  rw [htyp]
  unfold go.tok
  haveI : go.NotLayoutModelled go.string := ⟨rfl⟩
  have hdk : reflect.directIfaceN 1 go.string = some false :=
    reflect.directIfaceN_of_kind (t := go.string) (u := go.string) (k := 24) 0 fmt.kindOf_string
      (by omega) (by omega)
  wp_apply reflect.wp_isDirectIface 1 go.string null false hdk
  simp only [hi, decide_false]
  wp_auto
  rw [hptr]
  wp_apply internal.reflectcore.wp_Load.1 (T := go.string) (Tu := go.string) q dq s rfl rfl $$ [$Hq] as Hq
  iapply HΦ
  iexact Hq

end reflect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

theorem fmt.strs_noMethodType : fmt.NoMethodType (go.SliceType go.string) := by
  refine ⟨?_, rfl, by go_type_set, by go_type_set, by go_type_set⟩
  unfold fmt.SwitchType
  simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16, go.int32,
    go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string, go.byte, reflect.Value.ty]

open fmt in
/-- `handleMethods('q')` of a `string`: it has no methods, so false. -/
theorem fmt.pp.wp_handleMethods_str_q (p : Loc) (s bs : GoString) (wid prec : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        isPrinterA (GF := GF) p (interface.mkOk go.string #s) bs noFlags wid prec }}
      (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"handleMethods")) (Val #(W32 113)))
    {{ RET #false; isPrinterA p (interface.mkOk go.string #s) bs noFlags wid prec }} := by
  have hF : go.typeSetContains go.string Formatter.ty = false := by go_type_set
  have hE : go.typeSetContains go.string go.error = false := by go_type_set
  have hS : go.typeSetContains go.string Stringer.ty = false := by go_type_set
  wp_start as Hp
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, Hval, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  iunfold fmtOwn at Hfmt
  icases Hfmt with ⟨Hfbuf, Hflags, Hwid, Hprec⟩
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  simp only [hF, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  simp only [hE, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  simp only [hS, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  iapply HΦ
  iunfold isPrinterA; iunfold fmtOwn; iframe

open fmt in
/-- `printValue(v, 'q', d)` at depth `d > 0` of the element `v` of a `[]string` (`Index`), the string at `q`. -/
theorem fmt.pp.wp_printValue_str_q [HasExt reflectExt] (p q : Loc) (dq : DFrac) (s bs : GoString) (x : GoInterface)
    (wid prec d : w64) (hd : 0 < sint.Z d) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinterA (GF := GF) p x bs noFlags wid prec ∗ q ↦{dq} s }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue"))
        (Val #(reflect.Value.mk (go.tok go.string) (interface.mkOk (go.PointerType go.string) #q)
          (W64 (24 : Nat) ||| W64 128 ||| W64 256)))) (Val #(W32 113))) (Val #d))
    {{ RET #(); ∃ (x' : GoInterface) (o : GoString), isPrinterA p x' (bs ++ o) noFlags wid prec ∗ q ↦{dq} s }} := by
  obtain ⟨hk31, hk0, -, -, hk96, hk512⟩ := reflect.elemFlag_bits 24 (by omega)
  have hf608 : (W64 (24 : Nat) ||| W64 128 ||| W64 256) &&& W64 608 = W64 0 := by decide
  have hf128 : (W64 (24 : Nat) ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0 := by decide
  wp_start as ⟨Hp, Hq⟩
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  rw [decide_eq_true (show sint.Z (W64 0) < sint.Z d by word)]
  wp_auto
  wp_apply reflect.Value.wp_IsValid
  wp_apply reflect.Value.wp_CanInterface _ hk0
  wp_apply reflect.Value.wp_Interface_str _ q dq s rfl rfl hk31 hf608 hf128 $$ [$Hq] as Hq
  wp_apply fmt.pp.wp_handleMethods_str_q p s bs wid prec $$
    [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
  · unfold isPrinterA; iframe
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v1, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  wp_apply reflect.Value.wp_Kind
  haveI : go.NotLayoutModelled go.string := ⟨rfl⟩
  wp_apply (reflect.Value.wp_String.1 (T := go.string) _ q dq s ⟨rfl, hk31⟩) $$ [$Hq] as Hq
  have hfs := fmt.pp.wp_fmtString (GF := GF) p interface.nil bs wid prec s verb_q (by simp)
    (fun h => absurd h (show verb_q ≠ verb_x by unfold verb_q verb_x; decide))
  rw [show (W32 (uint.nat verb_q : Int) : w32) = W32 113 from rfl] at hfs
  wp_apply hfs $$
    [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as ⟨%o, -, Hp⟩
  · unfold isPrinterA; iframe
  iapply HΦ
  iexists _, o
  iframe

open fmt in
set_option maxHeartbeats 4000000 in
/-- `printValue(v, 'q', 0)` of the `[]string` `v` held in the variable `q` (`ValueOf`). -/
theorem fmt.pp.wp_printValue_strs_q [HasExt reflectExt] (p q : Loc) (dq : DFrac) (sl : GoSlice) (ss : List GoString)
    (bs : GoString) (wid prec : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter (GF := GF) p bs noFlags wid prec ∗ q ↦ sl ∗ sl ↦*{dq} ss }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue"))
        (Val #(reflect.Value.mk (go.tok (go.SliceType go.string))
          (interface.mkOk (go.PointerType (go.SliceType go.string)) #q) (W64 (23 : Nat) ||| W64 128))))
        (Val #(W32 113))) (Val #(W64 0)))
    {{ RET #(); ∃ o : GoString, isPrinter p (bs ++ o) noFlags wid prec ∗ sl ↦*{dq} ss }} := by
  haveI : go.NotLayoutModelled go.string := ⟨rfl⟩
  have hk31 : (W64 (23 : Nat) ||| W64 128) &&& W64 31 = W64 23 := by decide
  have hf0 : (W64 (23 : Nat) ||| W64 128) ≠ W64 0 := by decide
  have hf512 : (W64 (23 : Nat) ||| W64 128) &&& W64 512 = W64 0 := by decide
  have hk96 : (W64 (23 : Nat) ||| W64 128) &&& W64 96 = W64 0 := by decide
  wp_start as ⟨Hp, Hq, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  iunfold isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  wp_auto
  wp_apply reflect.Value.wp_Kind
  wp_apply reflect.Value.wp_Type _ hf0 hf512
  have he : go.typeQuery .elem (go.SliceType go.string) 0 = some #(go.tok go.string) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at he ⊢
  wp_apply reflect.rtype.wp_Elem go.string null he
  unfold go.tok
  wp_apply reflect.rtype.wp_Kind (T := go.string) (u := go.string) 24 null fmt.kindOf_string
  iunfold fmtOwn at Hfmt
  icases Hfmt with ⟨Hfbuf, Hflags, Hwid, Hprec⟩
  wp_auto
  wp_apply fmt.buffer.wp_writeByte $$ Hbuf as Hbuf
  ihave Hp : isPrinterA p interface.nil (bs ++ [W8 91]) noFlags wid prec $$
      [Hbuf Hfbuf Hflags Hwid Hprec Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe]
  · unfold isPrinterA fmtOwn; iframe
  ihave HI : (∃ (i : w64) (x : GoInterface) (o : GoString),
      "i" ∷ i_ptr ↦ i ∗ "Hq" ∷ q ↦ sl ∗ "Hsl" ∷ sl ↦*{dq} ss ∗
      "Hp" ∷ isPrinterA p x (bs ++ o) noFlags wid prec ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len⌝ : IProp GF)
      $$ [i Hq Hsl Hp]
  · iexists W64 0, interface.nil, [W8 91]
    iframe
    ipureintro
    constructor <;> word
  wp_for HI
  wp_apply (reflect.Value.wp_Len (S := go.SliceType go.string) (E := go.string) _ q _ sl rfl rfl hk31) $$ [$Hq] as Hq
  cleanup_bool_decide
  wp_if_destruct
  · -- one more element
    obtain ⟨hi0, hilen⟩ := Hi
    have hilt : sint.Z i < sint.Z sl.len := by word
    have hlk : ss[sint.nat i]? = some (ss[sint.nat i]'(by word)) := List.getElem?_eq_getElem _
    generalize ss[sint.nat i]'(by word) = s at hlk
    unfold isPrinterA
    icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, Hval, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
    wp_join iprop(∃ o' : GoString, "Hbuf" ∷ bufferOwn (p.[pp, go!"buf"]) (bs ++ o') ∗
        "p" ∷ p_ptr ↦ p ∗ "i" ∷ i_ptr ↦ i) with [Hbuf p i] as ⟨%o', Hbuf, p, i⟩
    · wp_apply fmt.buffer.wp_writeByte $$ Hbuf as Hbuf
      rw [List.append_assoc]
      wp_join_done
    wp_apply (reflect.Value.wp_Index (V := GoString) (S := go.SliceType go.string) (E := go.string) (uE := go.string)
      24 _ q _ sl i fmt.kindOf_string rfl rfl hk31 hk96 hi0 hilt) $$ [$Hq] as Hq
    icases ownSlice_elem_acc (sint.Z i) s sl dq ss hi0 hlk $$ Hsl with ⟨He, Hclose⟩
    wp_apply (fmt.pp.wp_printValue_str_q p _ dq s (bs ++ o') x wid prec (W64 0 + W64 1) (by decide)) $$
      [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe $He] as ⟨%x', %o2, Hp, He⟩
    · unfold isPrinterA; iframe
    ihave Hsl := Hclose $$ He
    rw [list_set_getElem?_self _ _ _ hlk]
    rw [List.append_assoc]
    wp_for_post
    iframe
    iexists _, x', (o' ++ o2)
    iframe
    isplitl [Hp]
    · iExactEq Hp; rfl
    ipureintro
    constructor <;> word
  · unfold isPrinterA
    icases Hp with ⟨Hbuf, Hrest⟩
    wp_apply fmt.buffer.wp_writeByte $$ Hbuf as Hbuf
    iapply HΦ
    iexists o ++ [W8 93]
    unfold isPrinter isPrinterA
    rw [List.append_assoc]
    iframe

open fmt in
set_option maxHeartbeats 4000000 in
/-- **`printArg(ss, 'q')`** of a `[]string`. -/
theorem fmt.pp.printsArg_strs_q [HasExt reflectExt] (dq : DFrac) (sl : GoSlice) (ss : List GoString) :
    fmt.pp.printsArg (interface.mkOk (go.SliceType go.string) #sl) verb_q (sl ↦*{dq} ss : IProp GF) := by
  intro p bs
  have hnm : fmt.NoMethodType (go.SliceType go.string) := fmt.strs_noMethodType (hG := hG)
  have hsw := hnm.1
  simp only [fmt.SwitchType, not_or] at hsw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hsw
  have wp_hm : fmt.pp.handleMethods.spec (GF := GF) (hG := hG) := fmt.pp.wp_handleMethods
  have hhm := wp_hm.2 p (interface.mkOk (go.SliceType go.string) #sl)
    ⟨go.SliceType go.string, #sl⟩ bs noFlags (W64 0) (W64 0) verb_q rfl hnm rfl (by unfold verb_q; decide)
  rw [show (W32 (uint.nat verb_q : Int) : w32) = W32 113 from rfl] at hhm ⊢
  wp_start as ⟨Hp, Hsl⟩
  iunfold isPrinter at Hp
  icases Hp with ⟨%x0, Hp⟩
  iunfold isPrinterA at Hp
  icases Hp with ⟨Hbuf, Hfmt, Hib, Harg, ⟨%v0, Hval⟩, Hreo, Hgood, Hpan, Herr, Hwrap, Hwe⟩
  repeat' (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, ↓reduceIte, decide_false])
  wp_apply hhm $$ [Hbuf Hfmt Hib Harg Hval Hreo Hgood Hpan Herr Hwrap Hwe] as Hp
  · unfold isPrinterA; iframe
  have hks : go.kindOf (go.SliceType go.string) = some 23 := rfl
  have hdi : reflect.directIfaceN 1 (go.SliceType go.string) = some false :=
    reflect.directIfaceN_of_kind (t := go.SliceType go.string) (u := go.SliceType go.string) 0 hks (by omega) (by omega)
  wp_apply (reflect.wp_ValueOf.2.1 (V := GoSlice) (t := go.SliceType go.string) (u := go.SliceType go.string)
    23 1 sl hks hdi rfl) as %q Hq
  wp_apply (fmt.pp.wp_printValue_strs_q p q dq sl ss bs (W64 0) (W64 0)) $$ [Hp $Hq $Hsl] as ⟨%o, Hp, Hsl⟩
  · unfold isPrinter; iexists _; iexact Hp
  iapply HΦ
  iexists o
  iframe

end proof

end Perennial
