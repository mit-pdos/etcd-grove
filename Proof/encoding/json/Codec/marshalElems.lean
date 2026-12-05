/-
The proof of `marshalElems` (`Spec/encoding/json/Codec/marshalElems.lean`; #85 M1, 2026-12-04): a nil
`v` returns at once, and so does a `v` with `MarshalJSON` or `MarshalText`; else `reflect.TypeOf(v)`'s
kind, its element's kind and the element's method set (`Zero(et).Interface()` asserted to
`modelMarshalerPtr`) decide the route as `MarshalElemsNone` does; on the slice route
`reflect.ValueOf(v)` holds the slice header in a cell (`ValueOf.2`), `IsNil` and `Len` read it, and
the loop indexes each element (`Index`), writes `null` for a nil one, and otherwise calls its
method through `Interface` (`elemPre`'s contract), appending the bytes.
-/
module

public import Spec.encoding.json.Codec.marshalElems
public import Spec.encoding.json.Codec.nesting
public import Proof.encoding.json.ReflectLemmas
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

set_option maxHeartbeats 4000000 in
theorem marshalElems.wp_proof [HasExt reflectExt]
    (wp_nesting : nesting.spec (GF := GF) (hG := hG)) :
    marshalElems.spec (GF := GF) (hG := hG) := by
  refine ⟨?hnone, ?hslice⟩
  case hslice =>
    intro T s dq es R hT
    wp_start as ⟨Hs, Hel⟩
    try wp_auto
    have hu : go.typeSetContains (go.SliceType (go.PointerType T)) Marshaler.ty = false := by
      go_type_set
    have ha : go.typeSetContains (go.SliceType (go.PointerType T)) textAppender.ty = false := by
      go_type_set
    have ht : go.typeSetContains (go.SliceType (go.PointerType T)) textMarshaler.ty = false := by
      go_type_set
    try simp only [hu, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    try simp only [ha, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    try simp only [ht, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply reflect.wp_TypeOf.1
    try wp_auto
    unfold go.tok
    wp_apply reflect.rtype.wp_Kind (T := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) 23 null (kindOf_slice _)
    try wp_auto
    wp_apply reflect.rtype.wp_Elem (T := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) (go.PointerType T) null
      (typeQuery_elem_slice _ (go.PointerType T))
    try wp_auto
    unfold go.tok
    wp_apply reflect.rtype.wp_Kind (T := go.PointerType T) (u := go.PointerType T) 22 null
      (kindOf_pointer T)
    try wp_auto
    simp only [tok_fold]
    wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType T) (u := go.PointerType T) 22 1
      (kindOf_pointer T) (directIfaceN_pointer T) (by simp [go.isInterfaceType])
      (by simp [go.isUntypedNil])
    wp_apply reflect.Value.wp_Interface.1 _ T (zero_val Loc) rfl rfl
      (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
    simp only [hT]
    try wp_auto
    have hdir : reflect.directIfaceN 1 (go.SliceType (go.PointerType T)) = some false := by
      simpa [reflect.directKind] using
        reflect.directIfaceN_of_kind (t := go.SliceType (go.PointerType T))
          (u := go.SliceType (go.PointerType T)) 0 (kindOf_slice _) (by omega) (by omega)
    wp_apply reflect.wp_ValueOf.2.1 (V := GoSlice) (t := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) 23 1 s (kindOf_slice _) hdir
      (by simp [go.isInterfaceType]) as %q Hq
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"IsNil")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_IsNil.2.1 _ (t := go.SliceType (go.PointerType T))
      (e := go.PointerType T) q (DFrac.own 1) s
      (by show (W64 ((23 : Nat) : Int) ||| W64 128) &&& W64 31 = W64 23; decide) rfl $$ [$Hq] as Hq
    by_cases hnil : s = slice.nil
    · rw [decide_eq_true hnil]
      try wp_auto
      wp_apply wp_string_to_bytes as %nb ⟨Hnb, Hnbc⟩
      try wp_auto
      iapply HΦ
      simp only [sliceBytes, hnil, ↓reduceIte]
      iframe
    rw [decide_eq_false hnil]
    try wp_auto
    wp_apply wp_string_to_bytes as %b0 ⟨Hb0, Hb0c⟩
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Len")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Len (S := go.SliceType (go.PointerType T)) (E := go.PointerType T)
      _ q (DFrac.own 1) s rfl rfl
      (by show (W64 ((23 : Nat) : Int) ||| W64 128) &&& W64 31 = W64 23; decide) $$ [$Hq] as Hq
    try wp_auto
    ihave %Hlen := ownSlice_len $$ Hs
    simp only [List.length_map] at Hlen
    -- the loop: after `k` elements, `b` holds `[` and their encodings separated by `,`
    ihave HI : (∃ (k : Nat) (bk : GoSlice),
      "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "b" ∷ b_ptr ↦ bk ∗
      "Hb" ∷ bk ↦* ([W8 91] ++ (List.intersperse [W8 44] ((es.take k).map Prod.snd)).flatten) ∗
      "Hbc" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗
      "Hs" ∷ s ↦*{dq} List.map Prod.fst es ∗
      "Hel" ∷ ([∗list] i ↦ e ∈ es, elemPre T e.1 e.2 (R i)) ∗
      "Hq" ∷ q ↦ s ∗ "%Hk" ∷ ⌜k ≤ es.length⌝ : IProp GF) $$ [i b Hb0 Hb0c Hs Hel Hq]
    · iexists 0, b0
      iframe
      try simp only [List.take_zero, List.map_nil, List.intersperse_nil, List.flatten_nil,
        List.append_nil]
      try iframe
      try (ipureintro; omega)
    have hlenZ : sint.Z s.len = es.length := by
      have h1 := Hlen.1; have h2 := Hlen.2
      have h3 : sint.Z s.len = s.len.toInt := rfl
      have h4 : sint.nat s.len = s.len.toInt.toNat := rfl
      omega
    have hlen63 : es.length < 2 ^ 63 := by
      have h : s.len.toInt < 2 ^ 63 := by simpa using s.len.toInt_lt
      have h2 : sint.Z s.len = s.len.toInt := rfl
      omega
    wp_for HI
    have hkZ : sint.Z (W64 (k : Int)) = k := by word
    by_cases hlt : k < es.length
    · have hc : decide (sint.Z (W64 (k : Int)) < sint.Z s.len) = true := by
        rw [hkZ, hlenZ]; simp [hlt]
      rw [hc]
      simp only [↓reduceIte]
      try wp_auto
      -- `if i > 0 { b = append(b, ',') }`
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ bk2 : GoSlice, b_ptr ↦ bk2 ∗
          bk2 ↦* (([W8 91] ++ (List.intersperse [W8 44] ((es.take k).map Prod.snd)).flatten) ++
            (if k = 0 then [] else [W8 44])) ∗ ownSliceCap w8 bk2 (DFrac.own 1)))) $$ [b Hb Hbc]
      · rw [hkZ]
        by_cases hk0 : k = 0
        · have h0 : decide ((0 : Int) < (k : Int)) = false := by simp [hk0]
          rw [show sint.Z (W64 0) = 0 from rfl, h0]
          wp_auto
          isplitl []
          · ipureintro; rfl
          iexists bk
          simp only [hk0, ↓reduceIte, List.append_nil]
          iframe
        · have h0 : decide ((0 : Int) < (k : Int)) = true := by simp; omega
          rw [show sint.Z (W64 0) = 0 from rfl, h0]
          wp_auto
          wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
            (Val (LiteralValueV _)))
          iapply wp_slice_literal (V := w8) (t := go.byte) [W8 44]
          wp_auto
          isplitl []
          · ipureintro; rfl
          iintro %lit ⟨Hlit, -⟩
          wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hbc $Hlit] as %b1 ⟨Hb1, Hcap1, -⟩
          try wp_auto
          isplitl []
          · ipureintro; rfl
          iexists b1
          simp only [hk0, ↓reduceIte]
          iframe
      iintro %v ⟨%Hv, %bk2, b, Hb, Hbc⟩
      subst Hv
      try wp_auto
      -- `ev := rv.Index(i)`
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Index")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Index (V := Loc) (S := go.SliceType (go.PointerType T))
        (E := go.PointerType T) (uE := go.PointerType T) 22 _ q (DFrac.own 1) s (W64 (k : Int))
        (kindOf_pointer T) rfl rfl
        (by show (W64 ((23 : Nat) : Int) ||| W64 128) &&& W64 31 = W64 23; decide)
        (by show (W64 ((23 : Nat) : Int) ||| W64 128) &&& W64 96 = W64 0; decide)
        (by rw [hkZ]; omega) (by rw [hkZ, hlenZ]; exact_mod_cast hlt) $$ [$Hq] as Hq
      try wp_auto
      obtain ⟨e, he⟩ : ∃ e, es[k]? = some e := ⟨es[k], List.getElem?_eq_getElem hlt⟩
      have hef : (List.map Prod.fst es)[(sint.Z (W64 (k : Int))).toNat]? = some e.1 := by
        rw [hkZ]; simp [he]
      ihave ⟨He, Hsclose⟩ := ownSlice_elem_acc (sint.Z (W64 (k : Int))) e.1 s dq _
        (by rw [hkZ]; omega) hef $$ Hs
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"IsNil")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_IsNil.2.2.2 _ (t := go.PointerType T) (e := T) _ dq e.1
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 31 = W64 22; decide)
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 512 = W64 0; decide)
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0; decide)
        rfl $$ [$He] as He
      have hset : (List.map Prod.fst es).set (sint.Z (W64 (k : Int))).toNat e.1 =
          List.map Prod.fst es := by
        rw [hkZ, Int.toNat_natCast]
        exact list_set_of_getElem? _ _ _ (by simp [he])
      have hk1 : W64 (((k + 1 : Nat)) : Int) = W64 (k : Int) + W64 1 := by word
      have hset2 : es.set k e = es := list_set_of_getElem? _ _ _ he
      ihave ⟨Hep, Helclose⟩ := (BigSepL.bigSepL_lookup_acc (PROP := IProp GF)
        (Φ := fun i (e : Loc × List w8) => elemPre T e.1 e.2 (R i)) he).1 $$ Hel
      ihave Hep : iprop(⌜e.1 = null ∧ e.2 = nullBytes⌝ ∨
          (⌜e.1 ≠ null ∧ elemShallow e.2⌝ ∗ elemEnc T e.1 e.2 (R k) ∗ R k)) $$ [Hep]
      · unfold elemPre; iexact Hep
      by_cases hn : e.1 = null
      · rw [decide_eq_true hn]
        try wp_auto
        wp_apply wp_string_to_bytes as %nb ⟨Hnb, Hnbc⟩
        wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hbc $Hnb] as %b1 ⟨Hb1, Hcap1, -⟩
        try wp_auto
        icases Hep with (%Hp | ⟨%Hne, -, -⟩)
        · ihave Hs := Hsclose $$ He
          ihave Hel := Helclose $$ %e []
          · unfold elemPre; ileft; ipureintro; exact Hp
          rw [hset, hset2]
          wp_for_post
          iframe
          iexists k + 1, b1
          iframe
          rw [arrPrefix_succ es k e he, Hp.2, hk1]
          simp only [nullBytes]
          iframe
          ipureintro; omega
        · exact absurd hn Hne.1
      icases Hep with (%Hp | ⟨%Hsh, #Henc, HR⟩)
      · exact absurd Hp.1 hn
      rw [decide_eq_false hn]
      try wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Interface")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Interface.2 _ (P := go.PointerType T) (E := T) _ dq e.1 rfl rfl
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 31 = W64 22; decide)
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 608 = W64 0; decide)
        (by show (W64 ((22 : Nat) : Int) ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0; decide)
        $$ [$He] as He
      try wp_auto
      simp only [hT, ↓reduceIte]
      try wp_auto
      wp_bind (App (Val #(methods _ _ _)) (Val _))
      ihave Henc' := Henc
      unfold elemEnc
      iapply Henc' $$ [HR]
      · iexact HR
      inext
      iintro %eb Heb Hebc HR
      try wp_auto
      wp_apply wp_nesting eb (DFrac.own 1) e.2 Hsh.2.1 $$ [$Heb] as Heb
      try wp_auto
      have hdeep : decide (uint.Z (W64 10000) ≤
          uint.Z (models_lab.jsoncodec.nestRun (W64 0) (W64 0) false e.2)) = false := by
        have h := Hsh.2.2
        have h0 : uint.Z (W64 10000) = 10000 := rfl
        rw [h0]; simp only [decide_eq_false_iff_not]; omega
      rw [hdeep]
      try wp_auto
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hbc $Heb] as %b1 ⟨Hb1, Hcap1, -⟩
      try wp_auto
      ihave Hs := Hsclose $$ He
      ihave Hel := Helclose $$ %e [Henc HR]
      · unfold elemPre; iright; iframe
        isplitl []
        · ipureintro; exact Hsh
        unfold elemEnc; iexact Henc
      rw [hset, hset2]
      wp_for_post
      iframe
      iexists k + 1, b1
      iframe
      rw [arrPrefix_succ es k e he, hk1]
      iframe
      ipureintro; omega
    · have hc : decide (sint.Z (W64 (k : Int)) < sint.Z s.len) = false := by
        rw [hkZ, hlenZ]; simp; omega
      have hke : k = es.length := by omega
      subst hke
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
        (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := w8) (t := go.byte) [W8 93]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hb $Hbc $Hlit] as %b1 ⟨Hb1, Hcap1, -⟩
      try wp_auto
      iapply HΦ
      simp only [sliceBytes, hnil, ↓reduceIte, arrBytes, List.take_length, List.append_assoc]
      iframe
  intro v hnone
  rcases v with ⟨P, x⟩ | _
  · simp only [marshalElemsNone] at hnone
    wp_start as #Hinit
    try wp_auto
    cases hu : go.typeSetContains P Marshaler.ty
    case true =>
      try simp only [hu, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
    try simp only [hu, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    cases ha : go.typeSetContains P textAppender.ty
    case true =>
      try simp only [ha, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
    try simp only [ha, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    cases ht : go.typeSetContains P textMarshaler.ty
    case true =>
      try simp only [ht, ↓reduceIte]
      try wp_auto
      iapply HΦ
      itrivial
    try simp only [ht, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    wp_apply reflect.wp_TypeOf.1
    try wp_auto
    cases hnone with
    | other uT k hk h23 =>
      unfold go.tok
      wp_apply reflect.rtype.wp_Kind (T := P) (u := uT) k null hk
      try wp_auto
      have hlt := reflect.kindOf_lt hk
      have n23 : W64 (k : Int) ≠ W64 23 := by intro he; apply h23; word
      try rw [decide_eq_false n23]
      try wp_auto
      iapply HΦ
      itrivial
    | slice E uE kE hkE h22 =>
      unfold go.tok
      wp_apply reflect.rtype.wp_Kind (T := P) (u := go.SliceType E) 23 null (kindOf_slice _)
      try wp_auto
      wp_apply reflect.rtype.wp_Elem (T := P) (u := go.SliceType E) E null (typeQuery_elem_slice P E)
      try wp_auto
      unfold go.tok
      wp_apply reflect.rtype.wp_Kind (T := E) (u := uE) kE null hkE
      try wp_auto
      have hlt := reflect.kindOf_lt hkE
      have n22 : W64 (kE : Int) ≠ W64 22 := by intro he; apply h22; word
      try rw [decide_eq_false n22]
      try wp_auto
      iapply HΦ
      itrivial
    | slicePtr E hE =>
      unfold go.tok
      wp_apply reflect.rtype.wp_Kind (T := P) (u := go.SliceType (go.PointerType E)) 23 null
        (kindOf_slice _)
      try wp_auto
      wp_apply reflect.rtype.wp_Elem (T := P) (u := go.SliceType (go.PointerType E))
        (go.PointerType E) null (typeQuery_elem_slice P (go.PointerType E))
      try wp_auto
      unfold go.tok
      wp_apply reflect.rtype.wp_Kind (T := go.PointerType E) (u := go.PointerType E) 22 null
        (kindOf_pointer E)
      try wp_auto
      simp only [tok_fold]
      wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType E) (u := go.PointerType E) 22 1
        (kindOf_pointer E) (directIfaceN_pointer E) (by simp [go.isInterfaceType])
        (by simp [go.isUntypedNil])
      wp_apply reflect.Value.wp_Interface.1 _ E (zero_val Loc) rfl rfl
        (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
      simp only [hE]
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
