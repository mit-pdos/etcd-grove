/-
The proof of `unmarshalSlice` (`Spec/encoding/json/Codec/unmarshalSlice.lean`) into a nil slice
variable: `null` sets it to `reflect.Zero`'s nil slice; a value that is not an array is an
`UnmarshalTypeError`; an array is decoded by the loop, whose invariant holds the slice `s` with
`len = cap`, its first `n` elements the decoded pointers and the rest of its capacity nil
(`ownSliceCapZero`: `Grow` and `SetLen` keep it so, Perennial `slice-cap-zero`), the elements left
(`arrLoop` from `k`) with their deposits, and the decoded ones' outcomes; at the end `SetLen(n)`,
or for no element `reflect.MakeSlice(t, 0, 0)`.
-/
module

public import Spec.encoding.json.Codec.unmarshalSlice
public import Spec.encoding.json.Codec.unmarshalPtr
public import Spec.encoding.json.Codec.skipSpace
public import Spec.encoding.json.Codec.jsonKind
public import Proof.encoding.json.SliceLoop
public import Proof.encoding.json.ReflectLemmas
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.reflect.Results

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

theorem sliceFlag_ne : (W64 23 ||| W64 128 ||| W64 256 : w64) ≠ W64 0 := by decide
theorem sliceFlag_512 : (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 512 = W64 0 := by decide
theorem sliceFlag_31 : (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 31 = W64 23 := by decide
theorem sliceFlag_96 : (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 96 = W64 0 := by decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions] [reflect.Assumptions]

theorem directIfaceN_slice (E : go.GoType) :
    reflect.directIfaceN 1 (go.SliceType E) = some false := by
  simpa [reflect.directKind] using
    reflect.directIfaceN_of_kind (t := go.SliceType E) (u := go.SliceType E) (k := 23) 0
      (kindOf_slice E) (by omega) (by omega)

theorem reflElem_slice_eq {v : reflect.Value} {E : go.GoType} {q : Loc}
    (h : reflect.reflElem v (go.SliceType E) q) :
    v = reflect.Value.mk (go.tok (go.SliceType E))
      (interface.mkOk (go.PointerType (go.SliceType E)) #q) (W64 23 ||| W64 128 ||| W64 256) := by
  obtain ⟨k, hk', hv⟩ := h
  rw [show _root_.Perennial.underlying (go.SliceType E) = go.SliceType E from
    go.is_underlying, kindOf_slice] at hk'
  cases hk'
  exact hv


/-- One element of the loop: `unmarshalPtr` at the element's nil slot `ref`, by its first part for
an element that is not `null` (valid by itself, `elem_valid`), by its second for `null`. -/
theorem unmarshalPtr_elem [HasExt reflectExt] (wp_unmarshalPtr : unmarshalPtr.spec (GF := GF) (hG := hG))
    (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    {T : go.GoType} [IntoValTyped (GF := GF) V T] (pv : reflect.Value) (ref : Loc)
    (d : GoSlice) (dq : DFrac) (e : List w8) (Ψ : List w8 → Loc → Bool → IProp GF)
    (hpv : reflect.reflElem pv (go.PointerType T) ref) (hid : go.identByName (go.PointerType T) = true)
    (hT : go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true)
    (hscan : JsonScan.scanL e true = (0, e.length)) (hlen : e.length < 2 ^ 64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J JsonScan.scanF T ∗
        ref ↦ (null : Loc) ∗ d ↦*{dq} e ∗ elemDec (V := V) J T Ψ e }}
      (App (App (Val (@! encoding.json.unmarshalPtr)) (Val #pv)) (Val #d))
    {{ (err : GoInterface), RET #err; d ↦*{dq} e ∗
        ∃ (p : Loc) (ok : Bool), ref ↦ p ∗ ⌜err = interface.nil ↔ ok = true⌝ ∗
          elemRet Ψ e (p, ok) }} := by
  have hval := elem_valid hscan hlen
  have hlt := leadSpace_lt_of_valid scanNonSpace_scanF hval
  iintro %Φ ⟨#Hinit, #Hok, Href, Hd, Hdec⟩ HΦ
  unfold elemDec elemRet
  cases hn : isNullB e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_apply wp_unmarshalPtr.1 J JsonScan.scanF (V := V) (T := T) pv ref null d dq e (Ψ e) hpv hid hT
      hlt $$ [$Hinit $Hok $Href $Hd $Hdec] as %err ⟨Hd, Hret⟩
    unfold ptrRet
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    icases Hret with ⟨%p, Href, -, Hr⟩
    icases Hr with (⟨-, %ok, %Hok, HΨ⟩ | ⟨%Hbad, -⟩)
    · iapply HΦ
      iframe Hd
      iexists p, ok
      iframe
      ipureintro; exact Hok
    · exact absurd hval Hbad.1
  · simp only [↓reduceIte]
    wp_apply wp_unmarshalPtr.2 T pv ref null d dq e hpv hid hlt hn $$ [$Hinit $Href $Hd]
      as ⟨Hd, Href⟩
    iapply HΦ
    iframe Hd
    iexists null, true
    iframe
    ipureintro; simp

theorem unmarshalSlice.wp_proof [HasExt reflectExt]
    (wp_skipSpace : skipSpace.spec (GF := GF) (hG := hG))
    (wp_jsonKind : jsonKind.spec (GF := GF) (hG := hG))
    (wp_unmarshalPtr : unmarshalPtr.spec (GF := GF) (hG := hG)) :
    unmarshalSlice.spec (GF := GF) (hG := hG) := by
  intro J V _ _ T _ pm sv q data dq bs Ψ hsv hid hT hval
  have hv := reflElem_slice_eq hsv
  subst hv
  wp_start as ⟨#Hok, Hq, Hs, Hdec⟩
  unfold elemOk
  icases Hok with ⟨#Hsc, #Hun⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlt := leadSpace_lt_of_valid scanNonSpace_scanF hval
  wp_auto
  wp_apply wp_skipSpace data dq bs $$ Hs as Hs
  have hiZ : sint.Z (W64 (leadSpace bs : Int)) = leadSpace bs := by
    have := Hlen.1; have := Hlen.2; unfold sint.nat at *; word
  have hdl : sint.Z data.len = bs.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hiN : sint.nat (W64 (leadSpace bs : Int)) = leadSpace bs := by
    have h := hiZ; simp only [sint.nat, sint.Z] at h ⊢; omega
  obtain ⟨x, hx⟩ : ∃ x, bs[leadSpace bs]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hiZ]; omega, by rw [hiZ, hdl]; omega⟩)]
  wp_apply wp_load_slice_index _ _ _ _ x (by rw [hiZ]; omega) $$ [Hs] with Hs
  · iframe; ipureintro; rw [hiZ]; simpa using hx
  try wp_auto
  wp_if_destruct
  · -- `null`: `*q` set to `reflect.Zero`'s nil slice
    have hn : isNullB bs = true := by unfold isNullB; simp [hx]
    have hna : arrElems bs = none := by
      unfold arrElems; rw [if_neg]; rw [hx]; decide
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Type _ sliceFlag_ne sliceFlag_512
    wp_apply reflect.wp_Zero.1 (V := GoSlice) (T := go.SliceType (go.PointerType T))
      (u := go.SliceType (go.PointerType T)) 23 1 (kindOf_slice _) (directIfaceN_slice _) as %z Hz
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Set")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Set_reflElem_slice _ (go.PointerType T) q z slice.nil
      (zero_val GoSlice) hsv hid $$ [$Hq $Hz] as Hq
    try wp_auto
    iapply HΦ
    iframe Hs
    unfold sliceRet; rw [hna]; simp only [hn, ↓reduceIte]
    iframe
  have hn : isNullB bs = false := by
    unfold isNullB; rw [hx]; simp only [Option.some.injEq, decide_eq_false_iff_not]; exact Hif
  wp_if_destruct
  · -- an array
    have hv0 : (JsonScan.scanL bs true).1 = 0 := scanF_done hval.1
    obtain ⟨hk0lt, es, hes, hesv⟩ := arr_split bs hv0 hx
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
    have hi1Z : sint.Z (W64 (leadSpace bs : Int) + W64 1) = leadSpace bs + 1 := by
      rw [← hiZ]; have := hdl; word
    have hi1N : sint.nat (W64 (leadSpace bs : Int) + W64 1) = leadSpace bs + 1 := by
      have h := hi1Z; simp only [sint.nat, sint.Z] at h ⊢; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hi1Z]; omega, by rw [hi1Z, hdl]; omega, Hwf.2⟩)]
    icases (ownSlice_split_all (W64 (leadSpace bs : Int) + W64 1) data dq bs
      ⟨by rw [hi1Z]; omega, by rw [hi1Z, hdl]; omega⟩).1 $$ Hs with ⟨Hpre, Hrest⟩
    wp_apply wp_skipSpace $$ Hrest as Hrest
    ihave Hs := (ownSlice_split_all (W64 (leadSpace bs : Int) + W64 1) data dq bs
      ⟨by rw [hi1Z]; omega, by rw [hi1Z, hdl]; omega⟩).2 $$ [Hpre Hrest]
    · iframe
    rw [hi1N]
    have hk0W : W64 (leadSpace bs : Int) + W64 1 +
        W64 (leadSpace (bs.drop (leadSpace bs + 1)) : Int) =
        W64 (skipFrom bs (leadSpace bs + 1) : Int) := by
      unfold skipFrom; push_cast; word
    rw [hk0W]
    have hk0Z : sint.Z (W64 (skipFrom bs (leadSpace bs + 1) : Int)) =
        skipFrom bs (leadSpace bs + 1) := by
      have := hdl; word
    try wp_auto
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Cap")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Cap (S := go.SliceType (go.PointerType T)) (E := go.PointerType T)
      _ q (DFrac.own 1) slice.nil rfl rfl sliceFlag_31 $$ [$Hq] as Hq
    try wp_auto
    simp only [hes, Option.getD_some]
    obtain ⟨y, hy⟩ : ∃ y, bs[skipFrom bs (leadSpace bs + 1)]? = some y :=
      ⟨_, List.getElem?_eq_getElem hk0lt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hk0Z]; omega, by rw [hk0Z, hdl]; omega⟩)]
    wp_apply wp_load_slice_index _ _ _ _ y (by rw [hk0Z]; omega) $$ [Hs] with Hs
    · iframe; ipureintro; rw [hk0Z]; simpa using hy
    try wp_auto
    wp_if_destruct
    · -- `[]`: a new empty slice
      have hes0 : es = [] := by
        unfold arrElems at hes
        rw [if_pos (show bs[leadSpace bs]? = some 91#8 from hx),
          if_pos (show bs[skipFrom bs (leadSpace bs + 1)]? = some 93#8 from hy)] at hes
        exact (Option.some.inj hes).symm
      subst hes0
      try wp_auto
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Type _ sliceFlag_ne sliceFlag_512
      try wp_auto
      wp_apply reflect.wp_MakeSlice (V := Loc) (S := go.SliceType (go.PointerType T))
        (E := go.PointerType T) (W64 0) (W64 0) (by decide) (by decide)
        as %p %sl ⟨Hp, Hsl, Hz, %Hc⟩
      try simp only [show sint.nat (W64 0) = 0 from rfl, List.replicate_zero]
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Set")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_Set_reflElem_slice _ (go.PointerType T) q p slice.nil sl hsv hid
        $$ [$Hq $Hp] as Hq
      try wp_auto
      ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hz
      iapply HΦ
      iframe Hs
      unfold sliceRet; rw [hes]
      iexists sl, []
      iframe Hq Hcap
      simp only [List.map_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
      isplitl [Hsl]
      · iexact Hsl
      isplitr
      · ipureintro; trivial
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    case _ =>
    -- the loop
    have hloop : arrLoop bs bs.length (skipFrom bs (leadSpace bs + 1)) = some es := by
      unfold arrElems at hes
      rw [if_pos (show bs[leadSpace bs]? = some 91#8 from hx),
        if_neg (show ¬ bs[skipFrom bs (leadSpace bs + 1)]? = some 93#8 by rw [hy]; simpa using Hif)]
        at hes
      exact hes
    ihave Hsl0 := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
    ihave Hz0 := ownSliceCapZero_empty (V := Loc) (GF := GF) slice.nil (DFrac.own 1) rfl (by decide)
    ihave HI : (∃ (k : Nat) (s : GoSlice) (rest dn : List (List w8)) (los : List (Loc × Bool))
        (f : Nat) (fe : GoInterface),
      "k" ∷ k_ptr ↦ W64 (k : Int) ∗ "capacity" ∷ capacity_ptr ↦ s.cap ∗
      "n" ∷ n_ptr ↦ W64 (los.length : Int) ∗ "first" ∷ first_ptr ↦ fe ∗ "Hq" ∷ q ↦ s ∗
      "Hsl" ∷ s ↦* (los.map Prod.fst ++ List.replicate (sint.nat s.cap - los.length) (null : Loc)) ∗
      "Hz" ∷ ownSliceCapZero Loc s (DFrac.own 1) ∗ "Hdec" ∷ elemDecs (V := V) J T rest Ψ ∗
      "Hret" ∷ ([∗list] e;lo ∈ dn;los, elemRet Ψ e lo) ∗
      "%Hp" ∷ ⌜arrLoop bs f k = some rest ∧ es = dn ++ rest ∧ s.len = s.cap ∧ k < bs.length ∧
        los.length ≤ k ∧ los.length ≤ sint.nat s.cap ∧ 0 ≤ sint.Z s.cap ∧
        (fe = interface.nil ↔ ∀ lo ∈ los, lo.2 = true)⌝ : IProp GF)
      $$ [k capacity n first Hq Hdec Hsl0 Hz0]
    · iexists skipFrom bs (leadSpace bs + 1), slice.nil, es, [], [], bs.length, interface.nil
      iframe
      rw [show List.map Prod.fst ([] : List (Loc × Bool)) ++ List.replicate
        (sint.nat (slice.nil : GoSlice).cap - ([] : List (Loc × Bool)).length) (null : Loc) = [] from rfl]
      isplitl []
      · iexact Hsl0
      isplitl []
      · iexact Hz0
      isplitl []
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨hloop, rfl, rfl, hk0lt, Nat.zero_le _, Nat.zero_le _, by decide, by simp⟩
    wp_for HI
    obtain ⟨hf, hesd, hsc, hkl, hlk, hlc, hc0, hfe⟩ := Hp
    obtain ⟨f', m, rfl, hscan, hstep⟩ := arrLoop_step hf
    obtain ⟨rest', rfl⟩ : ∃ rest', rest = (bs.drop k).take m :: rest' := by
      rcases hstep with ⟨_, h⟩ | ⟨_, r', _, h⟩ <;> exact ⟨_, h⟩
    have hm : m ≤ bs.length - k := by
      have := JsonScan.scanL_le (bs.drop k) true; rw [hscan] at this; simpa using this
    have hkZ : sint.Z (W64 (k : Int)) = k := by have := hdl; word
    have hkN : sint.nat (W64 (k : Int)) = k := by
      have h := hkZ; simp only [sint.nat, sint.Z] at h ⊢; omega
    unfold elemDecs
    icases BigSepL.bigSepL_cons.1 $$ Hdec with ⟨Hd1, Hdec⟩
    rw [if_pos (show 0 ≤ sint.Z (W64 (k : Int)) ∧
      sint.Z (W64 (k : Int)) ≤ sint.Z data.len ∧ sint.Z data.len ≤ sint.Z data.cap from
      ⟨by rw [hkZ]; omega, by rw [hkZ, hdl]; omega, Hwf.2⟩)]
    try wp_auto
    icases (ownSlice_split_all (W64 (k : Int)) data dq bs
      ⟨by rw [hkZ]; omega, by rw [hkZ, hdl]; omega⟩).1 $$ Hs with ⟨Hpre, Hrest⟩
    ihave Hscan := Hsc $$ %pm
    unfold models_lab.jsoncodec.scanOk
    icases Hscan with ⟨%HF, #Hscan⟩
    try wp_auto
    wp_apply Hscan $$ Hrest
    iintro Hrest
    ihave Hs := (ownSlice_split_all (W64 (k : Int)) data dq bs
      ⟨by rw [hkZ]; omega, by rw [hkZ, hdl]; omega⟩).2 $$ [Hpre Hrest]
    · iframe
    rw [hkN]
    simp only [JsonScan.scanF, hscan]
    try wp_auto
    -- WIP (json-slice, 2026-12-04): the rest of the loop body, planned in `notes/json-model.md`,
    -- "Status (js2)": the `n == capacity` join (`Grow`, `Cap`, `SetLen`), `Index(n)`,
    -- `unmarshalPtr_elem`, the `first` join, the `]`/`,` step and `SetLen(n)` after the loop.
    have hbl : bs.length < 2 ^ 63 := by have := hdl; word
    have hlZ : sint.Z (W64 (los.length : Int)) = los.length := by word
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ sv_ptr ↦ reflect.Value.mk (go.tok (go.SliceType (go.PointerType T)))
          (interface.mkOk (go.PointerType (go.SliceType (go.PointerType T))) #q)
          (W64 23 ||| W64 128 ||| W64 256) ∗
        ∃ s2 : GoSlice, capacity_ptr ↦ s2.cap ∗
        q ↦ s2 ∗ s2 ↦* (los.map Prod.fst ++ List.replicate (sint.nat s2.cap - los.length) (null : Loc)) ∗
        ownSliceCapZero Loc s2 (DFrac.own 1) ∗
        ⌜s2.len = s2.cap ∧ los.length < sint.nat s2.cap ∧ 0 ≤ sint.Z s2.cap⌝))) $$ [sv capacity Hq Hsl Hz]
    · wp_if_destruct
      · -- full: `Grow(1)`, `capacity = Cap()`, `SetLen(capacity)`
        have hcZ : sint.Z s.cap = los.length := by rw [← Hif, hlZ]
        have hcN : sint.nat s.cap = los.length := by
          have h := hcZ; simp only [sint.nat, sint.Z] at h ⊢; omega
        rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Grow")]
        wp_call
        try wp_auto
        ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hz
        wp_apply reflect.Value.wp_Grow (V := Loc) (S := go.SliceType (go.PointerType T))
          (E := go.PointerType T) _ q s _ (W64 1) rfl rfl rfl (by decide)
          (by rw [hsc, hcZ]; have : sint.Z (W64 1) = 1 := rfl; omega) $$ [$Hq $Hsl $Hcap]
          as %s' ⟨Hq, Hsl, Hz, %Hs'⟩
        try wp_auto
        rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Cap")]
        wp_call
        try wp_auto
        wp_apply reflect.Value.wp_Cap (S := go.SliceType (go.PointerType T)) (E := go.PointerType T)
          _ q (DFrac.own 1) s' rfl rfl sliceFlag_31 $$ [$Hq] as Hq
        try wp_auto
        ihave %Hwf' := ownSlice_wf _ _ _ $$ Hsl
        rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"SetLen")]
        wp_call
        try wp_auto
        wp_apply reflect.Value.wp_SetLen (V := Loc) (S := go.SliceType (go.PointerType T))
          (E := go.PointerType T) _ q s' s'.cap rfl rfl rfl (by omega) (Int.le_refl _) $$ [$Hq] as Hq
        try wp_auto
        icases ownSliceCapZeroFrom_extend s' s.cap (DFrac.own 1) _ $$ [$Hsl $Hz]
          with ⟨%ys, %Hys, Hsl, Hz⟩
        have ht := slice_prefix_len (V := Loc) s' s.cap
        have ht2 := slice_prefix_len (V := Loc) s' s'.cap
        icases ownSlice_extend_zero s'.cap _ (DFrac.own 1) _
          ⟨by rw [ht.1]; have := Hs'.2; have : sint.Z (W64 1) = 1 := rfl; rw [hsc] at *; omega,
            by rw [ht.2]; exact Int.le_refl _⟩ $$ [$Hsl $Hz] with ⟨Hsl, Hz⟩
        rw [slice_slice_zero s' s.cap (W64 0) s'.cap (by decide)]
        have hys0 : ys = [] := List.eq_nil_of_length_eq_zero (by
          rw [Hys, Hs'.1, hsc]; omega)
        subst hys0
        have hc1 : sint.Z s.cap + 1 ≤ sint.Z s'.cap := by
          have h := Hs'.2; have : sint.Z (W64 1) = 1 := rfl; rw [hsc] at h; omega
        have hL : (List.map Prod.fst los ++ List.replicate (sint.nat s.cap - los.length) (null : Loc) ++
            []) ++ List.replicate (sint.nat (s'.cap - (slice.slice s' Loc (W64 0) s.cap).len))
              (zero_val Loc) =
            List.map Prod.fst los ++ List.replicate (sint.nat s'.cap - los.length) (null : Loc) := by
          rw [ht.1, hcN, Nat.sub_self, List.replicate_zero, List.append_nil, List.append_nil]
          congr 2
          rw [← hcN]; simp only [sint.nat, sint.Z] at hcZ hc1 ⊢; word
        rw [hL]
        isplitr
        · ipureintro; rfl
        iframe sv
        iexists slice.slice s' Loc (W64 0) s'.cap
        rw [ht2.2]
        iframe capacity Hq Hz Hsl
        ipureintro
        refine ⟨ht2.1, ?_, by omega⟩
        rw [← hcN]; simp only [sint.nat, sint.Z] at hcZ hc1 ⊢; omega
      · try wp_auto
        iframe
        ipureintro
        refine ⟨hsc, ?_, hc0⟩
        rcases Nat.lt_or_eq_of_le hlc with h | h
        · exact h
        · exfalso; apply Hif
          have h1 : sint.Z s.cap = los.length := by
            have h0 := hc0; simp only [sint.nat, sint.Z] at h h0 ⊢; omega
          apply BitVec.eq_of_toInt_eq; rw [← sint.Z, ← sint.Z, hlZ, h1]
    iintro %v ⟨%hv, sv, %s2, capacity, Hq, Hsl, Hz, %Hs2⟩
    subst hv
    try wp_auto
    obtain ⟨hs2c, hls2, hs20⟩ := Hs2
    have hs2Z : sint.Z s2.len = sint.nat s2.cap := by
      rw [hs2c]; simp only [sint.nat, sint.Z] at hs20 ⊢; omega
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Index")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Index (V := Loc) (S := go.SliceType (go.PointerType T))
      (E := go.PointerType T) (uE := go.PointerType T) 22 _ q (DFrac.own 1) s2
      (W64 (los.length : Int)) (kindOf_pointer _) rfl rfl sliceFlag_31 sliceFlag_96
      (by rw [hlZ]; omega) (by rw [hlZ, hs2Z]; omega) $$ [$Hq] as Hq
    try wp_auto
    have hkm : k + m ≤ bs.length := by omega
    have hkmZ : sint.Z (W64 (k : Int) + W64 (m : Int)) = ((k + m : Nat) : Int) := by
      have := hbl; word
    have hkmN : sint.nat (W64 (k : Int) + W64 (m : Int)) = k + m := by
      have h := hkmZ; simp only [sint.nat, sint.Z] at h ⊢; omega
    rw [if_pos ⟨by rw [hkZ]; omega, by rw [hkZ, hkmZ]; omega,
      by have := Hwf.2; rw [hkmZ]; omega⟩]
    try wp_auto
    rw [hlZ]
    icases (ownSlice_slice (W64 (k : Int)) (W64 (k : Int) + W64 (m : Int)) data dq bs
      ⟨by rw [hkZ]; omega, by rw [hkZ, hkmZ]; omega, by rw [hkmZ, hdl]; omega⟩).1 $$ Hs
      with ⟨Hpre, Hel, Hpost⟩
    rw [hkN, hkmN, sub_elem]
    have hr : 0 < sint.nat s2.cap - los.length := by omega
    icases ownSlice_elem_acc (los.length : Int) (null : Loc) s2 (DFrac.own 1) _ (by omega)
      (by simpa using slots_get (null : Loc) los _ hr) $$ Hsl with ⟨Hslot, Hsl⟩
    have he : (bs.drop k).take m ∈ es := by rw [hesd]; simp
    have helen : ((bs.drop k).take m).length < 2 ^ 64 := by simp; omega
    ihave #Hok : elemOk J JsonScan.scanF T $$ []
    · unfold elemOk models_lab.jsoncodec.scanOk; simp only [JsonScan.scanF]; imodintro; isplitl []
      · iexact Hsc
      · iexact Hun
    wp_apply unmarshalPtr_elem wp_unmarshalPtr J (V := V) (T := T) _ _ _ dq _ Ψ
      ⟨22, by rw [show _root_.Perennial.underlying (go.PointerType T) = go.PointerType T from
        go.is_underlying]; exact kindOf_pointer _, rfl⟩ hid hT (hesv _ he) helen
      $$ [$Hok $Hslot $Hel $Hd1] as %err ⟨Hel, %p, %ok, Hslot, %Herr, Hr⟩
    ihave Hsl := Hsl $$ %p Hslot
    have hset := slots_set (null : Loc) los _ hr (p, ok)
    simp only at hset
    rw [show ((los.length : Int)).toNat = los.length by simp, hset]
    try wp_auto
    -- `if err != nil && first == nil { first = err }`
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ err_ptr ↦ err ∗ ∃ fe' : GoInterface,
        first_ptr ↦ fe' ∗ ⌜fe' = interface.nil ↔ fe = interface.nil ∧ err = interface.nil⌝)))
      $$ [err first]
    · cases err with
      | nil =>
        wp_auto
        iframe
        ipureintro; simp
      | ok i =>
        wp_auto
        cases fe with
        | nil =>
          wp_auto
          iframe
          ipureintro; simp
        | ok j =>
          wp_auto
          iframe
          ipureintro; simp
    iintro %v ⟨%hv, err, %fe', first, %Hfe'⟩
    subst hv
    try wp_auto
    -- `k = end + skipSpace(data[end:])`
    rw [if_pos ⟨by rw [hkmZ]; omega, by rw [hkmZ, hdl]; omega, Hwf.2⟩]
    wp_apply wp_skipSpace $$ Hpost as Hpost
    ihave Hs := (ownSlice_slice (W64 (k : Int)) (W64 (k : Int) + W64 (m : Int)) data dq bs
      ⟨by rw [hkZ]; omega, by rw [hkZ, hkmZ]; omega, by rw [hkmZ, hdl]; omega⟩).2 $$ [Hpre Hel Hpost]
    · rw [hkN, hkmN, sub_elem]; iframe
    have hk2W : W64 (k : Int) + W64 (m : Int) + W64 (leadSpace (bs.drop (k + m)) : Int) =
        W64 (skipFrom bs (k + m) : Int) := by
      unfold skipFrom; push_cast; word
    rw [hk2W]
    try wp_auto
    have hsk : k + m ≤ skipFrom bs (k + m) := by unfold skipFrom; omega
    have hfe2 : fe' = interface.nil ↔ ∀ lo ∈ los ++ [(p, ok)], lo.2 = true := by
      rw [Hfe', hfe, Herr]; simp [or_imp, forall_and]
    have hn1Z : sint.Z (W64 (los.length : Int) + W64 1) = ((los.length + 1 : Nat) : Int) := by
      have := hbl; word
    have hn1N : sint.nat (W64 (los.length : Int) + W64 1) = los.length + 1 := by
      have h := hn1Z; simp only [sint.nat, sint.Z] at h ⊢; omega
    ihave Hret := (BigSepL2.bigSepL2_snoc (x := List.take m (List.drop k bs)) (y := (p, ok))).2
      $$ [Hret Hr]
    · isplitl [Hret]
      · iexact Hret
      · iexact Hr
    rcases hstep with ⟨h93, hr⟩ | ⟨h44, r1, hr1, hr⟩
    · -- `]`: the last element
      have hk2 := (List.getElem?_eq_some_iff.1 h93).1
      have hk2Z : sint.Z (W64 (skipFrom bs (k + m) : Int)) = skipFrom bs (k + m) := by
        have := hbl; word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hk2Z]; omega, by rw [hk2Z, hdl]; omega⟩)]
      wp_apply wp_load_slice_index _ _ _ _ (93#8) (by rw [hk2Z]; omega) $$ [Hs] with Hs
      · iframe; ipureintro; rw [hk2Z]; simpa using h93
      try wp_auto
      wp_for_post
      have hr0 : rest' = [] := by injection hr
      subst hr0
      have hne : W64 (los.length : Int) + W64 1 ≠ W64 0 := by
        intro h; have h2 := hn1Z; rw [h] at h2; have : sint.Z (W64 0) = 0 := rfl; omega
      wp_if_destruct
      · exact absurd ‹_› hne
      rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"SetLen")]
      wp_call
      try wp_auto
      wp_apply reflect.Value.wp_SetLen (V := Loc) (S := go.SliceType (go.PointerType T))
        (E := go.PointerType T) _ q s2 (W64 (los.length : Int) + W64 1) rfl rfl rfl (by omega)
        (by rw [hn1Z]; simp only [sint.nat, sint.Z] at hls2 hs20 ⊢; omega) $$ [$Hq] as Hq
      try wp_auto
      icases (ownSlice_split_all (W64 (los.length : Int) + W64 1) s2 (DFrac.own 1) _
        ⟨by omega, by rw [hn1Z, hs2Z]; omega⟩).1 $$ Hsl with ⟨Hl, Hr2⟩
      ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hz
      ihave Hcap := ownSlice_slice_absorb_capacity s2 _ (W64 0) (W64 (los.length : Int) + W64 1)
        ⟨by decide, by rw [hn1Z]; have : sint.Z (W64 0) = 0 := rfl; omega, by rw [hn1Z, hs2Z]; omega⟩ $$ [$Hr2 $Hcap]
      rw [hn1N, List.take_left' (by simp)]
      iapply HΦ
      iframe Hs
      unfold sliceRet; rw [hes]
      iexists slice.slice s2 Loc (W64 0) (W64 (los.length : Int) + W64 1), los ++ [(p, ok)]
      rw [hesd]
      iframe
      ipureintro; exact hfe2
    · -- `,`: another element
      have hk2 := (List.getElem?_eq_some_iff.1 h44).1
      have hk2Z : sint.Z (W64 (skipFrom bs (k + m) : Int)) = skipFrom bs (k + m) := by
        have := hbl; word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hk2Z]; omega, by rw [hk2Z, hdl]; omega⟩)]
      wp_apply wp_load_slice_index _ _ _ _ (44#8) (by rw [hk2Z]; omega) $$ [Hs] with Hs
      · iframe; ipureintro; rw [hk2Z]; simpa using h44
      try wp_auto
      wp_for_post
      have hr' : rest' = r1 := by injection hr
      subst hr'
      obtain ⟨_, m2, _, _, hstep2⟩ := arrLoop_step hr1
      have hk3 : skipFrom bs (skipFrom bs (k + m) + 1 + m2) < bs.length := by
        rcases hstep2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (List.getElem?_eq_some_iff.1 h).1
      have hk3' : skipFrom bs (k + m) + 1 ≤ skipFrom bs (skipFrom bs (k + m) + 1 + m2) := by
        generalize skipFrom bs (k + m) + 1 = a at *; unfold skipFrom; omega
      have hkW : W64 (skipFrom bs (k + m) : Int) + W64 1 = W64 ((skipFrom bs (k + m) + 1 : Nat) : Int) := by
        push_cast; word
      have hnW : W64 (los.length : Int) + W64 1 = W64 ((los ++ [(p, ok)]).length : Int) := by
        simp only [List.length_append, List.length_singleton]; push_cast; word
      rw [hkW, hnW, show sint.nat s2.cap - los.length - 1 = sint.nat s2.cap - (los ++ [(p, ok)]).length by
        simp only [List.length_append, List.length_singleton]; omega]
      iframe
      iexists skipFrom bs (k + m) + 1, s2, rest', dn ++ [List.take m (List.drop k bs)], los ++ [(p, ok)], f', fe'
      iframe
      ipureintro
      refine ⟨hr1, by rw [hesd]; simp, hs2c, by omega, by simp; omega, by simp; omega, hs20, hfe2⟩
  case _ =>
    -- not an array: an `UnmarshalTypeError`
    have hna : arrElems bs = none := by
      unfold arrElems; rw [if_neg]; rw [hx]; simp only [Option.some.injEq]; exact Hif
    wp_apply wp_jsonKind x as %str -
    rw [MethodUnfold.method_unfold (t := go.PointerType reflect.Value.ty) (m := go!"Type")]
    wp_call
    try wp_auto
    wp_apply reflect.Value.wp_Type _ sliceFlag_ne sliceFlag_512
    try wp_auto
    wp_alloc e as He
    try wp_auto
    iapply HΦ
    iframe Hs
    unfold sliceRet; rw [hna]; simp only [hn, Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp

end proof

end encoding.json
end Perennial
