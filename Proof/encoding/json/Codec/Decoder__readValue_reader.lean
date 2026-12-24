module

public import Spec.encoding.json.Codec.Decoder__readValue_reader
public import Spec.encoding.json.Codec.Decoder__badStart_reader
public import Spec.encoding.json.Codec.skipSpace
public import Spec.encoding.json.Codec.endsInNumber

@[expose] public section
noncomputable section
namespace Perennial.encoding.json.Decoder
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [encoding.json.Assumptions]

omit [encoding.json.Assumptions] in
theorem ownFirstSlice (s : GoSlice) (bs : List w8) (i j : w64)
    (hb : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len) :
    (s ↦* bs : IProp GF) ⊢ slice.fullSlice s w8 i j j ↦* subslice (sint.nat i) (sint.nat j) bs := by
  iintro Hs
  icases (ownSlice_slice i j s (DFrac.own 1) bs hb).1 $$ Hs with ⟨-, Hm, -⟩
  rw [ownSlice_unseal]
  unfold ownSliceDef
  icases Hm with (%H | ⟨H, -⟩)
  · ileft
    ipureintro
    refine ⟨?_, H.2⟩
    have h := H.1
    simp only [slice.slice, slice.fullSlice, slice.nil, GoSlice.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.1⟩
  · iright
    rw [show (slice.fullSlice s w8 i j j).ptr = (slice.slice s w8 i j).ptr from rfl,
        show (slice.fullSlice s w8 i j j).len = (slice.slice s w8 i j).len from rfl]
    isplitl [H]
    · iexact H
    ipureintro
    exact Int.le_refl _

-- Both fetch sites compare a non-nil reader error against
-- io.ErrUnexpectedEOF. Only the matching dynamic type needs a pointer
-- comparison. Any other error is returned with its original evidence.
set_option hygiene false in
local macro "wp_other_read_error" : tactic => `(tactic| (
  icases HE with (%Heq | ⟨%Hty, HE⟩)
  · exact absurd Heq hu
  cases err with
  | nil => exact absurd rfl Herr.2.1
  | ok ei =>
    try wp_auto
    simp only [ioErr, interface.mkOk]
    by_cases hh : ei.ty = go.GoType.PointerType errors.errorString.ty
    case' pos =>
      obtain ⟨l, hl⟩ := Hty ei _ rfl hh
      obtain ⟨ty, v⟩ := ei
      simp only at hh hl
      subst hh hl
      have hne : l ≠ xu := by intro h; subst l; exact hu rfl
      simp only [↓reduceIte]
      wp_auto
      simp only [hne, decide_false]
    case' neg => simp only [hh, ↓reduceIte]
    all_goals
      wp_auto
      wp_for_post
      iapply HΦ
      iexists q
      iframe Hd
      isplitr
      · ipureintro; exact ⟨hr'.trans hr, he'.trans he⟩
      iright
      isplitr
      · ipureintro; intro h; cases h
      iright; ileft; iexact HE
))

theorem firstReadValue (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF)
    (fetch : Decoder.fetch_reader.spec rd S E)
    (skip : skipSpace.spec (hG := hG)) (ends : endsInNumber.spec (hG := hG))
    (bad : firstBadStart.spec rd S E) :
    firstReadValue.spec rd S E := by
  intro dec c fs xe xu
  wp_start as ⟨#Hue, #Heof, #Hfs, #Hscan, Hd, Htok⟩
  wp_auto
  iunfold models_lab.jsoncodec.scanOk at Hscan
  icases Hscan with ⟨-, #Hscan⟩
  -- The first value starts at zero. The Go EOF flag tracks the reader
  -- state, so a fetch after a number at EOF cannot return new bytes.
  ihave HI : (∃ (d : Decoder) (bs : List w8) (eof : Bool),
      dec_ptr ↦ dec ∗ c_ptr ↦ c ∗ pos_ptr ↦ (W64 0) ∗ eof_ptr ↦ eof ∗
      «$res0_ptr» ↦ (Perennial.zero_val GoSlice) ∗ «$res1_ptr» ↦ GoInterface.nil ∗
      dec ↦ d ∗ d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) ∗ S eof ∗
      ⌜d.r' = .ok rd ∧ d.err' = .nil ∧ firstOffsets d⌝ : IProp GF)
      $$ [dec c pos eof «$res0» «$res1» Hd Htok]
  · iexists (Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false), [], false
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    ipureintro; exact ⟨rfl, rfl, firstOffsets_new rd⟩
  wp_for HI
  icases HI with ⟨dec, c, pos, eof, H0, H1, Hd, Hb, Hcap, Htok, %Hd0⟩
  obtain ⟨hr, he, ho⟩ := Hd0
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
  have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z d.buf'.len ∧
      sint.Z d.buf'.len ≤ sint.Z d.buf'.cap := ⟨by decide, Hlen.2, Hcw.2⟩
  wp_auto
  rw [ite_eq_left hsl]
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).1 $$ Hb
  wp_auto
  wp_apply Hscan $$ Hb
  iintro Hb
  wp_auto
  wp_if_destruct
  · -- Done. Return the exact three-index slice, trimming whitespace.
    have hdone : JsonScan.scanF bs eof = (W64 0, W64 ↑(JsonScan.scanL bs eof).2) :=
      Prod.ext Hif rfl
    obtain ⟨hs, hlt, hn, hv⟩ := firstValue_slice bs eof _ _ Hlen hdone
    rw [ite_eq_left hsl]
    wp_apply skip _ (DFrac.own 1) bs $$ [Hb] with Hb
    · iexact Hb
    ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
    simp only [show ∀ a : w64, W64 0 + a = a from fun a => by word]
    rw [ite_eq_left (And.intro hs (And.intro (Int.le_of_lt hlt)
        (And.intro (Int.le_refl _) (Int.le_trans hn Hcw.2))))]
    wp_auto
    wp_for_post
    iapply HΦ
    iexists _
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hr, he⟩
    ileft
    isplitr
    · ipureintro; rfl
    iexists _
    isplitl [Hb]
    · iapply ownFirstSlice _ bs _ _ ⟨hs, Int.le_of_lt hlt, hn⟩ $$ Hb
    ipureintro; exact hv
  wp_if_destruct
  -- Invalid input can still require delimiter lookahead.
  rotate_left
  · ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
    wp_apply bad dec d bs eof xe (ioErr xu) hr
      (by intro h; cases h) ho $$ [Hd Hb Hcap Htok] as %x ⟨%d', %e, Hd, Hx, %He⟩
    · iframe; iframe Hue Heof
    wp_for_post
    iapply HΦ
    iexists d'
    iframe Hd
    isplitr
    · ipureintro; exact ⟨He.1.trans hr, He.2.trans he⟩
    iright
    isplitr
    · ipureintro; intro h; cases h
    iright; iright
    iexists x, e
    iframe
    ipureintro; rfl
  wp_if_destruct
  · -- More input needed. Keep the decoder and the reader state together.
    ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
    ihave %Hbnd := firstFetchBounds d bs ho $$ [Hb Hcap]
    · iframe
    wp_apply fetch dec d bs false xe (ioErr xu) hr (by intro h; cases h) Hbnd.1 Hbnd.2
      $$ [Hd Hb Hcap Htok] as %err ⟨%q, %ys, %t, Hd, Hb, Hcap, Htok, %Hfl, Herr⟩
    · iframe; iframe Hue Heof
    obtain ⟨hr', he', hs', hend', ho', _⟩ := Hfl
    ihave %Hnext := firstFetchNext d q bs ys (W64 0) ho hs' hend' ho' $$ [Hb Hcap]
    · iframe
    rw [Hnext.2.1, ho.1, show sint.nat (0 : w64) = 0 from rfl, List.drop_zero]
    icases Herr with (%Hok | ⟨%Herr, HE⟩)
    · obtain ⟨rfl, _, _, rfl⟩ := Hok
      wp_auto
      wp_for_post
      iframe
      iexists q, (bs ++ ys), false
      iframe
      ipureintro; exact ⟨hr'.trans hr, he'.trans he, Hnext.1⟩
    by_cases hu : err = ioErr xu
    · have ht := Herr.2.2 hu
      subst err t
      simp only [ioErr, interface.mkOk]
      wp_auto
      wp_for_post
      iframe
      iexists q, (bs ++ ys), true
      iframe
      ipureintro; exact ⟨hr'.trans hr, he'.trans he, Hnext.1⟩
    wp_other_read_error
  -- EOF with an incomplete value. Distinguish whitespace from truncation.
  rw [ite_eq_left hsl]
  wp_apply skip _ (DFrac.own 1) bs $$ [Hb] with Hb
  · iexact Hb
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hr, he⟩
    iright
    isplitr
    · ipureintro; intro h; cases h
    ileft; ipureintro; exact Or.inl rfl
  rw [ite_eq_left hsl]
  ihave %Hbound := ownSlice_length_lt_maxAddr_of_cells
    (fun l (v : w8) => typedPointsto_split l v _) _ _ $$ Hb
  have h62 : sint.Z (slice.slice d.buf' w8 (W64 0) d.buf'.len).len < 2 ^ 62 := by
    simp [slice.slice]
    unfold maxAddr at Hbound
    word
  wp_apply ends _ (DFrac.own 1) bs h62 $$ [Hb] as %num Hb
  · iexact Hb
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hr, he⟩
    iright
    isplitr
    · ipureintro; intro h; cases h
    ileft; ipureintro; exact Or.inr rfl
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
  ihave %Hbnd := firstFetchBounds d bs ho $$ [Hb Hcap]
  · iframe
  -- The second fetch runs in the terminal state. Its success case is
  -- impossible, which rules out the explicit stuck call in the model.
  wp_apply fetch dec d bs true xe (ioErr xu) hr (by intro h; cases h) Hbnd.1 Hbnd.2
    $$ [Hd Hb Hcap Htok] as %err ⟨%q, %ys, %t, Hd, Hb, Hcap, Htok, %Hfl, Herr⟩
  · iframe; iframe Hue Heof
  obtain ⟨hr', he', _⟩ := Hfl
  icases Herr with (%Hok | ⟨%Herr, HE⟩)
  · exact False.elim Hok
  by_cases hu : err = ioErr xu
  · subst err
    simp only [ioErr, interface.mkOk]
    wp_auto
    wp_for_post
    iapply HΦ
    iexists q
    iframe Hd
    isplitr
    · ipureintro; exact ⟨hr'.trans hr, he'.trans he⟩
    iright
    isplitr
    · ipureintro; intro h; cases h
    ileft; ipureintro; exact Or.inr rfl
  wp_other_read_error

end Perennial.encoding.json.Decoder
