/-
Bounds for the first Decode of a probe response. Both readValue and
badStart can fetch more bytes. The backing array lives in the model's
address space, independently of what the peer sends or gzip expands.
-/
module

public import Spec.encoding.json.Codec.Decoder__fetch_reader
public import Spec.encoding.json.Codec.skipSpace
public import Proof.encoding.json.ValidLemmas
public import Perennial.Golang.Theory.SliceBounds

@[expose] public section
noncomputable section
namespace Perennial.encoding.json.Decoder
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

set_option linter.iris.style.nameCheck false
variable [GooseExts]

/-- No previous value has been decoded. The cursor in badStart is a
local variable, so it does not change the decoder's previous value. -/
def firstOffsets (d : Decoder) : Prop :=
  d.prevStart' = 0 ∧ d.prevEnd' = 0 ∧ d.baseOffset' = 0

theorem firstOffsets_new (rd : GoInterfaceOk) :
    firstOffsets (Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false) :=
  ⟨rfl, rfl, rfl⟩

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- Apply the byte-slice bound to the entire array, including spare space. -/
theorem liveCapacity (s : GoSlice) (bs : List w8) :
    (s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) : IProp GF) ⊢
      ⌜sint.Z s.cap < maxAddr⌝ := by
  iintro ⟨Hb, Hcap⟩
  ihave %Hwf := ownSliceCap_wf _ _ $$ Hcap
  icases ownSlice_slice_into_capacity (W64 0) s.cap s bs $$ [Hb Hcap] with
    ⟨%vc, -, Hfull, -⟩
  · iframe
    ipureintro
    have hz : sint.Z (W64 0) = 0 := rfl
    omega
  ihave %Hlen := ownSlice_len _ _ _ $$ Hfull
  ihave %Hbound := ownSlice_length_lt_maxAddr_of_cells
    (fun l (v : w8) => typedPointsto_split l v _) _ _ $$ Hfull
  ipureintro
  rw [show (slice.slice s w8 (W64 0) s.cap).len = s.cap by simp [slice.slice]] at Hlen
  rw [Hlen.1] at Hbound
  change ((sint.Z s.cap).toNat : Int) < maxAddr at Hbound
  omega

/-- The two arithmetic premises of fetch follow from the live buffer.
Neither the total stream length nor a Content-Length header is needed. -/
theorem firstFetchBounds (d : Decoder) (bs : List w8) (h : firstOffsets d) :
    (d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) : IProp GF) ⊢
      ⌜decBufOk d bs ∧ bs.length - sint.nat d.prevStart' < 2 ^ 60⌝ := by
  iintro ⟨Hb, Hcap⟩
  ihave %Hlen := ownSlice_length_lt_maxAddr_of_cells
    (fun l (v : w8) => typedPointsto_split l v _) _ _ $$ Hb
  icases liveCapacity d.buf' bs $$ [$Hb $Hcap] with %Hbound
  ipureintro
  unfold decBufOk
  rw [h.1, h.2.1, show sint.Z (0 : w64) = 0 from rfl]
  unfold maxAddr at Hlen Hbound
  omega

/-- The offset equations from fetch suffice even on a failed read.
In readValue the cursor is zero. In badStart it may point beyond the
delimiter and whitespace. Both expressions restoring the cursor are
unchanged, and the next fetch again has both bounds. -/
theorem firstFetchNext (d d' : Decoder) (bs ys : List w8) (p : w64)
    (h : firstOffsets d) (hs : d'.prevStart' = 0)
    (he : d'.prevEnd' = d.prevEnd' - d.prevStart')
    (ho : d'.baseOffset' = d.baseOffset' + d.prevStart') :
    (d'.buf' ↦* (bs.drop (sint.nat d.prevStart') ++ ys) ∗
      ownSliceCap w8 d'.buf' (DFrac.own 1) : IProp GF) ⊢
      ⌜firstOffsets d' ∧ d.baseOffset' + p - d'.baseOffset' = p ∧
        decBufOk d' (bs ++ ys) ∧ (bs ++ ys).length - sint.nat d'.prevStart' < 2 ^ 60⌝ := by
  have h' : firstOffsets d' := by
    refine ⟨hs, ?_, ?_⟩
    · rw [he, h.2.1, h.1]; simp
    · rw [ho, h.2.2, h.1]; simp
  rw [h.1, show sint.nat (0 : w64) = 0 from rfl, List.drop_zero]
  iintro Hb
  ihave %Hbounds := firstFetchBounds d' (bs ++ ys) h' $$ Hb
  ipureintro
  exact ⟨h', by rw [h.2.2, h'.2.2]; simp, Hbounds⟩

variable [encoding.json.Assumptions]

/-- The first call of readValue can enter badStart at offset zero.
A comma or colon followed by whitespace triggers more reads. Any read
error here terminates the search and Go still returns a SyntaxError.
The caller needs the decoder to set its sticky error and the allocated
error to invoke Error. It never asks for the stream again. -/
theorem firstBadStart (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF)
    (fetch : Decoder.fetch_reader.spec rd S E)
    (skip : skipSpace.spec (hG := hG))
    (dec : Loc) (d : Decoder) (bs : List w8) (dead : Bool) (xe : Loc) (ue : GoInterface)
    (hr : d.r' = .ok rd) (hne : ue ≠ .nil) (hoff : firstOffsets d) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       globalAddr io.ErrUnexpectedEOF ↦□ ue ∗
       globalAddr io.EOF ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe ∗
       dec ↦ d ∗ d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) ∗ S dead }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"badStart")) (Val #(W64 0)))
    {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x);
      ∃ (d' : Decoder) (e : encoding.json.SyntaxError), dec ↦ d' ∗ x ↦ e ∗
       ⌜d'.r' = d.r' ∧ d'.err' = d.err'⌝ }} := by
  wp_start as ⟨#Hue, #Heof, Hd, Hb, Hcap, Htok⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z d.buf'.len ∧
    sint.Z d.buf'.len ≤ sint.Z d.buf'.cap from ⟨by decide, Hlen.2, Hcw.2⟩)]
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).1 $$ Hb
  wp_apply skip _ (DFrac.own 1) bs $$ [Hb] with Hb
  · iexact Hb
  ihave Hb := (ownSlice_trivial_slice d.buf' _ _).2 $$ Hb
  -- Only a delimiter inside the buffer can enter the loop.
  generalize hkdef : W64 0 + W64 ↑(leadSpace bs) = k
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z d.buf'.len := by
    have h := leadSpace_le bs
    rw [← hkdef]
    simp only [sint.nat] at Hlen
    word
  wp_join (Q := fun v => iprop(∃ take : Bool, ⌜v = #take ∧
      (take = true → sint.Z k < sint.Z d.buf'.len)⌝ ∗ dec_ptr ↦ dec ∗
      dec ↦ d ∗ p_ptr ↦ k ∗ d.buf' ↦* bs))
    at (If (Val _) _ _) with [dec Hd p Hb]
  · wp_if_destruct
    · have hlt : sint.Z k < sint.Z d.buf'.len := by simpa using Hif
      have hi : (sint.Z k).toNat < bs.length := by
        rw [Hlen.1]; exact (Int.toNat_lt_toNat (Int.lt_of_le_of_lt hk.1 hlt)).2 hlt
      rw [ite_eq_left (And.intro hk.1 hlt)]
      wp_apply wp_load_slice_index _ _ _ _ bs[(sint.Z k).toNat] hk.1 $$ [Hb] with Hb
      · iframe; ipureintro; exact List.getElem?_eq_getElem hi
      wp_if_destruct
      · iexists true; iframe; ipureintro; exact ⟨rfl, fun _ => hlt⟩
      · rw [ite_eq_left (And.intro hk.1 hlt)]
        wp_apply wp_load_slice_index _ _ _ _ bs[(sint.Z k).toNat] hk.1 $$ [Hb] with Hb
        · iframe; ipureintro; exact List.getElem?_eq_getElem hi
        iexists _; iframe; ipureintro; exact ⟨rfl, fun _ => hlt⟩
    · iexists false; iframe; ipureintro; exact ⟨rfl, by simp⟩
  rename_i v
  iintro ⟨%take, ⟨%Hv, %Ht⟩, dec, Hd, p, Hb⟩
  subst Hv
  wp_auto
  wp_if_destruct
  · wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists d, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  have hlt := Ht (by simp)
  ihave HI : (∃ (j : w64) (q : Decoder) (xs : List w8) (t : Bool),
      dec_ptr ↦ dec ∗ p_ptr ↦ j ∗ dec ↦ q ∗ q.buf' ↦* xs ∗
      ownSliceCap w8 q.buf' (DFrac.own 1) ∗ S t ∗
      ⌜q.r' = d.r' ∧ q.err' = d.err' ∧ firstOffsets q ∧
        0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z q.buf'.len⌝ : IProp GF)
      $$ [dec p Hd Hb Hcap Htok]
  · iexists (k + W64 1), d, bs, dead
    iframe
    ipureintro
    exact ⟨rfl, rfl, hoff, by word⟩
  wp_for HI
  icases HI with ⟨dec, p, Hd, Hb, Hcap, Htok, %Hq⟩
  ihave %Hqc := ownSliceCap_wf _ _ $$ Hcap
  ihave %Hxl := ownSlice_len _ _ _ $$ Hb
  wp_auto
  -- Scan the unread suffix, then restore the full buffer before fetch.
  obtain ⟨hrq, heq, hoq, hj, hjl⟩ := Hq
  rw [ite_eq_left (And.intro hj (And.intro hjl Hqc.2))]
  have hb := And.intro hj (And.intro hjl (Int.le_refl (sint.Z q.buf'.len)))
  icases (ownSlice_slice j q.buf'.len q.buf' (DFrac.own 1) xs hb).1 $$ Hb with ⟨H0, H1, H2⟩
  wp_apply skip _ (DFrac.own 1) (subslice (sint.nat j) (sint.nat q.buf'.len) xs) $$ [H1] with H1
  · iexact H1
  ihave Hb := (ownSlice_slice j q.buf'.len q.buf' (DFrac.own 1) xs hb).2 $$ [H0 H1 H2]
  · iframe
  generalize hpdef : j + W64 ↑(leadSpace (subslice (sint.nat j) (sint.nat q.buf'.len) xs)) = pos
  have hp : 0 ≤ sint.Z pos ∧ sint.Z pos ≤ sint.Z q.buf'.len := by
    rw [← hpdef, ← Hxl.1]
    simp only [subslice, List.take_length]
    have h := leadSpace_le (xs.drop (sint.nat j))
    rw [List.length_drop, Hxl.1] at h
    word
  wp_if_destruct
  · wp_for_post
    wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists q, _
    iframe
    ipureintro; exact ⟨hrq, heq⟩
  -- The next buffer contains the current prefix, even after a resize.
  ihave %Hbnd := firstFetchBounds q xs hoq $$ [Hb Hcap]
  · iframe
  wp_apply fetch dec q xs t xe ue (hrq.trans hr) hne Hbnd.1 Hbnd.2
    $$ [Hd Hb Hcap Htok] as %err ⟨%q', %ys, %t', Hd, Hb, Hcap, Htok, %Hfl, Herr⟩
  · iframe; iframe Hue Heof
  obtain ⟨hr', he', hs', hend', ho', _⟩ := Hfl
  cases err with
  | ok i =>
    wp_auto
    wp_for_post
    wp_alloc x as Hx
    wp_auto
    iapply HΦ
    iexists q', _
    iframe
    ipureintro; exact ⟨hr'.trans hrq, he'.trans heq⟩
  | nil =>
    wp_auto
    ihave %Hnext := firstFetchNext q q' xs ys pos hoq hs' hend' ho' $$ [Hb Hcap]
    · iframe
    rw [Hnext.2.1, hoq.1, show sint.nat (0 : w64) = 0 from rfl, List.drop_zero]
    ihave %Hnew := ownSlice_len _ _ _ $$ Hb
    wp_for_post
    iframe
    iexists pos, q', (xs ++ ys), t'
    iframe
    ipureintro
    refine ⟨hr'.trans hrq, he'.trans heq, Hnext.1, hp.1, ?_⟩
    rw [List.length_append, Hxl.1] at Hnew
    simp only [sint.nat, sint.Z] at Hnew hp Hxl ⊢
    omega

end Perennial.encoding.json.Decoder
