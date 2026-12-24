/-
Bounds for the first Decode of a probe response. Both readValue and
badStart can fetch more bytes. The backing array lives in the model's
address space, independently of what the peer sends or gzip expands.
-/
module

public import Spec.encoding.json.Codec.Decoder__fetch_reader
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

/-- The first call of readValue can enter badStart at offset zero.
A comma or colon followed by whitespace triggers more reads. Any read
error here terminates the search and Go still returns a SyntaxError.
The caller needs the decoder to set its sticky error and the allocated
error to invoke Error. It never asks for the stream again. -/
abbrev firstBadStart.spec (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF) : Prop :=
    ∀ (dec : Loc) (d : Decoder) (bs : List w8) (dead : Bool) (xe : Loc) (ue : GoInterface),
    d.r' = .ok rd → ue ≠ .nil → firstOffsets d →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       globalAddr io.ErrUnexpectedEOF ↦□ ue ∗
       globalAddr io.EOF ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe ∗
       dec ↦ d ∗ d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) ∗ S dead }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"badStart")) (Val #(W64 0)))
    {{ (x : Loc), RET #(interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x);
      ∃ (d' : Decoder) (e : encoding.json.SyntaxError), dec ↦ d' ∗ x ↦ e ∗
       ⌜d'.r' = d.r' ∧ d'.err' = d.err'⌝ }}

end Perennial.encoding.json.Decoder
