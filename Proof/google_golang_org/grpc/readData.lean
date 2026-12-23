/-
The proof of `grpc.readData` (`Spec/google_golang_org/grpc/readData.lean`): `readFull` of the header
into the array `m.hdr`, its length by `binary.BigEndian.Uint32` of `m.hdr[1:]`; then `readFull` of the
payload into a fresh slice (through the accessor shifted by what was read, `wireReadAcc_shift`).
-/
module

public import Spec.google_golang_org.grpc.readData
public import Spec.google_golang_org.grpc.readFull
public import Perennial.Proof.encoding.binary.Results

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions]

set_option maxHeartbeats 1000000 in
theorem grpc.readData.wp_proof (wp_readFull : grpc.readFull.spec (GF := GF) (hG := hG)) :
    grpc.readData.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra P F eof ueof ed
  wp_start as ⟨#Hc, #Hio, #Hbin, #Heof, #Hueof, #Hed, HP, #Hacc⟩
  ihave #Hbini := _root_.Perennial.encoding.binary.isInit_access $$ Hbin
  icases Hbini with ⟨#Hle, #Hbe, -⟩
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ m with ⟨m, %Hmnn⟩
  iStructNamedPrefix m "m"
  ihave Hh := grpcArray_slice0 _ 5 _ (by decide) $$ mhdr
  wp_apply wp_readFull t cn s a la ra _ _ P F eof ueof ed $$ [$Hc $Hh $Hio $Heof $Hueof $Hed $HP $Hacc]
    as %err ⟨%got, %bs', HP, Hh, %Hbs, Hres⟩
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  rotate_left
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    have hl' : bs'.length = 5 := by rw [Hbs.1]; rfl
    ihave mhdr := grpcSlice0_array _ 5 bs' ⟨by decide, by decide⟩ $$ Hh
    ihave m := typedPointsto_combine _
      ({ hdr' := array.mk 5 bs', data' := zero_val GoSlice, err' := GoInterface.nil } :
        google_golang_org.grpc.recvMsg) (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
    · simp only [TypedPointsto.typedPointstoDef]
      iframe
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright
      iexists got
      iframe HP HE HF
      ipureintro; exact Hnn
  obtain ⟨rfl, rfl⟩ := Hok
  have hl : got.length = 5 := by rw [Hbs.1]; rfl
  wp_auto
  -- `m.hdr[1:]`, a part of the slice `m.hdr[:]`
  have hb15 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 5) ∧
      sint.Z (W64 5) ≤ sint.Z (W64 5 - W64 0) := ⟨by decide, by decide, by decide⟩
  icases (ownSlice_slice (W64 1) (W64 5) (slice.mk (arrayIndexRef w8 (sint.Z (W64 0))
      (structFieldRef google_golang_org.grpc.recvMsg go!"hdr" m_ptr)) (W64 5 - W64 0) (W64 5 - W64 0))
    (DFrac.own 1) got hb15).1 $$ Hh with ⟨H0, H15, H5⟩
  have hsl : slice.slice (slice.mk (arrayIndexRef w8 (sint.Z (W64 0))
      (structFieldRef google_golang_org.grpc.recvMsg go!"hdr" m_ptr)) (W64 5 - W64 0) (W64 5 - W64 0))
      w8 (W64 1) (W64 5) = slice.mk (arrayIndexRef w8 (sint.Z (W64 1))
      (structFieldRef google_golang_org.grpc.recvMsg go!"hdr" m_ptr)) (W64 5 - W64 1) (W64 5 - W64 1) := by
    simp only [slice.slice, sliceIndexRef]
    rw [← go.arrayIndexRef_add]
    rfl
  have hsub : subslice (sint.nat (W64 1)) (sint.nat (W64 5)) got = got.drop 1 ++ [] := by
    rw [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 5) = 5 from rfl]
    simp only [subslice, List.append_nil]
    rw [List.take_of_length_le (by omega)]
  rw [hsl, hsub]
  wp_apply _root_.Perennial.encoding.binary.wp_bigEndian_Uint32 _ _ (got.drop 1) [] _ (by simp; omega)
    $$ [$H15] as H15
  ihave Hh := (ownSlice_slice (W64 1) (W64 5) (slice.mk (arrayIndexRef w8 (sint.Z (W64 0))
      (structFieldRef google_golang_org.grpc.recvMsg go!"hdr" m_ptr)) (W64 5 - W64 0) (W64 5 - W64 0))
    (DFrac.own 1) got hb15).2 $$ [H0 H15 H5]
  · rw [hsl, hsub]; iframe
  have hbe : (be32v (got.drop 1) : Int) = uint.Z (leToU32 (got.drop 1).reverse) := by
    unfold be32v
    rw [List.take_of_length_le (by simp; omega)]
  have hbl := be32v_lt (got.drop 1)
  generalize leToU32 (got.drop 1).reverse = n at *
  have hn64 : sint.Z (W64 (uint.Z n)) = (be32v (got.drop 1) : Int) := by word
  -- the payload
  have hn0 : 0 ≤ sint.Z (W64 (uint.Z n)) := by omega
  wp_apply (wp_slice_make2 (V := w8) (W64 (uint.Z n))) as %db ⟨Hdb, -⟩
  · ipureintro; exact hn0
  ihave #Hacc' := wireReadAcc_shift cn s P F got $$ Hacc
  wp_apply wp_readFull t cn s a la ra db _ (fun g => P (got ++ g)) F eof ueof ed
    $$ [$Hc $Hdb $Hio $Heof $Hueof $Hed HP $Hacc'] as %err ⟨%bs, %bs', HP, Hdb, %Hbs2, Hres⟩
  · simp only [List.append_nil]; iexact HP
  have hl' : got.length = 5 := hl
  ihave mhdr := grpcSlice0_array _ 5 got ⟨by decide, by decide⟩ $$ Hh
  ihave m := typedPointsto_combine _
    ({ hdr' := array.mk 5 got, data' := db, err' := GoInterface.nil } :
      google_golang_org.grpc.recvMsg) (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
  · simp only [TypedPointsto.typedPointstoDef]
    iframe
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  rotate_left
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright
      iexists (got ++ bs)
      iframe HP HE HF
      ipureintro; exact Hnn
  obtain ⟨rfl, rfl⟩ := Hok
  wp_auto
  iapply HΦ
  ileft
  iexists bs
  iframe HP
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, hl, ?_⟩
    rw [Hbs2.1]; simp only [List.length_replicate]; word
  iexact Hdb

end proof

end EtcdGrove
end Perennial
