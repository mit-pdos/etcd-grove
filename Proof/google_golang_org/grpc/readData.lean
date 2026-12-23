/-
The proof of `grpc.readData` (`Spec/google_golang_org/grpc/readData.lean`): `readFull` of the header
into the array `m.hdr`, its length by `binary.BigEndian.Uint32` of `m.hdr[1:]`; then `readFull` of the
payload into a fresh slice, or, over `max`, of pieces of at most 4096 bytes into the array `scratch`
(through the accessor shifted by what was read, `wireReadAcc_shift`).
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
  intro t cn s a la ra mx P F eof ueof ed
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
  rw [hn64]
  wp_if_destruct
  · -- over `max`: read and dropped
    ihave mhdr := grpcSlice0_array _ 5 got ⟨by decide, by decide⟩ $$ Hh
    ihave m := typedPointsto_combine _
      ({ hdr' := array.mk 5 got, data' := zero_val GoSlice, err' := GoInterface.nil } :
        google_golang_org.grpc.recvMsg) (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
    · simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave HS := grpcArray_slice0 scratch_ptr 4096 _ (by decide) $$ scratch
    ihave #Hacc0 := wireReadAcc_shift cn s P F got $$ Hacc
    ihave IH : iprop(∃ (lft : w64) (g sb : List w8),
        "left" ∷ left_ptr ↦ lft ∗
        "HS" ∷ slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0)
          (W64 4096 - W64 0) ↦* sb ∗
        "HP" ∷ P (got ++ g) ∗
        "%Hl" ∷ ⌜0 ≤ sint.Z lft ∧ sint.Z lft + g.length = be32v (got.drop 1)⌝) $$ [left HS HP]
    · iexists _, [], _
      simp only [named, List.append_nil]
      iframe
      ipureintro
      refine ⟨by rw [hn64]; omega, by rw [hn64]; simp⟩
    wp_for IH
    ihave %HSl := ownSlice_len _ _ _ $$ HS
    by_cases hpos : sint.Z (W64 0) < sint.Z lft
    · have h0 : (0 : Int) < sint.Z lft := by
        have : sint.Z (W64 0) = 0 := by decide
        omega
      rw [ite_eq_left (by simp [h0])]
      wp_auto
      wp_join iprop(∃ kk : w64, k_ptr ↦ kk ∗ left_ptr ↦ lft ∗
          ⌜0 < sint.Z kk ∧ sint.Z kk ≤ 4096 ∧ sint.Z kk ≤ sint.Z lft⌝)
        with [k left] as ⟨%kk, k, left, %Hkk⟩
      · have e4096 : sint.Z (W64 4096) = 4096 := by decide
        iexists _
        iframe
        ipureintro
        refine ⟨by omega, by omega, by omega⟩
      · have e4096 : sint.Z (W64 4096) = 4096 := by decide
        iexists _
        iframe
        ipureintro
        refine ⟨by omega, by omega, by omega⟩
      have e0 : sint.Z (W64 0) = 0 := by decide
      have hbk : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z kk ∧ sint.Z kk ≤ 4096 := by omega
      rw [ite_eq_left hbk]
      have hlen4096 : sint.Z (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0) (W64 4096 - W64 0)).len = 4096 := by
        show sint.Z (W64 4096 - W64 0) = 4096; decide
      have hbk' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z kk ∧
          sint.Z kk ≤ sint.Z (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0) (W64 4096 - W64 0)).len := by omega
      icases (ownSlice_slice (W64 0) kk (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0) (W64 4096 - W64 0))
        (DFrac.own 1) sb hbk').1 $$ HS with ⟨S0, Sk, Srest⟩
      have hslk : slice.slice (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0) (W64 4096 - W64 0)) w8 (W64 0) kk =
          slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (kk - W64 0) (W64 4096 - W64 0) := by
        simp only [slice.slice, sliceIndexRef]
        rw [← go.arrayIndexRef_add]
        rfl
      rw [hslk]
      ihave #Hacc1 := wireReadAcc_shift cn s (fun g' => P (got ++ g')) F g $$ Hacc0
      wp_apply wp_readFull t cn s a la ra _ _ _ F eof ueof ed $$ [$Hc $Sk $Hio $Heof $Hueof $Hed HP $Hacc1]
        as %err ⟨%g', %bs', HP, Sk, %Hbs3, Hres⟩
      · simp only [List.append_nil]; iexact HP
      have hkn : sint.nat kk ≤ sb.length := by rw [HSl.1]; word
      have hsk : (subslice (sint.nat (W64 0)) (sint.nat kk) sb).length = sint.nat kk := by
        simp only [subslice, List.length_take, List.length_drop]; word
      icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
      rotate_left
      · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
        cases err with
        | nil => exact absurd rfl Hnn
        | ok e =>
          wp_auto
          rw [forPostcondition_unseal]; unfold forPostconditionDef; iright; iright; iright; ileft
          iexists #()
          isplitr
          · ipureintro; rfl
          dsimp only
          wp_auto
          iapply HΦ
          iright
          iexists (got ++ (g ++ g'))
          iframe HP HE HF
          ipureintro; exact Hnn
      obtain ⟨rfl, rfl⟩ := Hok
      wp_auto
      ihave HS := (ownSlice_slice (W64 0) kk (slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) scratch_ptr) (W64 4096 - W64 0) (W64 4096 - W64 0))
        (DFrac.own 1) (g' ++ sb.drop (sint.nat kk)) hbk').2 $$ [S0 Sk Srest]
      · have h0' : sint.nat (W64 0) = 0 := by decide
        have ht : List.take (sint.nat (W64 0)) (g' ++ sb.drop (sint.nat kk)) =
            List.take (sint.nat (W64 0)) sb := by rw [h0']; simp
        have hm : subslice (sint.nat (W64 0)) (sint.nat kk) (g' ++ sb.drop (sint.nat kk)) = g' := by
          simp only [subslice, h0', List.drop_zero]
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hd : List.drop (sint.nat kk) (g' ++ sb.drop (sint.nat kk)) = List.drop (sint.nat kk) sb := by
          rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (l := g') (by omega)]
          simp
        rw [ht, hm, hd, hslk]
        iframe
      wp_for_post
      iframe
      iexists lft - kk, g ++ g', _
      simp only [named]
      iframe
      ipureintro
      have : (g'.length : Int) = sint.Z kk := by rw [Hbs3.1, hsk]; word
      constructor
      · word
      · rw [List.length_append]; word
    -- the payload dropped
    have e0 : sint.Z (W64 0) = 0 := by decide
    have hl0 : sint.Z lft = 0 := by omega
    simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    ileft
    iexists g
    iframe HP
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, hl, ?_⟩
      show be32v (got.drop 1) = g.length
      omega
    iright
    ipureintro
    exact ⟨by omega, rfl⟩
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
  ileft
  iframe Hdb
  ipureintro
  have : (bs.length : Int) = be32v (got.drop 1) := by
    rw [Hbs2.1]; simp only [List.length_replicate]; word
  omega

end proof

end EtcdGrove
end Perennial
