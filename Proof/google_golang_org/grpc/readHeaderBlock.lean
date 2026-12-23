/-
The proof of `grpc.readHeaderBlock` (`Spec/google_golang_org/grpc/readHeaderBlock.lean`): `readFull`
of the length into the array `lb`, the bounds checks, `readFull` of the block into a fresh slice
(through the accessor shifted by the length's bytes, `wireReadAcc_shift`), made read-only; then the
fields' loop over `cutString`, whose invariant relates what is left to parse to the block's parse
(`parseFields`).
-/
module

public import Spec.google_golang_org.grpc.readHeaderBlock
public import Spec.google_golang_org.grpc.readFull
public import Spec.google_golang_org.grpc.cutString
public import Perennial.Proof.encoding.binary.Results

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

private theorem rhb_cutStr_len {p : List w8} {s : GoString} {R : List w8}
    (h : cutStr p = some (s, R)) : R.length ≤ p.length := by
  unfold cutStr at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions]

set_option maxHeartbeats 1000000 in
theorem grpc.readHeaderBlock.wp_proof (wp_readFull : grpc.readFull.spec (GF := GF) (hG := hG))
    (wp_cutString : grpc.cutString.spec (GF := GF) (hG := hG)) :
    grpc.readHeaderBlock.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra P F eof ueof ed em el
  wp_start as ⟨#Hc, #Hio, #Hbin, #Heof, #Hueof, #Hed, #Hem, #Hel, HP, #Hacc⟩
  ihave #Hbini := _root_.Perennial.encoding.binary.isInit_access $$ Hbin
  icases Hbini with ⟨#Hle, #Hbe, -⟩
  wp_auto
  ihave Hlb := grpcArray_slice0 lb_ptr 4 _ (by decide) $$ lb
  wp_apply wp_readFull t cn s a la ra _ _ P F eof ueof ed $$ [$Hc $Hlb $Hio $Heof $Hueof $Hed $HP $Hacc]
    as %err ⟨%got, %bs', HP, Hlb, %Hbs, Hres⟩
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  rotate_left
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright; iright; iright
      iexists got
      iframe HP HE HF
      ipureintro; exact Hnn
  obtain ⟨rfl, rfl⟩ := Hok
  have hl : got.length = 4 := by rw [Hbs.1]; rfl
  wp_auto
  wp_apply _root_.Perennial.encoding.binary.wp_bigEndian_Uint32 _ _ got [] _ hl $$ [Hlb] as Hlb
  · simp only [List.append_nil]; iexact Hlb
  have hbe : (be32v got : Int) = uint.Z (leToU32 (List.take 4 got).reverse) := by
    unfold be32v; simp [uint.nat]
  rw [show List.take 4 got = got from List.take_of_length_le (by omega)] at hbe
  have hbl := be32v_lt got
  generalize leToU32 got.reverse = n at *
  wp_if_destruct
  · -- over the limit
    iapply HΦ
    iright; ileft
    iexists got
    iframe HP
    ipureintro
    refine ⟨rfl, hl, ?_⟩
    have e : uint.Z (W32 16777216) = 16777216 := by decide
    unfold maxHeaderBlock
    omega
  wp_if_destruct
  · -- under 4
    iapply HΦ
    iright; iright; ileft
    iexists got
    iframe HP
    ipureintro
    have e : uint.Z (W32 4) = 4 := by decide
    exact ⟨rfl, Or.inl ⟨hl, by omega⟩⟩
  have hn4 : 4 ≤ be32v got := by
    have e : uint.Z (W32 4) = 4 := by decide
    omega
  have hnmax : be32v got ≤ maxHeaderBlock := by
    have e : uint.Z (W32 16777216) = 16777216 := by decide
    unfold maxHeaderBlock; omega
  wp_apply (wp_slice_make2 (V := w8) (W64 (uint.Z n))) as %pb ⟨Hpb, -⟩
  · ipureintro; word
  ihave #Hacc' := wireReadAcc_shift cn s P F got $$ Hacc
  wp_apply wp_readFull t cn s a la ra pb _ (fun g => P (got ++ g)) F eof ueof ed
    $$ [$Hc $Hpb $Hio $Heof $Hueof $Hed HP $Hacc'] as %err ⟨%q, %bs', HP, Hpb, %Hbs2, Hres⟩
  · simp only [List.append_nil]; iexact HP
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  rotate_left
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright; iright; iright
      iexists (got ++ q)
      iframe HP HE HF
      ipureintro; exact Hnn
  obtain ⟨rfl, rfl⟩ := Hok
  have hql : q.length = be32v got := by
    rw [Hbs2.1]; simp only [List.length_replicate]; word
  have hgot : got = be32 q.length := by rw [hql, be32_be32v got hl]
  imod ownSlice_persist _ _ _ $$ Hpb with #Hq
  ihave %Hlen := ownSlice_len _ _ _ $$ Hq
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hq
  have hqlen : (q.length : Int) = sint.Z pb.len := by word
  wp_auto
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ sint.Z pb.len :=
    ⟨by decide, by decide, by have e : sint.Z (W64 4) = 4 := (by decide); omega⟩
  have hcap4 : sint.Z (W64 4) ≤ sint.Z pb.cap := by omega
  rw [ite_eq_left ⟨hb.1, hb.2.1, hcap4⟩]
  icases (ownSlice_slice (W64 0) (W64 4) pb _ q hb).1 $$ Hq with ⟨-, #Hs, -⟩
  have e0 : sint.nat (W64 0) = 0 := by word
  have e4 : sint.nat (W64 4) = 4 := by word
  have e04 : subslice (sint.nat (W64 0)) (sint.nat (W64 4)) q = q.take 4 ++ [] := by
    simp only [subslice]; rw [e0, e4]; simp
  rw [e04]
  wp_auto
  wp_apply _root_.Perennial.encoding.binary.wp_bigEndian_Uint32 _ _ (q.take 4) [] _ (by simp; omega)
    $$ [$Hs] as -
  have hcnt : (be32v q : Int) = uint.Z (leToU32 (List.take 4 q).reverse) := by
    unfold be32v; simp [uint.nat]
  have hcl := be32v_lt q
  generalize leToU32 (List.take 4 q).reverse = cnt at *
  have hb4 : 0 ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ sint.Z pb.len ∧ sint.Z pb.len ≤ sint.Z pb.len :=
    ⟨by decide, hb.2.2, Int.le_refl _⟩
  have hcapl : sint.Z pb.len ≤ sint.Z pb.cap := Hwf.2
  rw [ite_eq_left ⟨hb4.1, hb4.2.1, hcapl⟩]
  icases (ownSlice_slice (W64 4) pb.len pb _ q hb4).1 $$ Hq with ⟨-, #Hq4, -⟩
  have el : sint.nat pb.len = q.length := by word
  have hq4 : subslice (sint.nat (W64 4)) (sint.nat pb.len) q = q.drop 4 := by
    simp only [subslice]
    rw [e4, el]
    simp
  rw [hq4]
  wp_auto
  -- the fields
  ihave IH : iprop(∃ (i : w32) (pc : GoSlice) (r : List w8) (fl : GoSlice)
      (hs : List google_golang_org.grpc.headerField),
      "i" ∷ i_ptr ↦ i ∗ "p" ∷ p_ptr ↦ pc ∗ "#Hr" ∷ pc ↦*□ r ∗ "fields" ∷ fields_ptr ↦ fl ∗
      "Hfl" ∷ fl ↦* hs ∗ "Hcap" ∷ ownSliceCap google_golang_org.grpc.headerField fl (DFrac.own 1) ∗
      "%Hinv" ∷ ⌜uint.nat i ≤ be32v q ∧ r.length ≤ q.length ∧
        parseFields (be32v q) (q.drop 4) =
          (parseFields (be32v q - uint.nat i) r).map (hfPairs hs ++ ·)⌝) $$ [i p fields]
  · iexists W32 0, (slice.slice pb w8 (W64 4) pb.len), q.drop 4, slice.nil, []
    simp only [named]
    iframe
    iframe Hq4
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    refine ⟨by simp, by simp, ?_⟩
    simp [hfPairs]
  wp_for IH
  by_cases hlt : uint.Z i < uint.Z cnt
  · rw [ite_eq_left (by simp [hlt])]
    have hrl : r.length < 2 ^ 32 := by unfold maxHeaderBlock at hnmax; omega
    have hCi : be32v q - uint.nat i = (be32v q - uint.nat i - 1) + 1 := by word
    wp_auto
    wp_apply wp_cutString pc r $$ [$Hbin $Hr] as %nm %r1sl %ok1 Hc1
    · ipureintro; exact hrl
    icases Hc1 with (⟨%hok, %hnone⟩ | ⟨%R1, ⟨%hok, %hsome⟩, #Hr1⟩)
    · subst hok
      wp_auto
      rw [forPostcondition_unseal]; unfold forPostconditionDef; iright; iright; iright; ileft
      iexists #()
      isplitr
      · ipureintro; rfl
      dsimp only
      wp_auto
      iapply HΦ
      iright; iright; ileft
      iexists (got ++ q)
      iframe HP
      ipureintro
      refine ⟨rfl, Or.inr ⟨q, by rw [hgot], by omega, by omega, ?_⟩⟩
      unfold parseBlock
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hinv.2.2, hCi]
      simp [parseFields, hnone]
    subst hok
    have hR1 := rhb_cutStr_len hsome
    wp_auto
    wp_apply wp_cutString r1sl R1 $$ [$Hbin $Hr1] as %vl %r2sl %ok2 Hc2
    · ipureintro; omega
    icases Hc2 with (⟨%hok, %hnone⟩ | ⟨%R2, ⟨%hok, %hsome2⟩, #Hr2⟩)
    · subst hok
      wp_auto
      rw [forPostcondition_unseal]; unfold forPostconditionDef; iright; iright; iright; ileft
      iexists #()
      isplitr
      · ipureintro; rfl
      dsimp only
      wp_auto
      iapply HΦ
      iright; iright; ileft
      iexists (got ++ q)
      iframe HP
      ipureintro
      refine ⟨rfl, Or.inr ⟨q, by rw [hgot], by omega, by omega, ?_⟩⟩
      unfold parseBlock
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hinv.2.2, hCi]
      simp [parseFields, hsome, hnone]
    subst hok
    have hR2 := rhb_cutStr_len hsome2
    wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral
      (go.GoType.SliceType google_golang_org.grpc.headerField.ty)))) (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := google_golang_org.grpc.headerField)
      (t := google_golang_org.grpc.headerField.ty) [{ Name' := nm, Value' := vl }]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_apply (wp_slice_append (V := google_golang_org.grpc.headerField)
      (t := google_golang_org.grpc.headerField.ty)) $$ [Hfl Hcap Hlsl] as %fl' ⟨Hfl, Hcap, -⟩
    · iframe
    wp_auto
    wp_for_post
    iframe
    iexists i + W32 1, r2sl, R2, fl', hs ++ [{ Name' := nm, Value' := vl }]
    simp only [named]
    iframe
    iframe Hr2
    ipureintro
    have hi1 : uint.nat (i + W32 1) = uint.nat i + 1 := by word
    refine ⟨by rw [hi1]; word, by omega, ?_⟩
    rw [Hinv.2.2, hi1, hCi, show be32v q - (uint.nat i + 1) = be32v q - uint.nat i - 1 by omega]
    simp only [parseFields, hsome, hsome2, Option.map_map]
    congr 1
    funext x
    simp [hfPairs]
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hiC : be32v q - uint.nat i = 0 := by word
  rw [hiC] at Hinv
  ihave %Hrlen := ownSlice_len _ _ _ $$ Hr
  wp_auto
  wp_if_destruct
  · -- nothing after the fields
    have hr : r = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hrlen.1, Hif]; rfl
    iapply HΦ
    ileft
    iexists q, hs
    rw [← hgot]
    iframe
    ipureintro
    refine ⟨rfl, by omega, by omega, ?_⟩
    unfold parseBlock
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hinv.2.2, hr]
    simp [parseFields]
  have hr : r ≠ [] := by
    intro h; subst h; apply Hif
    have : sint.nat pc.len = 0 := by simpa using Hrlen.1.symm
    word
  iapply HΦ
  iright; iright; ileft
  iexists (got ++ q)
  iframe HP
  ipureintro
  refine ⟨rfl, Or.inr ⟨q, by rw [hgot], by omega, by omega, ?_⟩⟩
  unfold parseBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hinv.2.2]
  simp [parseFields, hr]

end proof

end EtcdGrove
end Perennial
