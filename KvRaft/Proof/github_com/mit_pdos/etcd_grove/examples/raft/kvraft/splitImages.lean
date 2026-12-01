/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/splitImages.lean`. Lean-first (no Rocq
counterpart): `base` a copy of `before` (`ownImage_to_pt`, `ownImage_of_pt`), the snapshot installed in it
and encoded with `before`'s hard state; the loop over the entries copies `base` into `m`, appends the
entries up to the current one, encodes it, and appends the encoding to the result (each byte slice
owned).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitImages
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__applySnapshot
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.image__append
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasEnts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- The first `c` entries of a read-only entry slice, as `ents[:c]` slices it. -/
theorem entsRO_take (sl : GoSlice) (es : List EntryM) (c : w64) (hc : sint.Z c ≤ sint.Z sl.len)
    (hc0 : 0 ≤ sint.Z c) :
    entsRO (GF := GF) sl es ⊢ entsRO (slice.slice sl Loc (W64 0) c) (es.take (sint.nat c)) := by
  iintro #H
  iunfold entsRO at H
  iunfold entsPts at H
  icases H with ⟨%ls, #Hls, #Hbig⟩
  icases (ownSlice_slice (W64 0) c sl DFrac.discard ls ⟨by decide, by word, hc⟩).1 $$ Hls
    with ⟨-, #Hs, -⟩
  ihave #Hb2 := entsBig_subslice 0 (sint.nat c) ls es $$ Hbig
  iunfold entsRO; iunfold entsPts
  iexists subslice (sint.nat (W64 0)) (sint.nat c) ls
  iframe Hs
  have h0 : sint.nat (W64 0) = 0 := rfl
  have hs : subslice 0 (sint.nat c) es = es.take (sint.nat c) := by simp [subslice]
  rw [h0, ← hs]
  iexact Hb2

theorem splitImages.wp_proof
    (wp_encodeWith : encodeWith.spec (GF := GF) (hG := hG))
    (wp_applySnapshot : image.applySnapshot.spec (GF := GF) (hG := hG))
    (wp_append : image.append.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG)) :
    splitImages.spec (GF := GF) (hG := hG) := by
  intro bp M sp dq so sl k es ch sts eood Hns Hidx Hk Hks Hb Hbs
  wp_start as ⟨HM, Hsn, #Hes, #Hstats, #Heood⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  -- whether `so` is a snapshot
  ihave %Hhs : ⌜(!decide (sp = null)) = so.isSome⌝ $$ [Hsn]
  · cases so with
    | none => iunfold snapOpt at Hsn; icases Hsn with %h; ipureintro; simp [h]
    | some sv =>
      iunfold snapOpt at Hsn
      ihave ⟨-, %h⟩ := ownSnapM_not_null $$ Hsn
      ipureintro; simp [h]
  icases ownImage_to_pt bp M $$ HM with ⟨%v, Hbp, #Hv⟩
  wp_auto
  ihave HM := ownImage_of_pt bp v M $$ [$Hbp $Hv]
  ihave Hbase := ownImage_of_pt base_ptr v M $$ [$base $Hv]
  ihave Hnil : (slice.nil ↦* ([] : List GoSlice) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hnilc := ownSliceCap_nil (GF := GF) (V := GoSlice)
  -- write 1: the snapshot, installed in `base`
  wp_join iprop(∃ (bl : List GoSlice) (isl : GoSlice),
      imgs_ptr ↦ isl ∗ isl ↦* bl ∗ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      ([∗list] b;I ∈ bl;(if so.isSome then [snapImg M so] else []), b ↦* encStor I) ∗
      ownImage base_ptr (snapImg M so) ∗ ownImage bp M ∗ snapOpt sp dq so ∗
      before_ptr ↦ bp ∗ snap_ptr ↦ sp ∗ st_ptr ↦ sts)
    with [imgs Hnil Hnilc HM Hbase Hsn before snap st]
  · obtain rfl : so = none := by
      cases so with
      | none => rfl
      | some _ => simp at Hhs
    iexists [], slice.nil
    simp only [snapImg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    iframe imgs Hnil Hnilc HM Hbase Hsn before snap st
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  · obtain ⟨sv, rfl⟩ : ∃ sv, so = some sv := by
      cases so with
      | none => simp_all
      | some sv => exact ⟨sv, rfl⟩
    iunfold snapOpt at Hsn
    wp_apply wp_applySnapshot base_ptr M sp dq sv eood $$ [$Hpkg $Hbase $Hsn $Heood] as %err ⟨Hsn, Hres⟩
    rw [if_neg (Hns sv rfl)]
    icases Hres with ⟨-, Hbase⟩
    icases ownImage_hs bp M $$ HM with ⟨%hsp, Hhsf, #HhsO, HMback⟩
    try wp_auto
    ihave HM := HMback $$ Hhsf
    wp_apply wp_encodeWith base_ptr hsp (imgApplySnapshot M sv) M.hs $$ [$Hpkg $Hbase $HhsO]
      as %b ⟨Hb, -, Hbase⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoSlice) [b]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl, -⟩
    try wp_auto
    wp_apply wp_slice_append slice.nil [] _ [b] (DFrac.own 1) $$ [$Hnil $Hnilc $Hl] as %isl1 ⟨Hil, Hilc, -⟩
    try wp_auto
    wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
    try wp_auto
    wp_join_done
    iexists [] ++ [b], isl1
    simp only [snapImg, Option.isSome_some, ↓reduceIte, List.nil_append]
    iframe imgs Hil Hilc HM Hbase before snap st
    isplitl [Hb]
    · iapply BigSepL2.bigSepL2_singleton.2
      rw [show imgSetHardState (imgApplySnapshot M sv) M.hs = imgApplySnapshot M sv from rfl]
      iexact Hb
    iunfold snapOpt; iexact Hsn
  iintro ⟨%bl, %isl, imgs, Hil, Hilc, Hbig, Hbase, HM, Hsn, before, snap, st⟩
  wp_auto
  -- write 2: one image per entry, on a copy of `base`
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  ihave #Hes' := Hes
  iunfold entsRO at Hes'; iunfold entsPts at Hes'
  icases Hes' with ⟨%ls, #Hls, #Hbigs⟩
  ihave %Hlsl := ownSlice_len $$ Hls
  ihave %Hwfs := ownSlice_wf $$ Hls
  ihave %HesL := entsPts_len $$ Hes
  have Hsln : sint.nat sl.len = es.length := HesL.1.symm
  ihave IH : iprop(∃ (j : w64) (x : w64) (bl : List GoSlice) (isl : GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ x ∗ "imgs" ∷ imgs_ptr ↦ isl ∗ "Hil" ∷ isl ↦* bl ∗
      "Hilc" ∷ ownSliceCap GoSlice isl (DFrac.own 1) ∗
      "Hbig" ∷ ([∗list] b;I ∈ bl;(if so.isSome then [snapImg M so] else []) ++
        (List.range (sint.nat j)).map (fun c => imgAppend (snapImg M so) k (es.take (c + 1))),
        b ↦* encStor I) ∗
      "Hbase" ∷ ownImage base_ptr (snapImg M so) ∗ "HM" ∷ ownImage bp M ∗
      "before" ∷ before_ptr ↦ bp ∗ "st" ∷ st_ptr ↦ sts ∗ "ents" ∷ ents_ptr ↦ sl ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝)
    $$ [i gi imgs Hil Hilc Hbig Hbase HM before st ents]
  · iexists W64 0, _, bl, isl
    simp only [show sint.nat (W64 0) = 0 from rfl, List.range_zero, List.map_nil, List.append_nil]
    iframe
    ipureintro; exact ⟨by decide, HesL.2⟩
  wp_for IH
  wp_if_destruct
  · have Hjl : sint.nat j < es.length := by rw [← Hsln]; word
    obtain ⟨l, Hl⟩ : ∃ l, ls[sint.nat j]? = some l :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hlsl.1]; word)⟩
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) ls DFrac.discard l Hj.1 $$ [$Hls] as -
    · ipureintro; rw [show (sint.Z j).toNat = sint.nat j by word]; exact Hl
    try wp_auto
    -- `m := base`
    icases ownImage_to_pt base_ptr (snapImg M so) $$ Hbase with ⟨%vb, Hbp, #Hvb⟩
    try wp_auto
    ihave Hbase := ownImage_of_pt base_ptr vb (snapImg M so) $$ [$Hbp $Hvb]
    ihave Hm := ownImage_of_pt m_ptr vb (snapImg M so) $$ [$m $Hvb]
    -- `m.append(ents[:i+1])`
    have Hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (j + W64 1) ∧
      sint.Z (j + W64 1) ≤ sint.Z sl.cap from ⟨by decide, by word, by word⟩)]
    ihave #Htk : entsRO (slice.slice sl Loc (W64 0) (j + W64 1)) (es.take (sint.nat j + 1)) $$ []
    · rw [← Hj1]; iapply entsRO_take sl es (j + W64 1) (by word) (by word) $$ Hes
    have Hkb : es.take (sint.nat j + 1) ≠ [] →
        k ≤ uint.nat (snapImg M so).prev + 1 + (snapImg M so).ents.length := by
      intro hne
      have Hne : es ≠ [] := by intro h; subst h; simp at hne
      cases hso : so with
      | none => exact Hk hso Hne
      | some sv =>
        simp only [snapImg, imgApplySnapshot, List.length_nil]
        have := Hks sv hso Hne; omega
    have Hbb : uint.nat (snapImg M so).prev + 1 + (snapImg M so).ents.length +
        (es.take (sint.nat j + 1)).length < 2 ^ 63 := by
      have h1 := List.length_take_le (sint.nat j + 1) es
      cases hso : so with
      | none => simp only [snapImg]; omega
      | some sv =>
        simp only [snapImg, imgApplySnapshot, List.length_nil]
        have := Hbs sv hso; omega
    wp_apply wp_append m_ptr (snapImg M so) _ DFrac.discard k (es.take (sint.nat j + 1))
        (fun j' e he => Hidx j' e (by rw [List.getElem?_take] at he; split at he; exact he; cases he))
        Hkb Hbb
      $$ [$Hpkg $Hm $Htk] as ⟨Hm, -⟩
    icases ownImage_hs bp M $$ HM with ⟨%hsp, Hhsf, #HhsO, HMback⟩
    try wp_auto
    ihave HM := HMback $$ Hhsf
    wp_apply wp_encodeWith m_ptr hsp _ M.hs $$ [$Hpkg $Hm $HhsO] as %b ⟨Hb, -, Hm⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoSlice) [b]
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl, -⟩
    try wp_auto
    wp_apply wp_slice_append isl bl _ [b] (DFrac.own 1) $$ [$Hil $Hilc $Hl] as %isl' ⟨Hil, Hilc, -⟩
    try wp_auto
    wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
    try wp_auto
    wp_for_post
    iframe
    iexists j + W64 1, j, bl ++ [b], isl'
    iframe
    have Hhs' : (snapImg M so).hs = M.hs := by cases so <;> rfl
    simp only [named]
    isplitl [Hbig Hb]
    · rw [Hj1, List.range_succ, List.map_append, ← List.append_assoc]
      simp only [List.map_cons, List.map_nil]
      iapply BigSepL2.bigSepL2_snoc.2
      iframe Hbig
      rw [show imgSetHardState (imgAppend (snapImg M so) k (es.take (sint.nat j + 1))) M.hs =
          imgAppend (snapImg M so) k (es.take (sint.nat j + 1)) by
        rw [← Hhs', ← imgAppend_hs (snapImg M so) k]; generalize imgAppend _ _ _ = I; cases I; rfl]
      iexact Hb
    ipureintro; constructor <;> word
  · have Hjk : sint.nat j = es.length := by rw [← Hsln]; word
    try wp_auto
    wp_join with [st ents]
    · wp_if_destruct
      · iframe
      · try wp_auto
        wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
        try wp_auto
        wp_join_done
    iapply HΦ
    iexists bl
    have Hpre : splitPre M so k es = (if so.isSome then [snapImg M so] else []) ++
        (List.range (sint.nat j)).map (fun c => imgAppend (snapImg M so) k (es.take (c + 1))) := by
      rw [Hjk]; rfl
    rw [Hpre]
    iframe Hil Hilc Hbig HM Hsn Hes

end proof

end kvraft
end EtcdGrove
end Perennial
