/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__PbModelAppend.lean`: `Data`, if set, as a
length-delimited record; the metadata, if set, as its size `k` (`SnapshotMetadata.PbModelSize(cached)`),
its tag, `k` as a varint, its append (`SnapshotMetadata.PbModelAppend`, whose own error is returned as is)
and the check that its encoding has `k` bytes (uncached it passes, by the premise; cached a mismatch is the
size-mismatch error); then the unknown fields: `snapEncC` (`snapEncC_unfold`). As `SnapshotMetadata`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem raftpb.Snapshot.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_SizeSM : raftpb.SnapshotMetadata.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendSM : raftpb.SnapshotMetadata.PbModelAppend.spec (GF := GF) (hG := hG)) :
    raftpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq s b bs cached hsz
  rcases s with ⟨dt, md, u⟩
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold ownSnapCC at Hm
  icases Hm with ⟨%ds, %pm, %Hl, HD, Hd, HM, Hm, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Data`
  rcases dt with _ | d
  all_goals (iunfold bytesCC at Hd; try simp only)
  all_goals first
    | (icases Hd with %Hds; subst Hds; wp_auto
       ihave Hd : bytesCC slice.nil dq none $$ []
       · iunfold bytesCC; ipureintro; rfl)
    | (icases Hd with ⟨%Hds, Hd⟩
       try wp_auto
       simp only [Hds, _root_.decide_false, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hd] as %b2 ⟨Hb, Hcap, Hd, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
       ihave Hd : bytesCC ds dq (some d) $$ [Hd]
       · iunfold bytesCC; simp only; iframe; ipureintro; exact Hds)
  -- the metadata
  all_goals rcases md with _ | mm
  all_goals (iunfold smOptCC at Hm; try simp only)
  all_goals first
    | (icases Hm with %Hpm; subst Hpm; wp_auto
       ihave Hm : smOptCC null dq none $$ []
       · iunfold smOptCC; ipureintro; rfl)
    | (
    ihave %Hpm := smPtsCC_ne_null _ _ _ $$ Hm
    simp only [decide_eq_false Hpm, Bool.not_false]
    wp_auto
    have hms : metaSize mm < 2 ^ 63 := metaSize_lt_of_snap _ mm rfl hsz
    wp_apply (wp_SizeSM pm _ mm _) $$ [$Hm] as %k ⟨Hm, %Hkk⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1]
    ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (wp_AppendSM pm _ mm b4 _ _ hms) $$ [$Hm $Hb $Hcap] as %b5 %err ⟨Hm, Hr⟩
    icases Hr with (⟨%Herr, Hb, Hcap, Hk1⟩ | %Herr)
    rotate_left
    · -- the metadata's own error (cached only), returned as is
      obtain ⟨hc, hne⟩ := Herr
      cases err
      all_goals try (exact absurd rfl hne)
      simp only
      wp_auto
      iapply HΦ
      isplitl [HD Hd HM Hm]
      · iapply (ownSnapCC_fold l dq ⟨_, some mm, u⟩ _ _ Hl) $$ HD Hd HM [Hm] Hpb
        iunfold smOptCC; iexact Hm
      iright
      ipureintro; exact ⟨hc, hne⟩
    subst Herr
    ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1]
    ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
    wp_auto
    have hlb : sint.Z b4.len + (metaEncC mm).length = sint.Z b5.len := by
      obtain ⟨h2, h2'⟩ := Hb4l
      obtain ⟨h3, h3'⟩ := Hb5l
      simp only [List.length_append] at h2 h3
      have e2 : ((sint.nat b4.len : Nat) : Int) = sint.Z b4.len := Int.toNat_of_nonneg h2'
      have e3 : ((sint.nat b5.len : Nat) : Int) = sint.Z b5.len := Int.toNat_of_nonneg h3'
      omega
    by_cases hm : b5.len - b4.len = k
    rotate_left
    · -- a mismatch: only cached
      simp only [hm, _root_.decide_false, Bool.not_false]
      wp_auto
      wp_alloc er as Her
      wp_auto
      iapply HΦ
      isplitr [Hb Hcap Hk]
      · iapply (ownSnapCC_fold l dq ⟨_, some mm, u⟩ _ _ Hl) $$ HD Hd HM [Hm] Hpb
        iunfold smOptCC; iexact Hm
      iright
      ipureintro
      refine ⟨?_, by simp [interface.mkOk]⟩
      cases cached
      · exfalso
        have hk := Hkk rfl hms
        exact hm (lenCheck_ne b5.len b4.len k _ hlb Hb4l.2 (by rw [metaEncC_length]; exact hk))
      · rfl
    have huk := lenCheck b5.len b4.len k _ hlb Hb4l.2 hm
    simp only [hm, _root_.decide_true, Bool.not_true]
    wp_auto
    rw [huk]
    ihave Hm : smOptCC pm dq (some mm) $$ [Hm]
    · iunfold smOptCC; iexact Hm)
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    isplitr [Hb Hcap Hk]
    · iapply (ownSnapCC_fold l dq ⟨_, _, u⟩ _ _ Hl) $$ HD Hd HM Hm Hpb
    ileft
    rw [snapEncC_unfold]
    simp only [Wire.tag, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
