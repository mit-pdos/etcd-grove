/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelAppend.lean`: the conf state, if set,
as its size `k` (`ConfState.PbModelSize(cached)`), its tag, `k` as a varint, its encoding
(`ConfState.PbModelAppend`) and the check that the encoding has `k` bytes (uncached it passes, `k` the conf
state's size below `2^63` by the premise; cached a mismatch is the size-mismatch error, else the check has
shown `k` the encoding's length); then `Index`, `Term` as tags and varints and the unknown fields:
`metaEncC` (`metaEncC_unfold`). As `ConfChangeV2`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint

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
theorem raftpb.SnapshotMetadata.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_SizeCS : raftpb.ConfState.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendCS : raftpb.ConfState.PbModelAppend.spec (GF := GF) (hG := hG)) :
    raftpb.SnapshotMetadata.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq m b bs cached hsz
  rcases m with ⟨cs, ix, tm, u⟩
  wp_start as ⟨Hm, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  iunfold smPtsCC at Hm
  icases Hm with ⟨%pc, %pi, %pt, %Hl, HC, Hc, HI, #HIc, HT, #HTc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  try simp only at hsz
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the conf state
  rcases cs with _ | c
  all_goals (iunfold csOptCC at Hc; try simp only)
  all_goals first
    | (icases Hc with %Hpc; subst Hpc; wp_auto)
    | (icases Hc with (Hc | Hc))
  all_goals try (
    ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hc
    simp only [decide_eq_false Hpc, Bool.not_false]
    wp_auto
    wp_apply (wp_SizeCS pc _ c _ _ false) $$ [$Hc] as %k ⟨Hc, %Hkk, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (wp_AppendCS pc _ c _ b2 _ _) $$ [$Hc $Hb $Hcap] as %b3 ⟨Hc, Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlb : sint.Z b2.len + (csEncC c).length = sint.Z b3.len := by
      obtain ⟨h2, h2'⟩ := Hb2l
      obtain ⟨h3, h3'⟩ := Hb3l
      simp only [List.length_append] at h2 h3
      have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
      have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
      omega
    by_cases hm : b3.len - b2.len = k
    rotate_left
    · -- a mismatch: only cached
      simp only [hm, _root_.decide_false, Bool.not_false]
      wp_auto
      wp_alloc er as Her
      wp_auto
      iapply HΦ
      isplitl [HC Hc HI HT]
      · iapply (smPtsCC_fold l dq ⟨some c, _, _, u⟩ _ _ _ Hl) $$ HC [Hc] HI HIc HT HTc Hpb
        iunfold csOptCC
        first | (ileft; iexact Hc) | (iright; iexact Hc)
      iright
      ipureintro
      refine ⟨?_, by simp [interface.mkOk]⟩
      cases cached
      · exfalso
        have hk := Hkk (Or.inl rfl) (by simp only [metaSize, lenSize] at hsz; omega)
        exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [csEncC_length]; exact hk))
      · rfl
    have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
    simp only [hm, _root_.decide_true, Bool.not_true]
    wp_auto
    rw [huk])
  -- `Index`, `Term`
  all_goals rcases ix with _ | i
  all_goals ihave #HIc' := HIc
  all_goals (try (iunfold optCell at HIc'; simp only))
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk1])
  all_goals rcases tm with _ | t
  all_goals ihave #HTc' := HTc
  all_goals (try (iunfold optCell at HTc'; simp only))
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hk $Hk1]
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk1⟩
       ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1])
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b9 ⟨Hb, Hcap, -, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
    iapply HΦ
    isplitr [Hb Hcap Hk]
    · first
        | (iapply (smPtsCC_fold l dq ⟨none, _, _, u⟩ _ _ _ Hl) $$ HC [] HI HIc HT HTc Hpb
           iunfold csOptCC; ipureintro; rfl)
        | (iapply (smPtsCC_fold l dq ⟨some c, _, _, u⟩ _ _ _ Hl) $$ HC [Hc] HI HIc HT HTc Hpb
           iunfold csOptCC
           first | (ileft; iexact Hc) | (iright; iexact Hc))
    ileft
    rw [metaEncC_unfold]
    simp only [Wire.tag, List.append_assoc, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
