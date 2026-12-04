/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/StatusResponse__PbModelMergeFrom.lean`: the destination's
fields apart (`typedPointsto_split`), then each field's statement joined (`wp_join ... at next`, as raftpb's
`Message`'s) into the field's merged state: the `Header` and the `DowngradeInfo` as `MemberAddResponse`'s sub-messages
(merged into the destination's, allocated empty if nil, by their `PbModelMergeFrom`), a set scalar, non-empty string
or true bool copied, `src`'s `Errors` and unknown fields appended; the fields put back together
(`typedPointsto_combine`): `statusRespMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem statusResp_hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem statusResp_dgiDecSt_nn2 (p : Loc) (m : DowngradeInfoC) :
    downgradeInfoDecSt (GF := GF) p m ⊢ ⌜p ≠ null⌝ ∗ downgradeInfoDecSt p m := by
  unfold downgradeInfoDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_DgiMerge : DowngradeInfo.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    StatusResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold statusRespDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hv, Hh, Hd, HE, HEc, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold statusRespDecSt
    iexists v
    iframe
    ipureintro; exact Hv
  iunfold statusRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold statusRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %spd, %sss, #HF, #HsS, #Hsh, #Hsd⟩
  iunfold statusRespFields at HF
  icases HF with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8, #HF9, #HF10, #HF11, #HF12, #HF13⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  -- the destination's fields, apart
  rcases v with ⟨vst, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, vuf, vsc⟩
  simp only [statusRespVals] at Hv
  obtain ⟨h2, h3, h4, h5, h6, h7, h9, h10, h11, h12⟩ := Hv
  subst h2 h3 h4 h5 h6 h7 h9 h10 h11 h12
  simp only
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨FSt, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, FUf, FSc, -⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- `Header`
  wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F1" ∷ l.[etcdserverpb.StatusResponse, go!"Header"] ↦ p ∗ "Hh" ∷ optHdrDec p (statusRespMergeC c cs).header)
    at next with [m src F1 Hh] as ⟨%q1, m, src, F1, Hh⟩
  · cases hcs : cs.header with
    | none =>
      ihave #Hc := Hsh
      iunfold optHdr at Hc
      try simp only
      icases Hc with %Hp
      subst Hp
      wp_auto
      wp_join_done
      iexists _
      iframe
      simp only [statusRespMergeC, hcs]
      iexact Hh
    | some sh =>
      ihave #Hc := Hsh
      iunfold optHdr at Hc
      try simp only
      ihave %Hp : ⌜sph ≠ null⌝ $$ [Hc]
      · iunfold hdrRoC at Hc; icases Hc with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      simp only [decide_eq_false Hp, Bool.not_false]
      wp_auto
      cases hc : c.header with
      | none =>
        iunfold optHdrDec at Hh
        try simp only
        icases Hh with %Hdn
        subst Hdn
        wp_auto
        ihave Hh : hdrDecSt (GF := GF) «$r0_ptr» hdrEmpty $$ [«$r0»]
        · unfold hdrDecSt
          iexists _
          iframe «$r0»
          simp only [hdrEmpty]
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          isplitr
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        try wp_auto
        wp_apply (wp_HdrMerge «$r0_ptr» hdrEmpty sph sh) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)] at *
        try wp_auto
        wp_join_done
        iexists _
        iframe
        simp only [statusRespMergeC, hcs, hc, Option.getD_none, optHdrDec]
        iexact Hh
      | some h0 =>
        iunfold optHdrDec at Hh
        try simp only
        ihave ⟨%Hdnn, Hh⟩ := statusResp_hdrDecSt_nn2 _ _ $$ Hh
        try wp_auto
        simp only [decide_eq_false Hdnn]
        try wp_auto
        wp_apply (wp_HdrMerge _ h0 sph sh) $$ [Hh] as Hh
        · iframe Hh; iright; iexact Hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)] at *
        try wp_auto
        wp_join_done
        iexists _
        iframe
        simp only [statusRespMergeC, hcs, hc, Option.getD_some, optHdrDec]
        iexact Hh
  -- `Version`
  wp_join iprop(∃ x : List w8, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F2" ∷ l.[etcdserverpb.StatusResponse, go!"Version"] ↦ x ∗ "%Hx2" ∷ ⌜x = (statusRespMergeC c cs).version⌝)
    at next with [m src F2] as ⟨%q2, m, src, F2, %Hx2⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_if_destruct
    · try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      have hne : cs.version.length ≠ 0 := by word
      rw [if_neg (fun h => hne (by rw [h]; rfl))]
    · try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      rw [if_pos (List.eq_nil_of_length_eq_zero (by word))]
  -- `DbSize`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F3" ∷ l.[etcdserverpb.StatusResponse, go!"DbSize"] ↦ x ∗ "%Hx3" ∷ ⌜x = (statusRespMergeC c cs).dbSize⌝)
    at next with [m src F3] as ⟨%q3, m, src, F3, %Hx3⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `Leader`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F4" ∷ l.[etcdserverpb.StatusResponse, go!"Leader"] ↦ x ∗ "%Hx4" ∷ ⌜x = (statusRespMergeC c cs).leader⌝)
    at next with [m src F4] as ⟨%q4, m, src, F4, %Hx4⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `RaftIndex`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F5" ∷ l.[etcdserverpb.StatusResponse, go!"RaftIndex"] ↦ x ∗ "%Hx5" ∷ ⌜x = (statusRespMergeC c cs).raftIndex⌝)
    at next with [m src F5] as ⟨%q5, m, src, F5, %Hx5⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `RaftTerm`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F6" ∷ l.[etcdserverpb.StatusResponse, go!"RaftTerm"] ↦ x ∗ "%Hx6" ∷ ⌜x = (statusRespMergeC c cs).raftTerm⌝)
    at next with [m src F6] as ⟨%q6, m, src, F6, %Hx6⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `RaftAppliedIndex`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F7" ∷ l.[etcdserverpb.StatusResponse, go!"RaftAppliedIndex"] ↦ x ∗ "%Hx7" ∷ ⌜x = (statusRespMergeC c cs).raftAppliedIndex⌝)
    at next with [m src F7] as ⟨%q7, m, src, F7, %Hx7⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `Errors`: appended unless nil
  wp_join iprop(∃ es : GoSlice, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F8" ∷ l.[etcdserverpb.StatusResponse, go!"Errors"] ↦ es ∗ "HE" ∷ es ↦* (statusRespMergeC c cs).errors ∗
      "HEc" ∷ ownSliceCap GoString es (DFrac.own 1))
    at next with [m src F8 HE HEc] as ⟨%q8, m, src, F8, HE, HEc⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
    | (try wp_auto
       wp_apply wp_slice_append $$ [$HE $HEc $HsS] as %i' ⟨HE, HEc, -⟩
       try wp_auto
       wp_join_done
       iexists _
       simp only [statusRespMergeC]
       iframe)
    | (have hs0 : cs.errors = [] := by
         apply List.eq_nil_of_length_eq_zero
         rw [Hssl.1]
         first | rfl | simp | word | simp_all
       try wp_auto
       wp_join_done
       iexists _
       simp only [statusRespMergeC, hs0, List.append_nil]
       iframe)
  -- `DbSizeInUse`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F9" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeInUse"] ↦ x ∗ "%Hx9" ∷ ⌜x = (statusRespMergeC c cs).dbSizeInUse⌝)
    at next with [m src F9] as ⟨%q9, m, src, F9, %Hx9⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `IsLearner`
  wp_join iprop(∃ x : Bool, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F10" ∷ l.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦ x ∗ "%Hx10" ∷ ⌜x = (statusRespMergeC c cs).isLearner⌝)
    at next with [m src F10] as ⟨%q10, m, src, F10, %Hx10⟩
  · cases hb : cs.isLearner
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp [statusRespMergeC, hb]
  -- `StorageVersion`
  wp_join iprop(∃ x : List w8, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F11" ∷ l.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦ x ∗ "%Hx11" ∷ ⌜x = (statusRespMergeC c cs).storageVersion⌝)
    at next with [m src F11] as ⟨%q11, m, src, F11, %Hx11⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl11
    wp_if_destruct
    · try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      have hne : cs.storageVersion.length ≠ 0 := by word
      rw [if_neg (fun h => hne (by rw [h]; rfl))]
    · try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      rw [if_pos (List.eq_nil_of_length_eq_zero (by word))]
  -- `DbSizeQuota`
  wp_join iprop(∃ x : w64, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F12" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦ x ∗ "%Hx12" ∷ ⌜x = (statusRespMergeC c cs).dbSizeQuota⌝)
    at next with [m src F12] as ⟨%q12, m, src, F12, %Hx12⟩
  · try wp_auto
    wp_if_destruct
    all_goals
      try wp_auto
      wp_join_done
      iexists _
      iframe
      ipureintro
      simp only [statusRespMergeC]
      split <;> simp_all
  -- `DowngradeInfo`
  wp_join iprop(∃ p : Loc, "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "F13" ∷ l.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦ p ∗ "Hd" ∷ optDowngradeInfoDec p (statusRespMergeC c cs).downgradeInfo)
    at next with [m src F13 Hd] as ⟨%q13, m, src, F13, Hd⟩
  · cases hcs : cs.downgradeInfo with
    | none =>
      ihave #Hc := Hsd
      iunfold optDowngradeInfo at Hc
      try simp only
      icases Hc with %Hp
      subst Hp
      wp_auto
      wp_join_done
      iexists _
      iframe
      simp only [statusRespMergeC, hcs]
      iexact Hd
    | some sh =>
      ihave #Hc := Hsd
      iunfold optDowngradeInfo at Hc
      try simp only
      ihave %Hp : ⌜spd ≠ null⌝ $$ [Hc]
      · iunfold downgradeInfoRoC at Hc; icases Hc with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      simp only [decide_eq_false Hp, Bool.not_false]
      wp_auto
      cases hc : c.downgradeInfo with
      | none =>
        iunfold optDowngradeInfoDec at Hd
        try simp only
        icases Hd with %Hdn
        subst Hdn
        wp_auto
        ihave Hd : downgradeInfoDecSt (GF := GF) «$r0_ptr» downgradeInfoEmpty $$ [«$r0»]
        · unfold downgradeInfoDecSt
          iexists _
          iframe «$r0»
          simp only [downgradeInfoEmpty]
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          isplitr
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        try wp_auto
        wp_apply (wp_DgiMerge «$r0_ptr» downgradeInfoEmpty spd sh) $$ [Hd] as Hd
        · iframe Hd; iright; iexact Hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)] at *
        try wp_auto
        wp_join_done
        iexists _
        iframe
        simp only [statusRespMergeC, hcs, hc, Option.getD_none, optDowngradeInfoDec]
        iexact Hd
      | some h0 =>
        iunfold optDowngradeInfoDec at Hd
        try simp only
        ihave ⟨%Hdnn, Hd⟩ := statusResp_dgiDecSt_nn2 _ _ $$ Hd
        try wp_auto
        simp only [decide_eq_false Hdnn]
        try wp_auto
        wp_apply (wp_DgiMerge _ h0 spd sh) $$ [Hd] as Hd
        · iframe Hd; iright; iexact Hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hp)] at *
        try wp_auto
        wp_join_done
        iexists _
        iframe
        simp only [statusRespMergeC, hcs, hc, Option.getD_some, optDowngradeInfoDec]
        iexact Hd
  -- the unknown fields
  try wp_auto
  wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩
       try wp_auto)
    | (have hu0 : cs.uf = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       ihave Hu : vuf ↦* (c.uf ++ cs.uf) $$ [Hu]
       · rw [hu0, List.append_nil]; iexact Hu
       try wp_auto)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold statusRespDecSt
    iexists (etcdserverpb.StatusResponse.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    isplitl [FSt F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 FUf FSc]
    · iapply typedPointsto_combine _ _ _ Hlnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    simp only
    isplitr
    · ipureintro
      simp only [statusRespVals]
      exact ⟨Hx2, Hx3, Hx4, Hx5, Hx6, Hx7, Hx9, Hx10, Hx11, Hx12⟩
    simp only [statusRespMergeC]
    iframe

end proof

end EtcdGrove
end Perennial
