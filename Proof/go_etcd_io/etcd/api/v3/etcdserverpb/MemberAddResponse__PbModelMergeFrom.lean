/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberAddResponse__PbModelMergeFrom.lean`: the
`Header` as `CompactionResponse`'s, then a range loop over `src`'s `Members`:
each element cloned (a new `Member{}`, `Member`'s `PbModelMergeFrom` of it: `memberMergeC_empty`) and
appended; then `src`'s unknown fields appended; `memberAddRespMergeC`.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

theorem memberAddResp_hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem memberAddResp_memDecSt_nn2 (p : Loc) (m : MemberC) : memberDecSt (GF := GF) p m ⊢ ⌜p ≠ null⌝ ∗ memberDecSt p m := by
  unfold memberDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
/-- The content while the elements are appended: `c` merged with `src`'s `Header`, and the first `j` of
`src`'s elements. -/
def memberAddRespMergeAt (c cs : MemberAddRespC) (j : Nat) : MemberAddRespC :=
  ⟨(memberAddRespMergeC c cs).header, (memberAddRespMergeC c cs).member, c.members ++ cs.members.take j, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberAddResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_MemberMerge : Member.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    MemberAddResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold memberAddRespDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, Hm, Hks, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold memberAddRespDecSt
    iexists v
    iframe
  iunfold memberAddRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold memberAddRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %spm, %sss, %sps, #HsH, #HsM, #HsP, #HsS, #Hsh, #Hsm, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨_ | sh, _ | sm, sks, u⟩
  all_goals rcases c with ⟨_ | h0, _ | m0, cks, cu⟩
  all_goals simp only [optHdr, optHdrDec, optMember, optMemberDec] at Hul Huf Hsll ⊢
  -- `Header`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold hdrRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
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
            wp_apply (wp_HdrMerge «$r0_ptr» hdrEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := memberAddResp_hdrDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_HdrMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `Member`
  all_goals first
    | (icases Hsm with %Hsm0
       subst Hsm0
       try wp_auto)
    | (ihave %Hsmn0 : ⌜spm ≠ null⌝ $$ [Hsm]
       · iunfold memberRoC at Hsm; icases Hsm with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsmn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hm with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hm : memberDecSt (GF := GF) «$r0_ptr» memberEmpty $$ [«$r0»]
            · unfold memberDecSt
              iexists _
              iframe «$r0»
              simp only [memberEmpty]
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              isplitr
              · iapply ownSlice_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_MemberMerge «$r0_ptr» memberEmpty spm _) $$ [Hm] as Hm
            · iframe Hm; iright; iexact Hsm
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsmn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hm⟩ := memberAddResp_memDecSt_nn2 _ _ $$ Hm
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_MemberMerge _ _ spm _) $$ [Hm] as Hm
            · iframe Hm; iright; iexact Hsm
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsmn0)] at *
            try wp_auto))
  all_goals try wp_auto
  -- the content so far
  all_goals
    ihave Hst : memberAddRespDecSt (GF := GF) l (memberAddRespMergeAt rc rcs 0) $$ [Hl Hh Hm Hks Hu Hucap]
    · subst hrc hrcs
      unfold memberAddRespDecSt memberAddRespMergeAt memberAddRespMergeC
      iexists _
      iframe Hl
      simp only [optHdrDec, optMemberDec, Option.getD_none, Option.getD_some, List.take_zero, List.append_nil]
      iframe
      try (ipureintro; first | rfl | simp_all)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ memberAddRespDecSt (GF := GF) l (memberAddRespMergeAt rc rcs j) ∗
        "%Hj" ∷ ⌜j ≤ sks.length⌝ : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < sks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sss.len Hssl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, sps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, sks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberRoC (GF := GF) a b) hp hen $$ Hsk
      ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
      · iunfold memberRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      wp_apply (wp_load_slice_index (V := Loc) sss (sint.Z (W64 (j : Int))) sps DFrac.discard p h0) as -
      · isplitr
        · iexact HsS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      ihave Hcs : memberDecSt (GF := GF) «$r0_ptr» memberEmpty $$ [«$r0»]
      · unfold memberDecSt
        iexists _
        iframe «$r0»
        simp only [memberEmpty]
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl⟩
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        isplitr
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try wp_auto
      wp_apply (wp_MemberMerge «$r0_ptr» memberEmpty p en) $$ [Hcs] as Hcs
      · iframe Hcs; iright; iexact Hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), memberMergeC_empty]
      try wp_auto
      iunfold memberAddRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, Hm, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
      try wp_auto
      wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %pl %Hpl ⟨Hsl, Hslc⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), p
      rw [hw]
      iframe
      have hrk : rcs.members = sks := by subst hrcs; rfl
      isplitl
      · unfold memberAddRespDecSt
        iexists _
        iframe Hl
        simp only [memberAddRespMergeAt]
        iframe Hu Hucap
        isplitl [Hh]
        · iexact Hh
        isplitl [Hm]
        · iexact Hm
        iexists (ps ++ [«$r0_ptr»])
        iframe Hps Hpscap
        rw [hrk, List.take_add_one, hen]
        simp only [Option.toList_some, ← List.append_assoc]
        iapply BigSepL2.bigSepL2_snoc.2
        iframe
      ipureintro; omega
    · have hc := rangeIdx_end j sss.len Hssl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = sks.length := by omega
      subst hjl
      iunfold memberAddRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, Hm, Hks, Hu, Hucap⟩
      try wp_auto
      -- the unknown fields
      wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : u = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      all_goals
        try wp_auto
        iapply HΦ
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
        subst hrc hrcs
        unfold memberAddRespDecSt
        iexists _
        iframe Hl
        simp only [memberAddRespMergeAt, memberAddRespMergeC, List.take_length, List.append_nil]
        iframe

end proof

end EtcdGrove
end Perennial
