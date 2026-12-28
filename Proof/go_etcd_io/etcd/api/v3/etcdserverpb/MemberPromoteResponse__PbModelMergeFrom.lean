/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberPromoteResponse__PbModelMergeFrom.lean`: the
`Header` as `CompactionResponse`'s, then a range loop over `src`'s `Members`:
each element cloned (a new `Member{}`, `Member`'s `PbModelMergeFrom` of it: `memberMergeC_empty`) and
appended; then `src`'s unknown fields appended; `memberPromoteRespMergeC`.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -5.7% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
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

theorem memberPromoteResp_hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
/-- The content while the elements are appended: `c` merged with `src`'s `Header`, and the first `j` of
`src`'s elements. -/
def memberPromoteRespMergeAt (c cs : MemberPromoteRespC) (j : Nat) : MemberPromoteRespC :=
  ⟨(memberPromoteRespMergeC c cs).header, c.members ++ cs.members.take j, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberPromoteResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_MemberMerge : Member.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    MemberPromoteResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold memberPromoteRespDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, Hks, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold memberPromoteRespDecSt
    iexists v
    iframe
  iunfold memberPromoteRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold memberPromoteRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %sss, %sps, #HsH, #HsP, #HsS, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨_ | sh, sks, u⟩
  all_goals rcases c with ⟨_ | h0, cks, cu⟩
  all_goals simp only [optHdr, optHdrDec] at Hul Huf Hsll ⊢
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
         | (ihave ⟨%Hdnn, Hh⟩ := memberPromoteResp_hdrDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_HdrMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  all_goals try wp_auto
  -- the content so far
  all_goals
    ihave Hst : memberPromoteRespDecSt (GF := GF) l (memberPromoteRespMergeAt rc rcs 0) $$ [Hl Hh Hks Hu Hucap]
    · subst hrc hrcs
      unfold memberPromoteRespDecSt memberPromoteRespMergeAt memberPromoteRespMergeC
      iexists _
      iframe Hl
      simp only [optHdrDec, Option.getD_none, Option.getD_some, List.take_zero, List.append_nil]
      iframe
      try (ipureintro; first | rfl | simp_all)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ memberPromoteRespDecSt (GF := GF) l (memberPromoteRespMergeAt rc rcs j) ∗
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
      iunfold memberPromoteRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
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
      · unfold memberPromoteRespDecSt
        iexists _
        iframe Hl
        simp only [memberPromoteRespMergeAt]
        iframe Hu Hucap
        isplitl [Hh]
        · iexact Hh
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
      iunfold memberPromoteRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, Hks, Hu, Hucap⟩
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
        unfold memberPromoteRespDecSt
        iexists _
        iframe Hl
        simp only [memberPromoteRespMergeAt, memberPromoteRespMergeC, List.take_length, List.append_nil]
        iframe

end proof

end EtcdGrove
end Perennial
