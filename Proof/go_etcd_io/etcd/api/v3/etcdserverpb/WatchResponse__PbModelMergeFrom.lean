/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchResponse__PbModelMergeFrom.lean`: the `Header` as
`RangeResponse`'s; then each scalar's `if` (a non-zero `WatchId`/`CompactRevision`, a set `bool`, a non-empty
`CancelReason` stored), joined (`wp_join`) into the content merged so far (`watchRespMergeAt`); then a range loop over
`src`'s `Events`: each element cloned (a new `Event{}`, `Event`'s `PbModelMergeFrom` of it: `eventMergeC_empty`) and
appended; then `src`'s unknown fields appended; `watchRespMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchResponse__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelMergeFrom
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

theorem watchResp_hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
/-- The content while it is merged: `c` merged with `src`'s `Header`, its first `k` scalars, and the first `j` of
`src`'s elements. -/
abbrev watchRespMergeAt (c cs : WatchRespC) (k j : Nat) : WatchRespC :=
  ⟨(watchRespMergeC c cs).header,
   if 1 ≤ k then (watchRespMergeC c cs).watchId else c.watchId,
   if 2 ≤ k then (watchRespMergeC c cs).created else c.created,
   if 3 ≤ k then (watchRespMergeC c cs).canceled else c.canceled,
   if 4 ≤ k then (watchRespMergeC c cs).compactRevision else c.compactRevision,
   if 5 ≤ k then (watchRespMergeC c cs).cancelReason else c.cancelReason,
   if 6 ≤ k then (watchRespMergeC c cs).fragment else c.fragment,
   c.events ++ cs.events.take j, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_EventMerge : mvccpb.Event.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    WatchResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold watchRespDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, %Hd, Hks, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold watchRespDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold watchRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold watchRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %sss, %sps, #HsH, #HsW, #HsCr, #HsCa, #HsR, #HsN, #HsF, #HsP, #HsS, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨_ | sh, sx, scr, sca, sy, sn, sfr, sks, u⟩
  all_goals rcases c with ⟨_ | h0, cx, ccr, cca, cy, cn, cfr, cks, cu⟩
  all_goals simp only [optHdr, optHdrDec] at Hul Huf Hd Hsll ⊢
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
         | (ihave ⟨%Hdnn, Hh⟩ := watchResp_hdrDecSt_nn2 _ _ $$ Hh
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
    ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 0 0) $$ [Hl Hh Hks Hu Hucap]
    · subst hrc hrcs
      unfold watchRespDecSt watchRespMergeAt watchRespMergeC
      iexists _
      iframe Hl
      simp only [optHdrDec, Option.getD_none, Option.getD_some, List.take_zero, List.append_nil]
      iframe
      try (ipureintro; first | rfl | exact Hd | simp_all | (simp only [ite_true]; exact Hd))
  -- `WatchId`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 1 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 1 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 1 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 1 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 1 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- `Created`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 2 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 2 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 2 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 2 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 2 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- `Canceled`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 3 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 3 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 3 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 3 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 3 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- `CompactRevision`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 4 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 4 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 4 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 4 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 4 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- `CancelReason`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 5 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 5 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                first
                  | (have hne : ¬ sn = [] := by
                       have : sn.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       intro h; rw [h] at this; exact this rfl
                     simp_all)
                  | (have he : sn = [] := by
                       have : sn.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       exact List.eq_nil_of_length_eq_zero this
                     simp_all)
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 5 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                first
                  | (have hne : ¬ sn = [] := by
                       have : sn.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       intro h; rw [h] at this; exact this rfl
                     simp_all)
                  | (have he : sn = [] := by
                       have : sn.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       exact List.eq_nil_of_length_eq_zero this
                     simp_all)
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 5 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                first
                  | (have hne : ¬ sn = [] := by
                       have : sn.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       intro h; rw [h] at this; exact this rfl
                     simp_all)
                  | (have he : sn = [] := by
                       have : sn.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       exact List.eq_nil_of_length_eq_zero this
                     simp_all)
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 5 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                first
                  | (have hne : ¬ sn = [] := by
                       have : sn.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       intro h; rw [h] at this; exact this rfl
                     simp_all)
                  | (have he : sn = [] := by
                       have : sn.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
                       exact List.eq_nil_of_length_eq_zero this
                     simp_all)
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- `Fragment`
  all_goals
    iunfold watchRespDecSt at Hst
    icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
    wp_join iprop("Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 0) ∗ "m" ∷ m_ptr ↦ l ∗
        "src" ∷ src_ptr ↦ src)
      with [Hl Hh Hks Hu Hucap m src] as ⟨Hst, m, src⟩
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
    · (try wp_auto
       first | wp_join_done | skip
       first
         | (ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done)
         | (isplitr
            · ipureintro; rfl
            ihave Hst : watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 0) $$ [Hl Hh Hks Hu Hucap]
            · unfold watchRespDecSt
              iexists _
              isplitl [Hl]
              · iexact Hl
              isplitl [Hh]
              · iexact Hh
              isplitr
              · ipureintro
                subst hrc hrcs
                simp only [watchRespMergeAt, watchRespMergeC] at Hd1 ⊢
                simp_all
              isplitl [Hks]
              · iexact Hks
              isplitl [Hu]
              · iexact Hu
              iexact Hucap
            iframe
            done))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ watchRespDecSt (GF := GF) l (watchRespMergeAt rc rcs 6 j) ∗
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
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => eventRoC (GF := GF) a b) hp hen $$ Hsk
      ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
      · iunfold eventRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      wp_apply (wp_load_slice_index (V := Loc) sss (sint.Z (W64 (j : Int))) sps DFrac.discard p h0) as -
      · isplitr
        · iexact HsS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      ihave Hcs : eventDecSt (GF := GF) «$r0_ptr» eventEmpty $$ [«$r0»]
      · unfold eventDecSt
        iexists _
        iframe «$r0»
        simp only [eventEmpty, optKvDec, optKvDec]
        isplitr
        · ipureintro; rfl
        isplitr
        · ipureintro; rfl
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try wp_auto
      wp_apply (wp_EventMerge «$r0_ptr» eventEmpty p en) $$ [Hcs] as Hcs
      · iframe Hcs; iright; iexact Hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), eventMergeC_empty]
      try wp_auto
      iunfold watchRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, %Hd1, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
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
      have hrk : rcs.events = sks := by subst hrcs; rfl
      isplitl
      · unfold watchRespDecSt
        iexists _
        iframe Hl
        simp only [watchRespMergeAt] at Hd1 ⊢
        iframe Hu Hucap
        isplitl [Hh]
        · iexact Hh
        isplitr
        · ipureintro; exact Hd1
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
      iunfold watchRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, %Hd1, Hks, Hu, Hucap⟩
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
        unfold watchRespDecSt
        unfold watchRespMergeAt at Hd1
        iexists _
        iframe Hl
        simp only [watchRespMergeAt, watchRespMergeC, List.take_length, List.append_nil] at Hd1 ⊢
        iframe
        try (ipureintro; first | exact Hd1 | simp_all | (constructor <;> simp_all))

end proof

end EtcdGrove
end Perennial
