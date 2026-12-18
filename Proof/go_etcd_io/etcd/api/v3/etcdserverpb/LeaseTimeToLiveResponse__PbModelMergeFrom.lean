/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseTimeToLiveResponse__PbModelMergeFrom.lean`: each present
sub-message of the frozen `src` merged into the destination's (allocated empty if nil) by its
`PbModelMergeFrom`, then a non-zero `ID`/`TTL`/`GrantedTTL` stored; then a range loop over `src`'s `Keys`
(as `LeaseLeasesResponse`'s over `Leases`): each key copied (`append([]byte{}, e...)`), the copy frozen, and
appended to the destination's `Keys` (`leaseTTLRespMergeAt`: the content with the first `j` keys); then
`src`'s unknown fields appended; `leaseTTLRespMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

theorem leaseTTLResp_hdrDecSt_nn2 (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

/-- The content while the keys are appended: `c` merged with `src`'s `Header` and scalars, and the first `j`
of `src`'s keys. -/
def leaseTTLRespMergeAt (c cs : LeaseTTLRespC) (j : Nat) : LeaseTTLRespC :=
  ⟨(leaseTTLRespMergeC c cs).header, (leaseTTLRespMergeC c cs).id, (leaseTTLRespMergeC c cs).ttl,
    (leaseTTLRespMergeC c cs).grantedTtl, c.keys ++ cs.keys.take j, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseTimeToLiveResponse.PbModelMergeFrom.wp_proof
    (wp_HdrMerge : ResponseHeader.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    LeaseTimeToLiveResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold leaseTTLRespDecSt at Hst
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
    unfold leaseTTLRespDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold leaseTTLRespRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold leaseTTLRespSubs at Hsubs
  icases Hsubs with ⟨%sph, %sks, %sss, #HsH, #HsI, #HsT, #HsG, #HsK, #HsS, #Hsk, #Hsh⟩
  iunfold keysFz at Hsk
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨_ | sh, sx, sy, sz, skl, u⟩
  all_goals rcases c with ⟨_ | h0, cx, cy, cz, ckl, cu⟩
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
         | (ihave ⟨%Hdnn, Hh⟩ := leaseTTLResp_hdrDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_HdrMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `ID`, `TTL`, `GrantedTTL`
  all_goals wp_if_destruct
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- the content so far
  all_goals
    ihave Hst : leaseTTLRespDecSt (GF := GF) l (leaseTTLRespMergeAt rc rcs 0) $$ [Hl Hh Hks Hu Hucap]
    · subst hrc hrcs
      unfold leaseTTLRespDecSt leaseTTLRespMergeAt leaseTTLRespMergeC
      iexists _
      iframe Hl
      simp only [optHdrDec, Option.getD_none, Option.getD_some, List.take_zero, List.append_nil]
      iframe
      try (ipureintro; first | rfl | simp_all)
  -- the keys
  all_goals
    ihave HI : (∃ (j : Nat) (ev : GoSlice), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ leaseTTLRespDecSt (GF := GF) l (leaseTTLRespMergeAt rc rcs j) ∗
        "%Hj" ∷ ⌜j ≤ skl.length⌝ : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < skl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sks.len Hssl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, sss[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, skl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => (a ↦*□ b : IProp GF)) hp hen $$ Hsk
      wp_apply (wp_load_slice_index (V := GoSlice) sks (sint.Z (W64 (j : Int))) sss DFrac.discard p h0) as -
      · isplitr
        · iexact HsS
        ipureintro; rw [hsj]; exact hp
      iunfold leaseTTLRespDecSt at Hst
      icases Hst with ⟨%v1, Hl, Hh, %Hd1, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
      iunfold keysFz at Hbig
      try wp_auto
      wp_apply (wp_slice_literal_nonnull (V := w8) [])
      isplitr
      · ipureintro; rfl
      iintro %q %Hq ⟨Hql, Hqlc⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hql $Hqlc $Hx] as %d' ⟨Hcs, -, -⟩
      simp only [List.nil_append]
      imod ownSlice_persist $$ Hcs with #Hcs
      try wp_auto
      wp_apply (wp_slice_literal_nonnull (V := GoSlice) [d'])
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
      have hrk : rcs.keys = skl := by subst hrcs; rfl
      isplitl
      · unfold leaseTTLRespDecSt
        iexists _
        iframe Hl
        simp only [leaseTTLRespMergeAt] at Hd1 ⊢
        iframe Hu Hucap
        isplitl [Hh]
        · iexact Hh
        isplitr
        · ipureintro; exact Hd1
        iexists (ps ++ [d'])
        iframe Hps Hpscap
        unfold keysFz
        rw [hrk, List.take_add_one, hen]
        simp only [Option.toList_some, ← List.append_assoc]
        iapply BigSepL2.bigSepL2_snoc.2
        iframe
        try iexact Hcs
      ipureintro; omega
    · have hc := rangeIdx_end j sks.len Hssl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = skl.length := by omega
      subst hjl
      iunfold leaseTTLRespDecSt at Hst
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
        simp only [leaseTTLRespMergeAt, leaseTTLRespMergeC, List.take_length] at Hd1 ⊢
        unfold leaseTTLRespDecSt
        iexists _
        iframe Hl
        simp only [optHdrDec, Option.getD_none, Option.getD_some, List.append_nil]
        iframe
        try (ipureintro; first | exact Hd1 | simp_all)

end proof

end EtcdGrove
end Perennial
