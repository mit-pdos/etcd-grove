/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberAddResponse__PbModelDecodeField.lean`: a known record's
bytes decoded into the sub-message (allocated empty if nil) by its `PbModelDecode` at `depth - 1`
(non-zero: `depth ≥ 2`); any other record skipped and kept, as `PutRequest`'s.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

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
variable [models_lab.pbcodec.Assumptions]

theorem memberAddResp_hdrDecSt_nn (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem memberAddResp_memDecSt_nn (p : Loc) (m : MemberC) : memberDecSt (GF := GF) p m ⊢ ⌜p ≠ null⌝ ∗ memberDecSt p m := by
  unfold memberDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberAddResponse.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_MemberDecode : Member.PbModelDecode.spec (GF := GF) (hG := hG)) :
    MemberAddResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold memberAddRespDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hh, Hm, Hks, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  have hw4 : uint.nat (W64 4) = 4 := rfl
  have hw5 : uint.nat (W64 5) = 5 := rfl
  have hw6 : uint.nat (W64 6) = 6 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | -- `Header`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [memberAddRespStep_len c 1 (Or.inl rfl)]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold memberAddRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.header with
         | none =>
           simp only [optHdrDec]
           icases Hh with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : hdrDecSt (GF := GF) «$r0_ptr» hdrEmpty $$ [«$r0»]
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
           wp_apply (wp_HdrDecode «$r0_ptr» hdrEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [memberAddRespApplyK, hch, Option.getD_none]
           cases hd : hdrDecodeInto hdrEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with header := some c2 }
             unfold memberAddRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold memberAddRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
         | some c0 =>
           simp only [optHdrDec]
           ihave ⟨%Hpn, Hh⟩ := memberAddResp_hdrDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_HdrDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [memberAddRespApplyK, hch, Option.getD_some]
           cases hd : hdrDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with header := some c2 }
             unfold memberAddRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold memberAddRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all))
    | -- `Member`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2]
       rw [memberAddRespStep_len c 2 (Or.inr (Or.inl rfl))]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold memberAddRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.member with
         | none =>
           simp only [optMemberDec]
           icases Hm with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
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
           wp_apply (wp_MemberDecode «$r0_ptr» memberEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [memberAddRespApplyK, hch, Option.getD_none]
           cases hd : memberDecodeInto memberEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with member := some c2 }
             unfold memberAddRespDecSt
             iexists _
             iframe Hl
             simp only [optMemberDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold memberAddRespDecSt
             iexists _
             iframe Hl
             simp only [optMemberDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
         | some c0 =>
           simp only [optMemberDec]
           ihave ⟨%Hpn, Hm⟩ := memberAddResp_memDecSt_nn _ _ $$ Hm
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_MemberDecode _ c0 s dq body (depth - W64 1)) $$ [$Hm $Hbody]
             as %ok2 ⟨Hbody, %c2, Hm, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [memberAddRespApplyK, hch, Option.getD_some]
           cases hd : memberDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with member := some c2 }
             unfold memberAddRespDecSt
             iexists sv
             iframe Hl
             simp only [optMemberDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold memberAddRespDecSt
             iexists sv
             iframe Hl
             simp only [optMemberDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all))
    | -- `Members`: a new element, decoded from the bytes alone, appended
      (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw3]
       rw [memberAddRespStep_len c 3 (Or.inr (Or.inr rfl))]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold memberAddRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         wp_auto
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
         wp_apply (wp_MemberDecode «$r0_ptr» memberEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
           as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
         rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
         ihave Hb := Hw $$ Hbody
         simp only [memberAddRespApplyK]
         cases hd : memberDecodeInto memberEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           wp_auto
           iapply HΦ
           iframe Hb
           simp only [Option.map_none]
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold memberAddRespDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         | some c3 =>
           rw [hd] at Hok2
           obtain ⟨rfl, rfl⟩ := Hok2
           wp_auto
           icases Hks with ⟨%ps, Hps, Hpscap, Hbig⟩
           wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
           try wp_auto
           iapply HΦ
           iframe Hb
           simp only [Option.map_some]
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold memberAddRespDecSt
           iexists _
           iframe Hl
           iframe Hu Hucap
           isplitl [Hh]
           · iexact Hh
           isplitl [Hm]
           · iexact Hm
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply BigSepL2.bigSepL2_snoc.2
           iframe)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2 ∨ N = 3) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := memberAddRespStep_unknown c N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         wp_auto
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists c
         unfold memberAddRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
         try rw [hN]
         try rw [hT]
         ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
         ihave %Hbl := ownSlice_len _ _ _ $$ Hb
         have hks : sint.nat k = bs.length - r.length := by word
         rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
         icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
         wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
         ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
         · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold memberAddRespDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         try (ipureintro; first | exact Hd | simp_all))

end proof

end EtcdGrove
end Perennial
