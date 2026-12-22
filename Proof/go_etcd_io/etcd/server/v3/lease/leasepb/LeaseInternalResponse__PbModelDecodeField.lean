/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/LeaseInternalResponse__PbModelDecodeField.lean`: a known record's
bytes decoded into the sub-message (allocated empty if nil) by its `PbModelDecode` at `depth - 1`
(non-zero: `depth ≥ 2`); any other record skipped and kept, as `PutRequest`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem leaseIntResp_hdrDecSt_nn (p : Loc) (h : LeaseTTLRespC) : leaseTTLRespDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ leaseTTLRespDecSt p h := by
  unfold leaseTTLRespDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseInternalResponse.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : LeaseTimeToLiveResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    LeaseInternalResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold leaseIntRespDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hh, Hu, Hucap⟩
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
    | -- `LeaseTimeToLiveResponse`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [leaseIntRespStep_len c 1 (by decide)]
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
         unfold leaseIntRespDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : 2 ≤ uint.nat (depth - W64 1) := by word
         cases hch : c.ttlResp with
         | none =>
           simp only [optTtlRespDec]
           icases Hh with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : leaseTTLRespDecSt (GF := GF) «$r0_ptr» leaseTTLRespEmpty $$ [«$r0»]
           · unfold leaseTTLRespDecSt
             iexists _
             iframe «$r0»
             simp only [leaseTTLRespEmpty, optHdrDec]
             isplitr
             · ipureintro; rfl
             isplitr
             · ipureintro; exact ⟨rfl, rfl, rfl⟩
             isplitr
             · iexists []
               isplitr
               · iapply ownSlice_nil
               isplitr
               · iapply ownSliceCap_nil
               unfold keysOwn
               iapply BigSepL2.bigSepL2_nil.2; itrivial
             isplitr
             · iapply ownSlice_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_HdrDecode «$r0_ptr» leaseTTLRespEmpty s dq body (depth - W64 1) hdn) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [leaseIntRespApplyK, hch, Option.getD_none]
           cases hd : leaseTTLRespDecodeInto leaseTTLRespEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with ttlResp := some c2 }
             unfold leaseIntRespDecSt
             iexists _
             iframe Hl
             simp only [optTtlRespDec]
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold leaseIntRespDecSt
             iexists _
             iframe Hl
             simp only [optTtlRespDec]
             iframe
         | some c0 =>
           simp only [optTtlRespDec]
           ihave ⟨%Hpn, Hh⟩ := leaseIntResp_hdrDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_HdrDecode _ c0 s dq body (depth - W64 1) hdn) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           simp only [leaseIntRespApplyK, hch, Option.getD_some]
           cases hd : leaseTTLRespDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with ttlResp := some c2 }
             unfold leaseIntRespDecSt
             iexists sv
             iframe Hl
             simp only [optTtlRespDec]
             iframe
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold leaseIntRespDecSt
             iexists sv
             iframe Hl
             simp only [optTtlRespDec]
             iframe)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (N = 1 ∧ T = 2) := by
         intro h
         rcases h with ⟨h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := leaseIntRespStep_unknown c N T bs hnk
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
         unfold leaseIntRespDecSt
         iexists sv
         iframe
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
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold leaseIntRespDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe)

end proof

end EtcdGrove
end Perennial
