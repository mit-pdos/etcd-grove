/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutResponse__PbModelDecodeField.lean`: a known record's
bytes decoded into the sub-message (allocated empty if nil) by its `PbModelDecode` at `depth - 1`
(failing at depth 0: `d = 0`); any other record skipped and kept, as `PutRequest`'s.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecode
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem hdrDecSt_nn (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem kvDecSt_nn (p : Loc) (k : KvC) : kvDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ kvDecSt p k := by
  unfold kvDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem PutResponse.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_KvDecode : mvccpb.KeyValue.PbModelDecode.spec (GF := GF) (hG := hG)) :
    PutResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  obtain ⟨d, hdd⟩ : ∃ d, uint.nat depth - 1 = d := ⟨_, rfl⟩
  rw [hdd]
  wp_start as ⟨Hst, Hb⟩
  iunfold putRespDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hh, Hk, Hu, Hucap⟩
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
       rw [putRespStepD_len d c 1 (by decide)]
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
         unfold putRespDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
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
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · subst hz
             rw [ite_eq_left_of_eq_true _ _ (eq_true (show depth - W64 1 = W64 0 by word))] at Hok2
             subst Hok2
             rw [putRespApplyKD_zero c 1 (by decide) body]
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with header := some c2 }
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (show depth - W64 1 ≠ W64 0 by intro e; word))] at Hok2
           rw [putRespApplyKD_pos hz]
           simp only [putRespApplyK, hch, Option.getD_none]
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
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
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
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
         | some c0 =>
           simp only [optHdrDec]
           ihave ⟨%Hpn, Hh⟩ := hdrDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_HdrDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · subst hz
             rw [ite_eq_left_of_eq_true _ _ (eq_true (show depth - W64 1 = W64 0 by word))] at Hok2
             subst Hok2
             rw [putRespApplyKD_zero c 1 (by decide) body]
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with header := some c2 }
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (show depth - W64 1 ≠ W64 0 by intro e; word))] at Hok2
           rw [putRespApplyKD_pos hz]
           simp only [putRespApplyK, hch, Option.getD_some]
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
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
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
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe)
    | -- `PrevKv`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw2]
       rw [putRespStepD_len d c 2 (by decide)]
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
         unfold putRespDecSt
         iexists sv
         iframe
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         cases hch : c.prevKv with
         | none =>
           simp only [optKvDec]
           icases Hk with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : kvDecSt (GF := GF) «$r0_ptr» kvEmpty $$ [«$r0»]
           · unfold kvDecSt
             iexists _
             iframe «$r0»
             simp only [kvEmpty]
             isplitr
             · iapply ownSlice_nil
             isplitr
             · iapply ownSlice_nil
             isplitr
             · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
             isplitr
             · iapply ownSlice_nil
             isplitr
             · iapply ownSliceCap_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_KvDecode «$r0_ptr» kvEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · subst hz
             rw [ite_eq_left_of_eq_true _ _ (eq_true (show depth - W64 1 = W64 0 by word))] at Hok2
             subst Hok2
             rw [putRespApplyKD_zero c 2 (by decide) body]
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with prevKv := some c2 }
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optKvDec]
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (show depth - W64 1 ≠ W64 0 by intro e; word))] at Hok2
           rw [putRespApplyKD_pos hz]
           simp only [putRespApplyK, hch, Option.getD_none]
           cases hd : kvDecodeInto kvEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with prevKv := some c2 }
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optKvDec]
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
             unfold putRespDecSt
             iexists _
             iframe Hl
             simp only [optKvDec]
             iframe
         | some c0 =>
           simp only [optKvDec]
           ihave ⟨%Hpn, Hk⟩ := kvDecSt_nn _ _ $$ Hk
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_KvDecode _ c0 s dq body (depth - W64 1)) $$ [$Hk $Hbody]
             as %ok2 ⟨Hbody, %c2, Hk, %Hok2⟩
           ihave Hb := Hw $$ Hbody
           by_cases hz : d = 0
           · subst hz
             rw [ite_eq_left_of_eq_true _ _ (eq_true (show depth - W64 1 = W64 0 by word))] at Hok2
             subst Hok2
             rw [putRespApplyKD_zero c 2 (by decide) body]
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with prevKv := some c2 }
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optKvDec]
             iframe
           rw [ite_eq_right_of_eq_false _ _ (eq_false (show depth - W64 1 ≠ W64 0 by intro e; word))] at Hok2
           rw [putRespApplyKD_pos hz]
           simp only [putRespApplyK, hch, Option.getD_some]
           cases hd : kvDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with prevKv := some c2 }
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optKvDec]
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
             unfold putRespDecSt
             iexists sv
             iframe Hl
             simp only [optKvDec]
             iframe)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := (putRespStepD_other d c N T bs (by omega)).trans (putRespStep_unknown c N T bs hnk)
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
         unfold putRespDecSt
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
         unfold putRespDecSt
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
