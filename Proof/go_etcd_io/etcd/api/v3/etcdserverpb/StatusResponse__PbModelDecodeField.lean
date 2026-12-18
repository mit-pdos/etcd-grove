/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/StatusResponse__PbModelDecodeField.lean`: as
`MemberAddResponse`'s for the sub-messages (`Header`, `DowngradeInfo`: the bytes decoded into the sub-message,
allocated empty if nil, by its `PbModelDecode` at `depth - 1`, non-zero: `depth ≥ 2`), as `Member`'s for the value
fields (a string's bytes checked for UTF-8 and copied, an `Errors` element appended, a scalar's or the bool's varint);
any other record skipped and kept.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ValidUTF8
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.ConsumeVarint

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
variable [models_lab.pbcodec.Assumptions]

theorem statusResp_hdrDecSt_nn (p : Loc) (h : HdrC) : hdrDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ hdrDecSt p h := by
  unfold hdrDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem statusResp_dgiDecSt_nn (p : Loc) (m : DowngradeInfoC) :
    downgradeInfoDecSt (GF := GF) p m ⊢ ⌜p ≠ null⌝ ∗ downgradeInfoDecSt p m := by
  unfold downgradeInfoDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_HdrDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_DgiDecode : DowngradeInfo.PbModelDecode.spec (GF := GF) (hG := hG)) :
    StatusResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold statusRespDecSt at Hst
  icases Hst with ⟨%sv, Hl, %Hv, Hh, Hg, HE, HEc, Hu, Hucap⟩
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
  have hw7 : uint.nat (W64 7) = 7 := rfl
  have hw8 : uint.nat (W64 8) = 8 := rfl
  have hw9 : uint.nat (W64 9) = 9 := rfl
  have hw10 : uint.nat (W64 10) = 10 := rfl
  have hw11 : uint.nat (W64 11) = 11 := rfl
  have hw12 : uint.nat (W64 12) = 12 := rfl
  have hw13 : uint.nat (W64 13) = 13 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | -- `Header`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [statusRespStep_len c 1 (by omega)]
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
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
           simp only [statusRespApplyK, hch, Option.getD_none]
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
             unfold statusRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold statusRespDecSt
             iexists _
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         | some c0 =>
           simp only [optHdrDec]
           ihave ⟨%Hpn, Hh⟩ := statusResp_hdrDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_HdrDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [statusRespApplyK, hch, Option.getD_some]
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
             unfold statusRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold statusRespDecSt
             iexists sv
             iframe Hl
             simp only [optHdrDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals]))
    | -- `DowngradeInfo`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 13 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw13]
       rw [statusRespStep_len c 13 (by omega)]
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.downgradeInfo with
         | none =>
           simp only [optDowngradeInfoDec]
           icases Hg with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : downgradeInfoDecSt (GF := GF) «$r0_ptr» downgradeInfoEmpty $$ [«$r0»]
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
           wp_apply (wp_DgiDecode «$r0_ptr» downgradeInfoEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [statusRespApplyK, hch, Option.getD_none]
           cases hd : downgradeInfoDecodeInto downgradeInfoEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with downgradeInfo := some c2 }
             unfold statusRespDecSt
             iexists _
             iframe Hl
             simp only [optDowngradeInfoDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold statusRespDecSt
             iexists _
             iframe Hl
             simp only [optDowngradeInfoDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         | some c0 =>
           simp only [optDowngradeInfoDec]
           ihave ⟨%Hpn, Hg⟩ := statusResp_dgiDecSt_nn _ _ $$ Hg
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_DgiDecode _ c0 s dq body (depth - W64 1)) $$ [$Hg $Hbody]
             as %ok2 ⟨Hbody, %c2, Hg, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [statusRespApplyK, hch, Option.getD_some]
           cases hd : downgradeInfoDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with downgradeInfo := some c2 }
             unfold statusRespDecSt
             iexists sv
             iframe Hl
             simp only [optDowngradeInfoDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals])
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold statusRespDecSt
             iexists sv
             iframe Hl
             simp only [optDowngradeInfoDec]
             iframe
             try (ipureintro; first | exact Hv | simp_all [statusRespVals]))
    | -- `Version`: the bytes, checked for UTF-8, copied into the string
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw2]
       rw [statusRespStep_len c 2 (by omega)]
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         (try wp_auto)
         wp_apply wp_ValidUTF8 $$ [$Hbody] as Hbody
         cases hval : models_lab.pbcodec.utf8Valid body
         · wp_auto
           ihave Hb := Hw $$ Hbody
           iapply HΦ
           simp only [statusRespApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold statusRespDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [statusRespApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold statusRespDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | (simp only [statusRespVals] at Hv ⊢; simp_all) | simp_all [statusRespVals]))
    | -- `StorageVersion`: the bytes, checked for UTF-8, copied into the string
      (have hN' : N = 11 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw11]
       rw [statusRespStep_len c 11 (by omega)]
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         (try wp_auto)
         wp_apply wp_ValidUTF8 $$ [$Hbody] as Hbody
         cases hval : models_lab.pbcodec.utf8Valid body
         · wp_auto
           ihave Hb := Hw $$ Hbody
           iapply HΦ
           simp only [statusRespApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold statusRespDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [statusRespApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold statusRespDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | (simp only [statusRespVals] at Hv ⊢; simp_all) | simp_all [statusRespVals]))
    | -- `Errors`: the bytes, checked for UTF-8, made a string, appended
      (have hN' : N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw8]
       rw [statusRespStep_len c 8 (by omega)]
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         (try wp_auto)
         wp_apply wp_ValidUTF8 $$ [$Hbody] as Hbody
         cases hval : models_lab.pbcodec.utf8Valid body
         · wp_auto
           ihave Hb := Hw $$ Hbody
           iapply HΦ
           simp only [statusRespApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold statusRespDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           wp_apply (wp_slice_literal_nonnull (V := GoString) [body])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$HE $HEc $Hsl] as %ns ⟨HE, HEc, -⟩
           try wp_auto
           iapply HΦ
           simp only [statusRespApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold statusRespDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact Hv | simp_all [statusRespVals]))
    | -- the scalars and `IsLearner`: the varint
      (have hN' : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 9 ∨ N = 10 ∨ N = 12 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hT'
       try simp only [hw0]
       rw [statusRespStep_var c N hN']
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.bind_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         rcases hN' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         all_goals
           try wp_auto
           iapply HΦ
           simp only [Option.bind_some, statusRespApplyK, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold statusRespDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro
                simp only [statusRespVals] at Hv ⊢
                by_cases h : xv = 0
                · have h' : x = W64 0 := hxz.2 h
                  simp_all
                · have h' : ¬ x = W64 0 := fun e => h (hxz.1 e)
                  simp_all))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 1 ∨ N = 2 ∨ N = 8 ∨ N = 11 ∨ N = 13) ∧ T = 2) ∨ ((N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 9 ∨ N = 10 ∨ N = 12) ∧ T = 0)) := by
         intro h
         rcases h with ⟨h1 | h1 | h1 | h1 | h1, h2⟩ | ⟨h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := statusRespStep_unknown c N T bs hnk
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
         unfold statusRespDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals])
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
           try (ipureintro; first | exact Hv | simp_all [statusRespVals])
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold statusRespDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         try (ipureintro; first | exact Hv | simp_all [statusRespVals]))

end proof

end EtcdGrove
end Perennial
