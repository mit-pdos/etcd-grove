/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelDecodeField.lean` (as
`LeaseGrantResponse`'s): `Name`'s, `Password`'s and `HashedPassword`'s bytes checked for UTF-8 (`ValidUTF8`) and
copied into the string (`string(v)`); `Options`'s bytes decoded into the sub-message (allocated empty if nil) by
its `PbModelDecode` at `depth - 1` (non-zero: `depth ≥ 2`); any other record skipped and kept.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ValidUTF8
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

theorem authUserAddReq_uaoDecSt_nn (p : Loc) (h : UserAddOptsC) :
    userAddOptsDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ userAddOptsDecSt p h := by
  unfold userAddOptsDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_UaoDecode : UserAddOptions.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold authUserAddReqDecSt at Hst
  icases Hst with ⟨%sv, Hl, Hh, %Hd, Hu, Hucap⟩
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
    | -- `Name`: the bytes, checked for UTF-8, copied into the string
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw1, hw2]
       rw [authUserAddReqStep_len c 1 (by omega)]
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
         unfold authUserAddReqDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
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
           simp only [authUserAddReqApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold authUserAddReqDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [authUserAddReqApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold authUserAddReqDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact ⟨rfl, Hd.2.1, Hd.2.2⟩ | simp_all))
    | -- `Password`: the bytes, checked for UTF-8, copied into the string
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw2]
       rw [authUserAddReqStep_len c 2 (by omega)]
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
         unfold authUserAddReqDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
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
           simp only [authUserAddReqApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold authUserAddReqDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [authUserAddReqApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold authUserAddReqDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact ⟨Hd.1, rfl, Hd.2.2⟩ | simp_all))
    | -- `HashedPassword`: the bytes, checked for UTF-8, copied into the string
      (have hN' : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw4, hw2]
       rw [authUserAddReqStep_len c 4 (by omega)]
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
         unfold authUserAddReqDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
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
           simp only [authUserAddReqApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold authUserAddReqDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [authUserAddReqApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold authUserAddReqDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact ⟨Hd.1, Hd.2.1, rfl⟩ | simp_all))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := authUserAddReqStep_unknown c N T bs hnk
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
         unfold authUserAddReqDecSt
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
         unfold authUserAddReqDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         try (ipureintro; first | exact Hd | simp_all))
    | -- `Options`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [authUserAddReqStep_len c 3 (Or.inr (Or.inr (Or.inl rfl)))]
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
         unfold authUserAddReqDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.options with
         | none =>
           simp only [optUaoDec]
           icases Hh with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : userAddOptsDecSt (GF := GF) «$r0_ptr» userAddOptsEmpty $$ [«$r0»]
           · unfold userAddOptsDecSt
             iexists _
             iframe «$r0»
             simp only [userAddOptsEmpty]
             isplitr
             · ipureintro; rfl
             isplitr
             · iapply ownSlice_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_UaoDecode «$r0_ptr» userAddOptsEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [authUserAddReqApplyK, hch, Option.getD_none]
           cases hd : userAddOptsDecodeInto userAddOptsEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with options := some c2 }
             unfold authUserAddReqDecSt
             iexists _
             iframe Hl
             simp only [optUaoDec]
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
             unfold authUserAddReqDecSt
             iexists _
             iframe Hl
             simp only [optUaoDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all)
         | some c0 =>
           simp only [optUaoDec]
           ihave ⟨%Hpn, Hh⟩ := authUserAddReq_uaoDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_UaoDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [authUserAddReqApplyK, hch, Option.getD_some]
           cases hd : userAddOptsDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with options := some c2 }
             unfold authUserAddReqDecSt
             iexists sv
             iframe Hl
             simp only [optUaoDec]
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
             unfold authUserAddReqDecSt
             iexists sv
             iframe Hl
             simp only [optUaoDec]
             iframe
             try (ipureintro; first | exact Hd | simp_all))

end proof

end EtcdGrove
end Perennial
