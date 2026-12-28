/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__PbModelDecodeField.lean`: split first on which record it is (a known
field at its wire type, or another), then step the code.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytesOrNil
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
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

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeRequest.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytesOrNil : models_lab.pbcodec.CopyBytesOrNil.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    RangeRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold rangeReqDecSt at Hst
  icases Hst with ⟨%sv, Hl, HB1, HB2, %Hs, Hu, Hucap⟩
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
    | -- a `bytes` field: the bytes, copied (nil if empty)
      (have hN' : N = 1 ∨ N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hT'
       rw [rangeReqStep_len c N hN']
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold rangeReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         wp_apply wp_CopyBytesOrNil $$ [$Hbody] as %s2 ⟨Hs2, Hbody, %Hnil2, -⟩
         ihave Hs2 := bytesNilOwn_intro (GF := GF) _ _ Hnil2 $$ Hs2
         ihave Hb := Hw $$ Hbody
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold rangeReqDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, rangeReqApplyK]
         iexists _
         iframe Hl
         iframe
         ipureintro; exact Hs)
    | -- a varint field
      (have hN' : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13] at hT; omega
       subst hT'
       rw [rangeReqStep_var c N hN']
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold rangeReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
           rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold rangeReqDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, rangeReqApplyK]
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | exact hxv
                | (simp only [hxv, hxv32] at Hs ⊢
                   simp_all)))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 1 ∨ N = 2) ∧ T = 2) ∨ ((N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13) ∧ T = 0)) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := rangeReqStep_unknown c N T bs hnk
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
         unfold rangeReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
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
         unfold rangeReqDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         ipureintro; exact Hs)

end proof

end EtcdGrove
end Perennial
