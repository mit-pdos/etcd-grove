/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Role__PbModelDecodeField.lean`: `Name`'s bytes copied, as
`Permission`'s byte fields; a `KeyPermission` record's decoded into a new permission by its `PbModelDecode` at
`depth - 1` (non-zero: `depth ≥ 2`) and appended, as `AuthRoleGetResponse`'s; any other record skipped and kept.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelDecodeField
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytesOrNil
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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Role.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytesOrNil : models_lab.pbcodec.CopyBytesOrNil.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_PermissionDecode : Permission.PbModelDecode.spec (GF := GF) (hG := hG)) :
    Role.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold authRoleDecSt at Hst
  icases Hst with ⟨%sv, Hl, HN, Hks, %Hd, Hu, Hucap⟩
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
    | -- `Name`: the bytes, copied (nil if empty)
      (have hN' : N = 1 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       rw [authRoleStep_len c 1 (Or.inl rfl)]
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
         unfold authRoleDecSt
         iexists sv
         iframe
         ipureintro; exact Hd
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         wp_apply wp_CopyBytesOrNil $$ [$Hbody] as %s2 ⟨Hs2, Hbody, -⟩
         ihave Hb := Hw $$ Hbody
         try wp_auto
         iapply HΦ
         simp only [authRoleApplyK, Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold authRoleDecSt
         iexists _
         iframe Hl
         iframe
         ipureintro; exact Hd)
    | -- `KeyPermission`: a new element, decoded from the bytes alone, appended
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2]
       rw [authRoleStep_len c 2 (Or.inr rfl)]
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
         unfold authRoleDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hd)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         wp_auto
         ihave Hcs : permDecSt (GF := GF) «$r0_ptr» permEmpty $$ [«$r0»]
         · unfold permDecSt
           iexists _
           iframe «$r0»
           simp only [permEmpty]
           isplitr
           · iapply ownSlice_nil
           isplitr
           · iapply ownSlice_nil
           isplitr
           · ipureintro; exact ⟨rfl, fun _ => rfl⟩
           isplitr
           · iapply ownSlice_nil
           · iapply ownSliceCap_nil
         try wp_auto
         wp_apply (wp_PermissionDecode «$r0_ptr» permEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
           as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
         rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
         ihave Hb := Hw $$ Hbody
         simp only [authRoleApplyK]
         cases hd : permDecodeInto permEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           wp_auto
           iapply HΦ
           iframe Hb
           simp only [Option.map_none]
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold authRoleDecSt
           iexists sv
           iframe
           try (ipureintro; exact Hd)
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
           unfold authRoleDecSt
           iexists _
           iframe Hl
           iframe Hu Hucap
           isplitl [HN]
           · iexact HN
           isplitl
           rotate_left
           · ipureintro; exact Hd
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply BigSepL2.bigSepL2_snoc.2
           iframe)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ ((N = 1 ∨ N = 2) ∧ T = 2) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := authRoleStep_unknown c N T bs hnk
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
         unfold authRoleDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hd)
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
           try (ipureintro; exact Hd)
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold authRoleDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         ipureintro; intro h; exact absurd h (ufApp_ne_nil _ _ _ _))

end proof

end EtcdGrove
end Perennial
