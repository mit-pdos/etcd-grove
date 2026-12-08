/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Member__PbModelDecodeField.lean`: split first on
which record it is (`ID`, `Name`, `PeerURLs`, `ClientURLs`, `IsLearner` at their wire types, or another), then step
the code: a scalar's varint (as `LeaseTimeToLiveResponse`'s `ID`; `IsLearner` its comparison with `0`, as
`AuthStatusResponse`'s `Enabled`); the string's bytes checked for UTF-8 (`ValidUTF8`) and made the `Name` (as
`AuthRoleAddRequest`'s); an element's bytes checked for UTF-8, made a string and appended to its slice (as
`LeaseTimeToLiveResponse`'s `Keys`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ValidUTF8
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.ConsumeVarint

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

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Member.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG)) :
    Member.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold memberDecSt at Hst
  icases Hst with ⟨%sv, Hl, %Hd, HB1, HB1c, HB2, HB2c, Hu, Hucap⟩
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
      (have hN' : N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2]
       rw [memberStep_len c 2 (by omega)]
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
         unfold memberDecSt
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
           simp only [memberApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold memberDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [memberApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold memberDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact ⟨Hd.1, rfl, Hd.2.2⟩ | simp_all))
    | -- `PeerURLs`: the bytes, checked for UTF-8, made a string, appended
      (have hN' : N = 3 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw3]
       rw [memberStep_len c 3 (by omega)]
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
         unfold memberDecSt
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
           simp only [memberApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold memberDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           wp_apply (wp_slice_literal_nonnull (V := GoString) [body])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$HB1 $HB1c $Hsl] as %ns ⟨HB1, HB1c, -⟩
           try wp_auto
           iapply HΦ
           simp only [memberApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold memberDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact Hd | simp_all))
    | -- `ClientURLs`: the bytes, checked for UTF-8, made a string, appended
      (have hN' : N = 4 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hN' hT'
       try simp only [hw2, hw4]
       rw [memberStep_len c 4 (by omega)]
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
         unfold memberDecSt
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
           simp only [memberApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold memberDecSt
           iexists sv
           iframe
           try (ipureintro; first | exact Hd | simp_all)
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           wp_apply (wp_slice_literal_nonnull (V := GoString) [body])
           isplitr
           · ipureintro; rfl
           iintro %pl %Hpl ⟨Hsl, Hslc⟩
           wp_auto
           wp_apply wp_slice_append $$ [$HB2 $HB2c $Hsl] as %ns ⟨HB2, HB2c, -⟩
           try wp_auto
           iapply HΦ
           simp only [memberApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold memberDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact Hd | simp_all))
    | -- `ID` or `IsLearner`: the varint
      (have hN' : N = 1 ∨ N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hT; omega
       subst hT'
       try simp only [hw0]
       rw [memberStep_var c N hN']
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
         unfold memberDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         rcases hN' with rfl | rfl
         all_goals
           try wp_auto
           iapply HΦ
           simp only [Option.bind_some, memberApplyK, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold memberDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro
                first
                  | exact ⟨hxv, Hd.2.1, Hd.2.2⟩
                  | (refine ⟨Hd.1, Hd.2.1, ?_⟩
                     simp only []
                     by_cases h : xv = 0
                     · have h' : x = W64 0 := hxz.2 h
                       simp [h, h']
                     · have h' : ¬ x = W64 0 := fun e => h (hxz.1 e)
                       simp [h, h'])
                  | exact ⟨hxv, Hd.2⟩
                  | exact ⟨Hd.1, hxv⟩
                  | simp_all))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 2 ∨ N = 3 ∨ N = 4) ∧ T = 2) ∨ ((N = 1 ∨ N = 5) ∧ T = 0)) := by
         intro h
         rcases h with ⟨h1 | h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := memberStep_unknown c N T bs hnk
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
         unfold memberDecSt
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
         unfold memberDecSt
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
