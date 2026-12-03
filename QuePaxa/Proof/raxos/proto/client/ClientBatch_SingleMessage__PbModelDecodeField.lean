/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch_SingleMessage__PbModelDecodeField.lean`: split first
on which record it is (the string at its wire type, or another), then step the code (as `KeyValue`'s,
`Proof/go_etcd_io/etcd/api/v3/mvccpb/KeyValue__PbModelDecodeField.lean`): the string's bytes checked for UTF-8
(`ValidUTF8`) and copied into the field (`string(v)`).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.ValidUTF8
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem raxos.proto.client.ClientBatch_SingleMessage.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro p s b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold cbSingleDecSt at Hst
  icases Hst with ⟨%sv, Hl, %Hs, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  (try wp_auto)
  repeat' wp_if_destruct
  · -- the string
      (have hN' : N = 1 := by word
       have hT' : T = 2 := by word
       subst hN' hT'
       rw [cbSingleStep_len s]
       wp_apply wp_ConsumeBytes $$ [$Hb] as %v %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         (try wp_auto)
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists s
         unfold cbSingleDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some q =>
         obtain ⟨body, r⟩ := q
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         (try wp_auto)
         wp_apply wp_ValidUTF8 $$ [$Hbody] as Hbody
         cases hval : models_lab.pbcodec.utf8Valid body
         · wp_auto
           ihave Hb := Hw $$ Hbody
           iapply HΦ
           simp only [cbSingleApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists s
           unfold cbSingleDecSt
           iexists sv
           iframe
           ipureintro; exact Hs
         · wp_auto
           wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
           ihave Hb := Hw $$ Hbody
           (try wp_auto)
           iapply HΦ
           simp only [cbSingleApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold cbSingleDecSt
           iexists _
           iframe Hl
           iframe
           ipureintro; exact ⟨rfl, Hs.2⟩)
  all_goals -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (N = 1 ∧ T = 2) := by
         intro h; obtain ⟨h1, h2⟩ := h; word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := cbSingleStep_unknown s N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         (try wp_auto)
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists s
         unfold cbSingleDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         (try wp_auto)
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
         unfold cbSingleDecSt
         subst N T
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         ipureintro; exact Hs)

end proof

end Perennial
