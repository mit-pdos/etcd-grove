/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_Proposal__PbModelDecodeField.lean` (`RecorderResponse.Proposal`'s
with `DecideResponse`'s element case): split first on which record it is (`Priority`/`ProposerId`/`ThreadId`, `Ids`,
`ClientBatches` at their wire types, or another), then step the code: a scalar's varint (as `LeaseTimeToLiveResponse`'s
`ID`); a string's bytes checked for UTF-8 (`ValidUTF8`), made a string and appended to `Ids` (as
`LeaseTimeToLiveResponse`'s `Keys`); an element's bytes decoded into a new `ClientBatch{}` at `depth - 1` (its
`PbModelDecode`) and the element appended to `ClientBatches` (as `DecideResponse`'s).
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelDecodeField
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelDecode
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

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_Proposal.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_SlotDecode : QpxProposerMessage_ClientBatch.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold qpPmPropDecSt at Hst
  icases Hst with ⟨%sv, Hl, %Hd, HB1, HB1c, Hks, Hu, Hucap⟩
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
    | -- `ClientBatches`: a new element, decoded from the bytes alone, appended
      (have hN' : N = 5 := by word
       have hT' : T = 2 := by word
       subst hN' hT'
       try simp only [hw5, hw2]
       rw [qpPmPropStep_len c 5 (Or.inr rfl)]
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
         unfold qpPmPropDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         ihave Hcs : qpPmBatchDecSt (GF := GF) «$r0_ptr» qpPmBatchEmpty $$ [«$r0»]
         · unfold qpPmBatchDecSt
           iexists _
           iframe «$r0»
           simp only [qpPmBatchEmpty]
           isplitr
           · ipureintro; exact ⟨rfl, rfl⟩
           isplitr
           · iexists []
             isplitr
             · iapply ownSlice_nil
             isplitr
             · iapply ownSliceCap_nil
             iapply BigSepL2.bigSepL2_nil.2; itrivial
           isplitr
           · iapply ownSlice_nil
           · iapply ownSliceCap_nil
         try wp_auto
         wp_apply (wp_SlotDecode «$r0_ptr» qpPmBatchEmpty s dq body (depth - W64 1) (by word)) $$ [$Hcs $Hbody]
           as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
         ihave Hb := Hw $$ Hbody
         simp only [qpPmPropApplyK]
         cases hd : qpPmBatchDecodeInto qpPmBatchEmpty body with
         | none =>
           rw [hd] at Hok2; subst Hok2
           wp_auto
           iapply HΦ
           iframe Hb
           simp only [Option.map_none]
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold qpPmPropDecSt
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
           unfold qpPmPropDecSt
           iexists _
           iframe Hl HB1 HB1c Hu Hucap
           isplitr
           · ipureintro; exact Hd
           iexists (ps ++ [«$r0_ptr»])
           iframe Hps Hpscap
           iapply BigSepL2.bigSepL2_snoc.2
           iframe)
    | -- `Ids`: the bytes, checked for UTF-8, made a string, appended
      (have hN' : N = 4 := by word
       have hT' : T = 2 := by word
       subst hN' hT'
       try simp only [hw4, hw2]
       rw [qpPmPropStep_len c 4 (Or.inl rfl)]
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
         unfold qpPmPropDecSt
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
           simp only [qpPmPropApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
           iframe Hb
           isplitr
           · ipureintro; first | rfl | trivial
           iexists c
           unfold qpPmPropDecSt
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
           simp only [qpPmPropApplyK, hval, ite_true, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold qpPmPropDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro; first | exact Hd | simp_all))
    | -- `Priority`, `ProposerId` or `ThreadId`: the varint
      (have hN' : N = 1 ∨ N = 2 ∨ N = 3 := by word
       have hT' : T = 0 := by word
       subst hT'
       try simp only [hw0]
       rw [qpPmPropStep_var c N hN']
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
         unfold qpPmPropDecSt
         iexists sv
         iframe
         try (ipureintro; first | exact Hd | simp_all)
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         rcases hN' with rfl | rfl | rfl
         all_goals
           try wp_auto
           iapply HΦ
           simp only [Option.bind_some, qpPmPropApplyK, Option.map_some]
           iframe Hb
           isplitr
           · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
           unfold qpPmPropDecSt
           iexists _
           iframe Hl
           iframe
           try (ipureintro
                first
                  | exact ⟨hxv, Hd.2.1, Hd.2.2⟩
                  | exact ⟨Hd.1, hxv, Hd.2.2⟩
                  | exact ⟨Hd.1, Hd.2.1, hxv⟩
                  | simp_all))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 4 ∨ N = 5) ∧ T = 2) ∨ ((N = 1 ∨ N = 2 ∨ N = 3) ∧ T = 0)) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := qpPmPropStep_unknown c N T bs hnk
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
         unfold qpPmPropDecSt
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
         unfold qpPmPropDecSt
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
