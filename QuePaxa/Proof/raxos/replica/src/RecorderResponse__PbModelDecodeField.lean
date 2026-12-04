/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelDecodeField.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s, `S` in place of the enum, the flag added): a known record's
value written (`S` the varint, the flag its non-zeroness), or its bytes decoded into the sub-message (allocated empty if nil) by its `PbModelDecode` at `depth - 1`
(non-zero: `depth ≥ 2`); any other record skipped and kept, as `PutRequest`'s.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelDecodeField
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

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

theorem qpRrPropDecSt_nn (p : Loc) (k : QpRrPropC) : qpRrPropDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ qpRrPropDecSt p k := by
  unfold qpRrPropDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_PropDecode : QpxRecorderResponse_Proposal.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold qpRrDecSt at Hst
  icases Hst with ⟨%sv, Hl, %Hty, Hh, Hk, Hu, Hucap⟩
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
    | -- `S`: the varint
      (have hN' : N = 1 := by word
       have hT' : T = 0 := by word
       subst hN' hT'
       try simp only [hw1, hw0]
       rw [qpRrStep_var1 c]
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
         unfold qpRrDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hty)
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold qpRrDecSt
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | exact ⟨hxv, Hty.2⟩
                | simp_all))
    | -- `F`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 2 := by word
       have hT' : T = 2 := by word
       subst hN' hT'
       try simp only [hw2]
       rw [qpRrStep_len c 2 (by decide)]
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
         unfold qpRrDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hty)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.f with
         | none =>
           simp only [optQpRrPropDec]
           icases Hh with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : qpRrPropDecSt (GF := GF) «$r0_ptr» qpRrPropEmpty $$ [«$r0»]
           · unfold qpRrPropDecSt
             iexists _
             iframe «$r0»
             simp only [qpRrPropEmpty]
             isplitr
             · ipureintro; exact ⟨rfl, rfl, rfl⟩
             isplitr
             · iapply ownSlice_nil
             isplitr
             · iapply ownSliceCap_nil
             isplitr
             · iapply ownSlice_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_PropDecode «$r0_ptr» qpRrPropEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [qpRrApplyK, hch, Option.getD_none]
           cases hd : qpRrPropDecodeInto qpRrPropEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with f := some c2 }
             unfold qpRrDecSt
             iexists _
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold qpRrDecSt
             iexists _
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
         | some c0 =>
           simp only [optQpRrPropDec]
           ihave ⟨%Hpn, Hh⟩ := qpRrPropDecSt_nn _ _ $$ Hh
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_PropDecode _ c0 s dq body (depth - W64 1)) $$ [$Hh $Hbody]
             as %ok2 ⟨Hbody, %c2, Hh, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [qpRrApplyK, hch, Option.getD_some]
           cases hd : qpRrPropDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with f := some c2 }
             unfold qpRrDecSt
             iexists sv
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold qpRrDecSt
             iexists sv
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty))
    | -- `M`: the bytes decoded into the sub-message (allocated empty if nil)
      (have hN' : N = 3 := by word
       have hT' : T = 2 := by word
       subst hN' hT'
       try simp only [hw3, hw2]
       rw [qpRrStep_len c 3 (by decide)]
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
         unfold qpRrDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hty)
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
         cases hch : c.m with
         | none =>
           simp only [optQpRrPropDec]
           icases Hk with %Hpn
           wp_auto
           rw [Hpn]
           wp_auto
           ihave Hcs : qpRrPropDecSt (GF := GF) «$r0_ptr» qpRrPropEmpty $$ [«$r0»]
           · unfold qpRrPropDecSt
             iexists _
             iframe «$r0»
             simp only [qpRrPropEmpty]
             isplitr
             · ipureintro; exact ⟨rfl, rfl, rfl⟩
             isplitr
             · iapply ownSlice_nil
             isplitr
             · iapply ownSliceCap_nil
             isplitr
             · iapply ownSlice_nil
             · iapply ownSliceCap_nil
           try wp_auto
           wp_apply (wp_PropDecode «$r0_ptr» qpRrPropEmpty s dq body (depth - W64 1)) $$ [$Hcs $Hbody]
             as %ok2 ⟨Hbody, %c2, Hcs, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [qpRrApplyK, hch, Option.getD_none]
           cases hd : qpRrPropDecodeInto qpRrPropEmpty body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with m := some c2 }
             unfold qpRrDecSt
             iexists _
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold qpRrDecSt
             iexists _
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
         | some c0 =>
           simp only [optQpRrPropDec]
           ihave ⟨%Hpn, Hk⟩ := qpRrPropDecSt_nn _ _ $$ Hk
           wp_auto
           simp only [decide_eq_false Hpn]
           wp_auto
           wp_apply (wp_PropDecode _ c0 s dq body (depth - W64 1)) $$ [$Hk $Hbody]
             as %ok2 ⟨Hbody, %c2, Hk, %Hok2⟩
           rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
           ihave Hb := Hw $$ Hbody
           simp only [qpRrApplyK, hch, Option.getD_some]
           cases hd : qpRrPropDecodeInto c0 body with
           | none =>
             rw [hd] at Hok2; subst Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_none]
             isplitr
             · ipureintro; first | rfl | trivial
             iexists { c with m := some c2 }
             unfold qpRrDecSt
             iexists sv
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty)
           | some c3 =>
             rw [hd] at Hok2
             obtain ⟨rfl, rfl⟩ := Hok2
             wp_auto
             iapply HΦ
             iframe Hb
             simp only [Option.map_some]
             isplitr
             · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
             unfold qpRrDecSt
             iexists sv
             iframe Hl
             simp only [optQpRrPropDec]
             iframe
             try (ipureintro; exact Hty))
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 1 ∨ N = 4) ∧ T = 0) ∨ ((N = 2 ∨ N = 3) ∧ T = 2)) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := qpRrStep_unknown c N T bs hnk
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
         unfold qpRrDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hty)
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
         unfold qpRrDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         try (ipureintro; exact Hty))

    | -- `ClientBatchesNotFound`: the varint's non-zeroness
      (have hN' : N = 4 := by word
       have hT' : T = 0 := by word
       subst hN' hT'
       try simp only [hw4, hw0]
       rw [qpRrStep_var4 c]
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
         unfold qpRrDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hty)
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : (decide (x ≠ W64 0)) = decide (xv ≠ 0) := by
           rw [← hx]; simp only [ne_eq, decide_eq_decide]; exact not_congr (uint_nat_eq_zero x).symm
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold qpRrDecSt
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | exact ⟨Hty.1, hxv⟩
                | (refine ⟨Hty.1, ?_⟩; rw [← hxv]; simp)
                | simp_all))

end proof

end EtcdGrove
end Perennial
