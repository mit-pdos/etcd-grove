/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelDecodeField.lean`: split first on which
record it is (the sender, a message, the id, at their wire types, or another), then step the code: the
sender's varint; a message's bytes decoded into a new message (`ClientBatch_SingleMessage.PbModelDecode` at
`depth - 1`), then appended (as `ConfChangeV2`'s changes, `ConfChangeV2__PbModelDecodeField.lean`); the id's
bytes checked for UTF-8 and copied (as the single message's string).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelDecodeField
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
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

/-- A new empty message being decoded into, from its zero struct. -/
theorem cbSingleDecSt_empty (p : Loc) (v : raxos.proto.client.ClientBatch_SingleMessage)
    (h1 : v.Message' = []) (h2 : v.unknownFields' = slice.nil) (h3 : stateOk (clientMI 2) v.state') :
    (p ↦ v : IProp GF) ⊢ cbSingleDecSt p cbSingleEmpty := by
  iintro Hp
  unfold cbSingleDecSt cbSingleEmpty
  iexists v
  iframe Hp
  rw [h2]
  isplitr
  · ipureintro; exact ⟨h1, h3⟩
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem raxos.proto.client.ClientBatch.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_ValidUTF8 : models_lab.pbcodec.ValidUTF8.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_SDecode : raxos.proto.client.ClientBatch_SingleMessage.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hdepth
  wp_start as ⟨Hst, Hb⟩
  iunfold cbDecSt at Hst
  icases Hst with ⟨%sv, %ps, Hl, %Hs, Hms, Hmscap, Hss, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  have hdn : depth - W64 1 ≠ W64 0 := by intro e; word
  (try wp_auto)
  repeat' wp_if_destruct
  · -- `Sender`: the varint
    (have hN' : N = 1 := by word_core
     have hT' : T = 0 := by word_core
     subst hN' hT'
     rw [cbStep_var c]
     wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
     cases hrv : EtcdGrove.Wire.readVarint bs with
     | none =>
       rw [hrv] at Hr; subst Hr
       (try wp_auto)
       iapply HΦ
       simp only [Option.map_none]
       iframe Hb
       isplitr
       · ipureintro; first | rfl | trivial
       iexists c
       unfold cbDecSt
       iexists sv, ps
       iframe
       ipureintro; exact Hs
     | some q =>
       obtain ⟨xv, r⟩ := q
       rw [hrv] at Hr
       obtain ⟨rfl, hx, hn⟩ := Hr
       have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
       (try wp_auto)
       iapply HΦ
       simp only [Option.map_some]
       iframe Hb
       isplitr
       · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
       unfold cbDecSt
       iexists _, ps
       iframe Hl
       iframe
       ipureintro
       simp only [hxv] at Hs ⊢
       simp_all)
  · -- any other record: skipped, kept in the unknown fields
    (have hnk : ¬ ((N = 1 ∧ T = 0) ∨ ((N = 2 ∨ N = 3) ∧ T = 2)) := by
       intro h
       rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word_core
     wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
     have hU := cbStep_unknown c N T bs hnk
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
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
       have hks : sint.nat k = bs.length - r.length := by word_core
       rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word_core, by word_core, by word_core⟩)]
       icases (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
       wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
       ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
       · iapply (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).2
         iframe
       iapply HΦ
       rw [hU, hsk]
       simp only [Option.map_some]
       iframe Hb
       isplitr
       · ipureintro; simp [hk]
       unfold cbDecSt
       subst N T
       iexists _, ps
       iframe Hl
       rw [hks]
       simp only
       iframe
       ipureintro; exact Hs)
  · -- `Messages`: a new message decoded from the bytes, appended
    (have hN' : N = 2 := by word_core
     have hT' : T = 2 := by word_core
     subst hN' hT'
     rw [cbStep_len c 2 (by decide)]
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
       iframe
       ipureintro; exact Hs
     | some q =>
       obtain ⟨body, r⟩ := q
       simp only [hrl]
       icases Hr with ⟨%Hok, Hbody, Hw⟩
       obtain ⟨rfl, hn⟩ := Hok
       (try wp_auto)
       ihave He := cbSingleDecSt_empty (GF := GF) «$r0_ptr» _ rfl rfl (stateOk_zero _) $$ «$r0»
       wp_apply (wp_SDecode «$r0_ptr» cbSingleEmpty v dq body (depth - W64 1)) $$ [$He $Hbody]
         as %ok2 ⟨Hbody, %s2, He, %Hok2⟩
       rw [ite_eq_right_of_eq_false _ _ (eq_false hdn)] at Hok2
       ihave Hb := Hw $$ Hbody
       simp only [cbApplyK]
       cases hd : cbSingleDecodeInto cbSingleEmpty body with
       | none =>
         rw [hd] at Hok2; subst Hok2
         (try wp_auto)
         iapply HΦ
         iframe Hb
         simp only [Option.map_none]
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cbDecSt
         iexists sv, ps
         iframe
         ipureintro; exact Hs
       | some s3 =>
         rw [hd] at Hok2
         obtain ⟨rfl, rfl⟩ := Hok2
         (try wp_auto)
         wp_apply wp_slice_literal (V := Loc) [«$r0_ptr»]
         isplitr
         · ipureintro; rfl
         iintro %sl1 ⟨Hsl1, -⟩
         wp_apply wp_slice_append $$ [$Hms $Hmscap $Hsl1] as %sl' ⟨Hms, Hmscap, -⟩
         (try wp_auto)
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold cbDecSt
         iexists _, ps ++ [«$r0_ptr»]
         iframe Hl
         iframe
         isplitr
         · ipureintro; exact Hs
         first
           | (iapply BigSepL2.bigSepL2_nil.2; itrivial)
           | (iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ s p => cbSingleDecSt (GF := GF) p s)).2
              iframe))
  · -- any other record: skipped, kept in the unknown fields
    (have hnk : ¬ ((N = 1 ∧ T = 0) ∨ ((N = 2 ∨ N = 3) ∧ T = 2)) := by
       intro h
       rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word_core
     wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
     have hU := cbStep_unknown c N T bs hnk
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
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
       have hks : sint.nat k = bs.length - r.length := by word_core
       rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word_core, by word_core, by word_core⟩)]
       icases (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
       wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
       ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
       · iapply (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).2
         iframe
       iapply HΦ
       rw [hU, hsk]
       simp only [Option.map_some]
       iframe Hb
       isplitr
       · ipureintro; simp [hk]
       unfold cbDecSt
       subst N T
       iexists _, ps
       iframe Hl
       rw [hks]
       simp only
       iframe
       ipureintro; exact Hs)
  · -- `Id`: the string
    (have hN' : N = 3 := by word_core
     have hT' : T = 2 := by word_core
     subst hN' hT'
     rw [cbStep_len c 3 (by decide)]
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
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
       · (try wp_auto)
         ihave Hb := Hw $$ Hbody
         iapply HΦ
         simp only [cbApplyK, hval, Bool.false_eq_true, ite_false, Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold cbDecSt
         iexists sv, ps
         iframe
         ipureintro; exact Hs
       · (try wp_auto)
         wp_apply wp_bytes_to_string $$ [$Hbody] as Hbody
         ihave Hb := Hw $$ Hbody
         (try wp_auto)
         iapply HΦ
         simp only [cbApplyK, hval, ite_true, Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold cbDecSt
         iexists _, ps
         iframe Hl
         iframe
         ipureintro; exact ⟨Hs.1, rfl, Hs.2.2⟩)
  · -- any other record: skipped, kept in the unknown fields
    (have hnk : ¬ ((N = 1 ∧ T = 0) ∨ ((N = 2 ∨ N = 3) ∧ T = 2)) := by
       intro h
       rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word_core
     wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
     have hU := cbStep_unknown c N T bs hnk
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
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
       have hks : sint.nat k = bs.length - r.length := by word_core
       rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word_core, by word_core, by word_core⟩)]
       icases (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
       wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
       ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
       · iapply (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).2
         iframe
       iapply HΦ
       rw [hU, hsk]
       simp only [Option.map_some]
       iframe Hb
       isplitr
       · ipureintro; simp [hk]
       unfold cbDecSt
       subst N T
       iexists _, ps
       iframe Hl
       rw [hks]
       simp only
       iframe
       ipureintro; exact Hs)
  · -- any other record: skipped, kept in the unknown fields
    (have hnk : ¬ ((N = 1 ∧ T = 0) ∨ ((N = 2 ∨ N = 3) ∧ T = 2)) := by
       intro h
       rcases h with ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> word_core
     wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
     have hU := cbStep_unknown c N T bs hnk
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
       iexists c
       unfold cbDecSt
       iexists sv, ps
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
       have hks : sint.nat k = bs.length - r.length := by word_core
       rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word_core, by word_core, by word_core⟩)]
       icases (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
       wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
       ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
       · iapply (ownSlice_split_all k b dq bs ⟨by word_core, by word_core⟩).2
         iframe
       iapply HΦ
       rw [hU, hsk]
       simp only [Option.map_some]
       iframe Hb
       isplitr
       · ipureintro; simp [hk]
       unfold cbDecSt
       subst N T
       iexists _, ps
       iframe Hl
       rw [hks]
       simp only
       iframe
       ipureintro; exact Hs)

end proof

end Perennial
