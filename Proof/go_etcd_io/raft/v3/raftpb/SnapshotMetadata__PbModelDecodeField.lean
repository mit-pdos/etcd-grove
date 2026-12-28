/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelDecodeField.lean`: each known field
(`pbcodec.ConsumeBytes`, the conf state allocated if nil
(`&ConfState{}`, `csDecSt_zero`), then `ConfState.PbModelDecode` at `depth - 1` merging into it (its
spec's bound from `smLen`); `Index`, `Term`: `pbcodec.ConsumeVarint`, the cell allocated if nil, then
written), else `pbcodec.SkipField` and the tag (`pbcodec.AppendTag`) and the value's bytes appended to
the unknown fields (`smDecStep`); as `raftpb.ConfChangeV2`'s.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelDecode
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7.9% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

-- The unknown-field block is the same text in the branches that reach it, each of which refutes the
-- known cases with a different alternative of its `first`; the others are never run there.
set_option linter.unreachableTactic false in
theorem raftpb.SnapshotMetadata.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_csDecode : raftpb.ConfState.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.SnapshotMetadata.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hlen
  wp_start as ⟨Hst, Hb⟩
  iunfold smDecSt at Hst
  icases Hst with ⟨%v, Hl, Hcs, Hi, Ht, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `ConfState`
      rw [← hN, ← hT]
      wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
      rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl, smDecStep_confState]
      cases hrl : EtcdGrove.Wire.readLen bs with
      | none =>
        simp only [Option.bind_none]
        icases HR with ⟨%Hok, Hb⟩
        subst Hok
        wp_auto
        iapply HΦ
        iframe Hb
        isplitr
        · ipureintro; trivial
        iexists c
        unfold smDecSt
        iexists v
        iframe
      | some q =>
        obtain ⟨body, r⟩ := q
        simp only [Option.bind_some]
        icases HR with ⟨%Hok, Hs, Hw⟩
        obtain ⟨rfl, hk⟩ := Hok
        have hbl := readLen_body_len hrl
        wp_auto
        cases hcs : c.confState with
        | none =>
          simp only [Option.getD_none]
          have hbound : csLen csEmpty + body.length < 2 ^ 63 := by
            have := hlen
            unfold smLen at this
            rw [hcs] at this
            simp only [Option.map_none, Option.getD_none] at this
            simp only [csLen, csEmpty, List.length_nil]
            omega
          iunfold csDecOpt at Hcs
          icases Hcs with %Hnull
          wp_if_destruct
          · ihave He := csDecSt_zero «$r0_ptr» $$ «$r0»
            wp_apply (wp_csDecode «$r0_ptr» csEmpty sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
            ihave Hb := Hw $$ Hs
            by_cases hd0 : depth - W64 1 = W64 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
              subst Hok2
              wp_auto
              iapply HΦ
              rw [hd0]
              simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
              iframe Hb
              isplitr
              · ipureintro; trivial
              iexists { c with confState := some cs' }
              unfold smDecSt
              iexists _
              iframe Hl
              simp only [csDecOpt]
              iframe
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
              have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
              simp only [hd0', ite_false]

              cases hcd : csDecodeInto csEmpty body with
              | none =>
                rw [hcd] at Hok2; subst Hok2
                wp_auto
                iapply HΦ
                simp only [Option.map_none]
                iframe Hb
                isplitr
                · ipureintro; trivial
                iexists { c with confState := some cs' }
                unfold smDecSt
                iexists _
                iframe Hl
                simp only [csDecOpt]
                iframe
              | some cs'' =>
                rw [hcd] at Hok2
                obtain ⟨rfl, rfl⟩ := Hok2
                wp_auto
                iapply HΦ
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold smDecSt
                iexists _
                iframe Hl
                simp only [csDecOpt]
                iframe
          · exfalso; exact Hif Hnull
        | some cs0 =>
          simp only [Option.getD_some]
          have hbound : csLen cs0 + body.length < 2 ^ 63 := by
            have := hlen
            unfold smLen at this
            rw [hcs] at this
            simp only [Option.map_some, Option.getD_some] at this
            omega
          iunfold csDecOpt at Hcs
          icases csDecSt_ne _ _ $$ Hcs with ⟨%Hnn, He⟩
          wp_if_destruct
          · exfalso; exact Hnn Hif
          · wp_apply (wp_csDecode _ cs0 sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
            ihave Hb := Hw $$ Hs
            by_cases hd0 : depth - W64 1 = W64 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
              subst Hok2
              wp_auto
              iapply HΦ
              rw [hd0]
              simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
              iframe Hb
              isplitr
              · ipureintro; trivial
              iexists { c with confState := some cs' }
              unfold smDecSt
              iexists _
              iframe Hl
              simp only [csDecOpt]
              iframe
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
              have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
              simp only [hd0', ite_false]

              cases hcd : csDecodeInto cs0 body with
              | none =>
                rw [hcd] at Hok2; subst Hok2
                wp_auto
                iapply HΦ
                simp only [Option.map_none]
                iframe Hb
                isplitr
                · ipureintro; trivial
                iexists { c with confState := some cs' }
                unfold smDecSt
                iexists _
                iframe Hl
                simp only [csDecOpt]
                iframe
              | some cs'' =>
                rw [hcd] at Hok2
                obtain ⟨rfl, rfl⟩ := Hok2
                wp_auto
                iapply HΦ
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold smDecSt
                iexists _
                iframe Hl
                simp only [csDecOpt]
                iframe
    · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by word)
          | exact ‹¬num = W64 2› (by word)
          | exact ‹¬num = W64 3› (by word)
          | exact ‹¬typ = W64 0› (by word)
          | exact ‹¬typ = W64 2› (by word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := smDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
        unfold smDecSt
        iexists v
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
        unfold smDecSt
        iexists _
        iframe Hl
        simp at hN; rw [← hN, hks]
        simp only
        iframe
  · wp_if_destruct
    · wp_if_destruct
      · -- `Index`
        rw [← hN, ← hT]
        wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
        cases hrv : EtcdGrove.Wire.readVarint bs with
        | none =>
          rw [hrv] at Hr; subst Hr
          wp_auto
          iapply HΦ
          rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_index, hrv]
          simp only [Option.map_none]
          iframe Hb
          isplitr
          · ipureintro; trivial
          iexists c
          unfold smDecSt
          iexists v
          iframe
        | some p =>
          obtain ⟨xv, r⟩ := p
          rw [hrv] at Hr
          obtain ⟨rfl, hx, hk⟩ := Hr
          wp_auto
          have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
          cases hct : c.index with
          | none =>
            iunfold PbDec.cellOwn at Hi
            icases Hi with %Hnull
            wp_if_destruct
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_index, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              unfold smDecSt
              iexists _
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
            · exfalso; exact Hif Hnull
          | some t =>
            iunfold PbDec.cellOwn at Hi
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hi
            wp_if_destruct
            · exfalso; exact Hnn Hif
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_index, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              unfold smDecSt
              iexists _
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
      · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬num = W64 3› (by word)
            | exact ‹¬typ = W64 0› (by word)
            | exact ‹¬typ = W64 2› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := smDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
          unfold smDecSt
          iexists v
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
          unfold smDecSt
          iexists _
          iframe Hl
          simp at hN; rw [← hN, hks]
          simp only
          iframe
    · wp_if_destruct
      · wp_if_destruct
        · -- `Term`
          rw [← hN, ← hT]
          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
          cases hrv : EtcdGrove.Wire.readVarint bs with
          | none =>
            rw [hrv] at Hr; subst Hr
            wp_auto
            iapply HΦ
            rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_term, hrv]
            simp only [Option.map_none]
            iframe Hb
            isplitr
            · ipureintro; trivial
            iexists c
            unfold smDecSt
            iexists v
            iframe
          | some p =>
            obtain ⟨xv, r⟩ := p
            rw [hrv] at Hr
            obtain ⟨rfl, hx, hk⟩ := Hr
            wp_auto
            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
            cases hct : c.term with
            | none =>
              iunfold PbDec.cellOwn at Ht
              icases Ht with %Hnull
              wp_if_destruct
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_term, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold smDecSt
                iexists _
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
              · exfalso; exact Hif Hnull
            | some t =>
              iunfold PbDec.cellOwn at Ht
              ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
              wp_if_destruct
              · exfalso; exact Hnn Hif
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, smDecStep_term, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold smDecSt
                iexists _
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
        · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
            intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact ‹¬num = W64 1› (by word)
              | exact ‹¬num = W64 2› (by word)
              | exact ‹¬num = W64 3› (by word)
              | exact ‹¬typ = W64 0› (by word)
              | exact ‹¬typ = W64 2› (by word)
              | word
          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
          have hU := smDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
            unfold smDecSt
            iexists v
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
            unfold smDecSt
            iexists _
            iframe Hl
            simp at hN; rw [← hN, hks]
            simp only
            iframe
      · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬num = W64 3› (by word)
            | exact ‹¬typ = W64 0› (by word)
            | exact ‹¬typ = W64 2› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := smDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
          unfold smDecSt
          iexists v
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
          unfold smDecSt
          iexists _
          iframe Hl
          rw [hks]
          simp only
          iframe

end proof

end EtcdGrove
end Perennial
