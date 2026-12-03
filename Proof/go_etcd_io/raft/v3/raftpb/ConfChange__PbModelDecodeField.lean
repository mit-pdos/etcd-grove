/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChange__PbModelDecodeField.lean`: each known field (a
varint: `pbcodec.ConsumeVarint`, the cell allocated if nil, then written; a `bytes` field:
`pbcodec.ConsumeBytes`, then `pbcodec.CopyBytes`), else `pbcodec.SkipField` and the tag
(`pbcodec.AppendTag`) and the value's bytes appended to the unknown fields (`cc1DecStep`); as
`raftpb.Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytes
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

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
theorem raftpb.ConfChange.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChange.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold cc1DecSt at Hst
  icases Hst with ⟨%v, Hl, H_id, H_type, H_nodeId, H_context, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `Id`
      rw [← hN, ← hT]
      wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
      cases hrv : EtcdGrove.Wire.readVarint bs with
      | none =>
        rw [hrv] at Hr; subst Hr
        wp_auto
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_id, hrv]
        simp only [Option.map_none]
        iframe Hb
        isplitr
        · ipureintro; trivial
        iexists c
        unfold cc1DecSt
        iexists v
        iframe
      | some q =>
        obtain ⟨xv, r⟩ := q
        rw [hrv] at Hr
        obtain ⟨rfl, hx, hk⟩ := Hr
        wp_auto
        have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
        cases hct : c.id with
        | none =>
          iunfold PbDec.cellOwn at H_id
          icases H_id with %Hnull
          wp_if_destruct
          · iapply HΦ
            rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_id, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            unfold cc1DecSt
            iexists _
            iframe Hl
            rw [hxv]
            simp only [PbDec.cellOwn]
            iframe
          · exfalso; exact Hif Hnull
        | some t =>
          iunfold PbDec.cellOwn at H_id
          ihave %Hnn := typedPointsto_not_null _ _ _ $$ H_id
          wp_if_destruct
          · exfalso; exact Hnn Hif
          · iapply HΦ
            rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_id, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            unfold cc1DecSt
            iexists _
            iframe Hl
            rw [hxv]
            simp only [PbDec.cellOwn]
            iframe
    · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 2)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by word)
          | exact ‹¬num = W64 2› (by word)
          | exact ‹¬num = W64 3› (by word)
          | exact ‹¬num = W64 4› (by word)
          | exact ‹¬typ = W64 0› (by word)
          | exact ‹¬typ = W64 2› (by word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := cc1DecStep_unknown c N T bs hnk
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
        unfold cc1DecSt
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
        unfold cc1DecSt
        iexists _
        iframe Hl
        simp at hN; rw [← hN, hks]
        simp only
        iframe
  · wp_if_destruct
    · wp_if_destruct
      · -- `Type`
        rw [← hN, ← hT]
        wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
        cases hrv : EtcdGrove.Wire.readVarint bs with
        | none =>
          rw [hrv] at Hr; subst Hr
          wp_auto
          iapply HΦ
          rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_type, hrv]
          simp only [Option.map_none]
          iframe Hb
          isplitr
          · ipureintro; trivial
          iexists c
          unfold cc1DecSt
          iexists v
          iframe
        | some q =>
          obtain ⟨xv, r⟩ := q
          rw [hrv] at Hr
          obtain ⟨rfl, hx, hk⟩ := Hr
          wp_auto
          have hxv : W32 (uint.Z x) = BitVec.ofNat 32 xv := by rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
          cases hct : c.type with
          | none =>
            iunfold PbDec.cellOwn at H_type
            icases H_type with %Hnull
            wp_if_destruct
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_type, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              unfold cc1DecSt
              iexists _
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
            · exfalso; exact Hif Hnull
          | some t =>
            iunfold PbDec.cellOwn at H_type
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ H_type
            wp_if_destruct
            · exfalso; exact Hnn Hif
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_type, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              unfold cc1DecSt
              iexists _
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 2)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬num = W64 3› (by word)
            | exact ‹¬num = W64 4› (by word)
            | exact ‹¬typ = W64 0› (by word)
            | exact ‹¬typ = W64 2› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := cc1DecStep_unknown c N T bs hnk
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
          unfold cc1DecSt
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
          unfold cc1DecSt
          iexists _
          iframe Hl
          simp at hN; rw [← hN, hks]
          simp only
          iframe
    · wp_if_destruct
      · wp_if_destruct
        · -- `NodeId`
          rw [← hN, ← hT]
          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
          cases hrv : EtcdGrove.Wire.readVarint bs with
          | none =>
            rw [hrv] at Hr; subst Hr
            wp_auto
            iapply HΦ
            rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_nodeId, hrv]
            simp only [Option.map_none]
            iframe Hb
            isplitr
            · ipureintro; trivial
            iexists c
            unfold cc1DecSt
            iexists v
            iframe
          | some q =>
            obtain ⟨xv, r⟩ := q
            rw [hrv] at Hr
            obtain ⟨rfl, hx, hk⟩ := Hr
            wp_auto
            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
            cases hct : c.nodeId with
            | none =>
              iunfold PbDec.cellOwn at H_nodeId
              icases H_nodeId with %Hnull
              wp_if_destruct
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_nodeId, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold cc1DecSt
                iexists _
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
              · exfalso; exact Hif Hnull
            | some t =>
              iunfold PbDec.cellOwn at H_nodeId
              ihave %Hnn := typedPointsto_not_null _ _ _ $$ H_nodeId
              wp_if_destruct
              · exfalso; exact Hnn Hif
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, cc1DecStep_nodeId, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                unfold cc1DecSt
                iexists _
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
        · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 2)) := by
            intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact ‹¬num = W64 1› (by word)
              | exact ‹¬num = W64 2› (by word)
              | exact ‹¬num = W64 3› (by word)
              | exact ‹¬num = W64 4› (by word)
              | exact ‹¬typ = W64 0› (by word)
              | exact ‹¬typ = W64 2› (by word)
              | word
          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
          have hU := cc1DecStep_unknown c N T bs hnk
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
            unfold cc1DecSt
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
            unfold cc1DecSt
            iexists _
            iframe Hl
            simp at hN; rw [← hN, hks]
            simp only
            iframe
      · wp_if_destruct
        · wp_if_destruct
          · -- `Context`
            rw [← hN, ← hT]
            wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
            rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 2) = 2 from rfl, cc1DecStep_context]
            cases hrl : EtcdGrove.Wire.readLen bs with
            | none =>
              simp only [Option.map_none]
              icases HR with ⟨%Hok, Hb⟩
              subst Hok
              wp_auto
              iapply HΦ
              iframe Hb
              isplitr
              · ipureintro; trivial
              iexists c
              unfold cc1DecSt
              iexists v
              iframe
            | some q =>
              obtain ⟨body, r⟩ := q
              simp only [Option.map_some]
              icases HR with ⟨%Hok, Hs, Hw⟩
              obtain ⟨rfl, hk⟩ := Hok
              wp_auto
              wp_apply wp_CopyBytes $$ [$Hs] as %d ⟨Hd', Hdcap, %Hdnn, Hs⟩
              ihave Hb := Hw $$ Hs
              iapply HΦ
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              unfold cc1DecSt
              iexists _
              iframe Hl
              simp only [PbDec.bytesOwn]
              iframe
              ipureintro; exact Hdnn
          · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 2)) := by
              intro h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact ‹¬num = W64 1› (by word)
                | exact ‹¬num = W64 2› (by word)
                | exact ‹¬num = W64 3› (by word)
                | exact ‹¬num = W64 4› (by word)
                | exact ‹¬typ = W64 0› (by word)
                | exact ‹¬typ = W64 2› (by word)
                | word
            wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
            have hU := cc1DecStep_unknown c N T bs hnk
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
              unfold cc1DecSt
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
              unfold cc1DecSt
              iexists _
              iframe Hl
              simp at hN; rw [← hN, hks]
              simp only
              iframe
        · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 2)) := by
            intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact ‹¬num = W64 1› (by word)
              | exact ‹¬num = W64 2› (by word)
              | exact ‹¬num = W64 3› (by word)
              | exact ‹¬num = W64 4› (by word)
              | exact ‹¬typ = W64 0› (by word)
              | exact ‹¬typ = W64 2› (by word)
              | word
          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
          have hU := cc1DecStep_unknown c N T bs hnk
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
            unfold cc1DecSt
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
            unfold cc1DecSt
            iexists _
            iframe Hl
            rw [hks]
            simp only
            iframe

end proof

end EtcdGrove
end Perennial
