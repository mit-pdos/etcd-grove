/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__PbModelDecodeField.lean`: each known field
(`Data`: `pbcodec.ConsumeBytes`, then `pbcodec.CopyBytes`; `Metadata`:
`pbcodec.ConsumeBytes`, the metadata allocated if nil (`&SnapshotMetadata{}`, `smDecSt_zero`), then
`SnapshotMetadata.PbModelDecode` at `depth - 1` merging into it (its spec's bound from `snapLen`)), else `pbcodec.SkipField` and the tag (`pbcodec.AppendTag`) and the value's bytes appended to
the unknown fields (`snapDecStep`); as `raftpb.ConfChangeV2`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytes
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelDecode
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
theorem raftpb.Snapshot.PbModelDecodeField.wp_proof
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_smDecode : raftpb.SnapshotMetadata.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.Snapshot.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hlen
  wp_start as ⟨Hst, Hb⟩
  iunfold snapDecSt at Hst
  icases Hst with ⟨%v, Hl, Hd, Hm, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `Data`
      rw [← hN, ← hT]
      wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
      rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl, snapDecStep_data]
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
        unfold snapDecSt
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
        unfold snapDecSt
        iexists _
        iframe Hl
        simp only [PbDec.bytesOwn]
        iframe
        ipureintro; exact Hdnn
    · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 2)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by word)
          | exact ‹¬num = W64 2› (by word)
          | exact ‹¬typ = W64 2› (by word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := snapDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
        unfold snapDecSt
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
        unfold snapDecSt
        iexists _
        iframe Hl
        simp at hN; rw [← hN, hks]
        simp only
        iframe
  · wp_if_destruct
    · wp_if_destruct
      · -- `Metadata`
        rw [← hN, ← hT]
        wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
        rw [show uint.nat (W64 2) = 2 from rfl, snapDecStep_metadata]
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
          unfold snapDecSt
          iexists v
          iframe
        | some q =>
          obtain ⟨body, r⟩ := q
          simp only [Option.bind_some]
          icases HR with ⟨%Hok, Hs, Hw⟩
          obtain ⟨rfl, hk⟩ := Hok
          have hbl := readLen_body_len hrl
          wp_auto
          cases hcs : c.metadata with
          | none =>
            simp only [Option.getD_none]
            have hbound : smLen smEmpty + body.length < 2 ^ 63 := by
              have := hlen
              unfold snapLen at this
              rw [hcs] at this
              simp only [Option.map_none, Option.getD_none] at this
              simp only [smLen, smEmpty, Option.map_none, Option.getD_none]
              omega
            iunfold smDecOpt at Hm
            icases Hm with %Hnull
            wp_if_destruct
            · ihave He := smDecSt_zero «$r0_ptr» $$ «$r0»
              wp_apply (wp_smDecode «$r0_ptr» smEmpty sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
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
                iexists { c with metadata := some cs' }
                unfold snapDecSt
                iexists _
                iframe Hl
                simp only [smDecOpt]
                iframe
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                simp only [hd0', ite_false]
                have hdd : uint.nat (depth - W64 1 - W64 1) = uint.nat (depth - W64 1) - 1 := by word
                rw [hdd] at Hok2
                cases hcd : smDecodeInto (uint.nat (depth - W64 1) - 1) smEmpty body with
                | none =>
                  rw [hcd] at Hok2; subst Hok2
                  wp_auto
                  iapply HΦ
                  simp only [Option.map_none]
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists { c with metadata := some cs' }
                  unfold snapDecSt
                  iexists _
                  iframe Hl
                  simp only [smDecOpt]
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
                  unfold snapDecSt
                  iexists _
                  iframe Hl
                  simp only [smDecOpt]
                  iframe
            · exfalso; exact Hif Hnull
          | some cs0 =>
            simp only [Option.getD_some]
            have hbound : smLen cs0 + body.length < 2 ^ 63 := by
              have := hlen
              unfold snapLen at this
              rw [hcs] at this
              simp only [Option.map_some, Option.getD_some] at this
              omega
            iunfold smDecOpt at Hm
            icases smDecSt_ne _ _ $$ Hm with ⟨%Hnn, He⟩
            wp_if_destruct
            · exfalso; exact Hnn Hif
            · wp_apply (wp_smDecode _ cs0 sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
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
                iexists { c with metadata := some cs' }
                unfold snapDecSt
                iexists _
                iframe Hl
                simp only [smDecOpt]
                iframe
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                simp only [hd0', ite_false]
                have hdd : uint.nat (depth - W64 1 - W64 1) = uint.nat (depth - W64 1) - 1 := by word
                rw [hdd] at Hok2
                cases hcd : smDecodeInto (uint.nat (depth - W64 1) - 1) cs0 body with
                | none =>
                  rw [hcd] at Hok2; subst Hok2
                  wp_auto
                  iapply HΦ
                  simp only [Option.map_none]
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists { c with metadata := some cs' }
                  unfold snapDecSt
                  iexists _
                  iframe Hl
                  simp only [smDecOpt]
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
                  unfold snapDecSt
                  iexists _
                  iframe Hl
                  simp only [smDecOpt]
                  iframe
      · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 2)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬typ = W64 2› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := snapDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
          unfold snapDecSt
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
          unfold snapDecSt
          iexists _
          iframe Hl
          simp at hN; rw [← hN, hks]
          simp only
          iframe
    · have hnk : ¬ ((N = 1 ∧ T = 2) ∨ (N = 2 ∧ T = 2)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by word)
          | exact ‹¬num = W64 2› (by word)
          | exact ‹¬typ = W64 2› (by word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := snapDecStep_unknown (uint.nat (depth - W64 1)) c N T bs hnk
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
        unfold snapDecSt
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
        unfold snapDecSt
        iexists _
        iframe Hl
        rw [hks]
        simp only
        iframe

end proof

end EtcdGrove
end Perennial
