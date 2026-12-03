/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/Lease__PbModelDecodeField.lean`: the three
known fields (`ID`, `TTL`, `RemainingTTL`: `pbcodec.ConsumeVarint`, then the field written), else
`pbcodec.SkipField` and the tag (`pbcodec.AppendTag`) and the value's bytes appended to the unknown
fields (`hsDecStep`); as `raftpb.HardState`'s, without its pointer cells.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.Lease__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

-- The unknown-field block is the same text in the branches that reach it (a known field number
-- with another wire type, or another number), each of which refutes the known cases with a different
-- alternative of its `first`; the others are never run there.
set_option linter.unreachableTactic false in
theorem leasepb.Lease.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    leasepb.Lease.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp
  wp_start as ⟨Hst, Hb⟩
  iunfold leaseDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hv, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `ID`
      rw [← hN, ← hT]
      wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
      cases hrv : EtcdGrove.Wire.readVarint bs with
      | none =>
        rw [hrv] at Hr; subst Hr
        wp_auto
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_term, hrv]
        simp only [Option.map_none]
        iframe Hb
        isplitr
        · ipureintro; trivial
        iexists c
        unfold leaseDecSt
        iexists v
        iframe Hl
        isplitr
        · ipureintro; exact Hv
        iframe
      | some p =>
        obtain ⟨xv, r⟩ := p
        rw [hrv] at Hr
        obtain ⟨rfl, hx, hk⟩ := Hr
        wp_auto
        have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_term, hrv]
        simp only [Option.map_some]
        iframe Hb
        isplitr
        · ipureintro; simp [hk]
        unfold leaseDecSt
        iexists _
        iframe Hl
        isplitr
        · ipureintro; exact ⟨hxv, Hv.2.1, Hv.2.2⟩
        iframe
    · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by word)
          | exact ‹¬num = W64 2› (by word)
          | exact ‹¬num = W64 3› (by word)
          | exact ‹¬typ = W64 0› (by word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := hsDecStep_unknown c N T bs hnk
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
        unfold leaseDecSt
        iexists v
        iframe Hl
        isplitr
        · ipureintro; exact Hv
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
        unfold leaseDecSt
        iexists _
        iframe Hl
        isplitr
        · ipureintro; exact Hv
        simp at hN; rw [← hN, hks]
        simp only
        iframe
  · wp_if_destruct
    · wp_if_destruct
      · -- `TTL`
        rw [← hN, ← hT]
        wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
        cases hrv : EtcdGrove.Wire.readVarint bs with
        | none =>
          rw [hrv] at Hr; subst Hr
          wp_auto
          iapply HΦ
          rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_vote, hrv]
          simp only [Option.map_none]
          iframe Hb
          isplitr
          · ipureintro; trivial
          iexists c
          unfold leaseDecSt
          iexists v
          iframe Hl
          isplitr
          · ipureintro; exact Hv
          iframe
        | some p =>
          obtain ⟨xv, r⟩ := p
          rw [hrv] at Hr
          obtain ⟨rfl, hx, hk⟩ := Hr
          wp_auto
          have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
          iapply HΦ
          rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_vote, hrv]
          simp only [Option.map_some]
          iframe Hb
          isplitr
          · ipureintro; simp [hk]
          unfold leaseDecSt
          iexists _
          iframe Hl
          isplitr
          · ipureintro; exact ⟨Hv.1, hxv, Hv.2.2⟩
          iframe
      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬num = W64 3› (by word)
            | exact ‹¬typ = W64 0› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := hsDecStep_unknown c N T bs hnk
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
          unfold leaseDecSt
          iexists v
          iframe Hl
          isplitr
          · ipureintro; exact Hv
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
          unfold leaseDecSt
          iexists _
          iframe Hl
          isplitr
          · ipureintro; exact Hv
          simp at hN; rw [← hN, hks]
          simp only
          iframe
    · wp_if_destruct
      · wp_if_destruct
        · -- `RemainingTTL`
          rw [← hN, ← hT]
          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
          cases hrv : EtcdGrove.Wire.readVarint bs with
          | none =>
            rw [hrv] at Hr; subst Hr
            wp_auto
            iapply HΦ
            rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_commit, hrv]
            simp only [Option.map_none]
            iframe Hb
            isplitr
            · ipureintro; trivial
            iexists c
            unfold leaseDecSt
            iexists v
            iframe Hl
            isplitr
            · ipureintro; exact Hv
            iframe
          | some p =>
            obtain ⟨xv, r⟩ := p
            rw [hrv] at Hr
            obtain ⟨rfl, hx, hk⟩ := Hr
            wp_auto
            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
            iapply HΦ
            rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, hsDecStep_commit, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            unfold leaseDecSt
            iexists _
            iframe Hl
            isplitr
            · ipureintro; exact ⟨Hv.1, Hv.2.1, hxv⟩
            iframe
        · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
            intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact ‹¬num = W64 1› (by word)
              | exact ‹¬num = W64 2› (by word)
              | exact ‹¬num = W64 3› (by word)
              | exact ‹¬typ = W64 0› (by word)
              | word
          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
          have hU := hsDecStep_unknown c N T bs hnk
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
            unfold leaseDecSt
            iexists v
            iframe Hl
            isplitr
            · ipureintro; exact Hv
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
            unfold leaseDecSt
            iexists _
            iframe Hl
            isplitr
            · ipureintro; exact Hv
            simp at hN; rw [← hN, hks]
            simp only
            iframe
      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by word)
            | exact ‹¬num = W64 2› (by word)
            | exact ‹¬num = W64 3› (by word)
            | exact ‹¬typ = W64 0› (by word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := hsDecStep_unknown c N T bs hnk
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
          unfold leaseDecSt
          iexists v
          iframe Hl
          isplitr
          · ipureintro; exact Hv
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
          unfold leaseDecSt
          iexists _
          iframe Hl
          isplitr
          · ipureintro; exact Hv
          rw [hks]
          simp only
          iframe

end proof

end EtcdGrove
end Perennial
