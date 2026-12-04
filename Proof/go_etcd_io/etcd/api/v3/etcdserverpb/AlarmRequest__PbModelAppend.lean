/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmRequest__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`), then the unknown fields; `alarmReqEnc_unfold`. Each field's `if` is
joined (`wp_join`) into the buffer holding the encoding so far, so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint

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

theorem alarmReq_payload_len (d : List w8) : (Wire.FVal.len d).payload = varintEnc d.length ++ d := by
  simp [Wire.FVal.payload]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AlarmRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG)) :
    AlarmRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du us c b bs cached Hl
  wp_start as ⟨Hf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold alarmReqFields at Hf
  icases Hf with ⟨HF1, HF2, HF3⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, u⟩
  simp only at ⊢
  have hnum1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hnum2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hnum3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have htyp0 : uint.nat (W64 0) < 8 := by decide
  have htyp2 : uint.nat (W64 2) < 8 := by decide
  -- the fields: each `if` joined into the buffer holding the encoding so far (`sliceKeep` restated as the
  -- joins state it, for `iframe`)
  ihave Hkp : (sliceKeep w8 b b : IProp GF) $$ [Hkp]
  · iexact Hkp
  -- `Action`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF1" ∷ l.[etcdserverpb.AlarmRequest, go!"Action"] ↦{dq} f1 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1))))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF1 Hb Hcap Hkp] as ⟨%bk1, b, m, HF1, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- `MemberID`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF2" ∷ l.[etcdserverpb.AlarmRequest, go!"MemberID"] ↦{dq} f2 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF2 Hb Hcap Hkp] as ⟨%bk2, b, m, HF2, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = 0 by assumption), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = 0 by assumption), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (W64 0 : w64) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (W64 0 : w64) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = 0 by assumption), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = 0 by assumption), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (W64 0 : w64) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (W64 0 : w64) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- `Alarm`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF3" ∷ l.[etcdserverpb.AlarmRequest, go!"Alarm"] ↦{dq} f3 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)) ++ (if W64 (sint.Z f3) = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat (W64 (sint.Z f3))))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF3 Hb Hcap Hkp] as ⟨%bk3, b, m, HF3, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f3) = 0 from fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f3) = 0 from fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f3) = 0 from fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f3) = 0 from fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold alarmReqFields
    have heq : bs ++ alarmReqEnc ⟨f1, f2, f3, u⟩ = bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat f2)) ++ (if W64 (sint.Z f3) = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat (W64 (sint.Z f3)))) ++ u := by
      rw [alarmReqEnc_unfold]; simp only [List.append_assoc]
    rw [heq]
    iframe

end proof

end EtcdGrove
end Perennial
