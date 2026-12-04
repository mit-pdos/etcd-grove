/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`), then the oneof's member if set (its tag and value whatever the value,
through the type switch), then the unknown fields; `cmpEnc_unfold`. Each `if`, and the `switch`, is joined
(`wp_join`) into the buffer holding the encoding so far.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes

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

theorem cmp_payload_len (d : List w8) : (Wire.FVal.len d).payload = varintEnc d.length ++ d := by
  simp [Wire.FVal.payload]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Compare.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    Compare.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d3 d4 du dt db s3 s4 us iv c b bs cached Hl
  wp_start as ⟨Hf, HB3, HB4, HT, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %HBl4 := ownSlice_len _ _ _ $$ HB4
  iunfold cmpFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4, HF5⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  have hz3 : c.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z s3.len := by
    constructor
    · intro h; rw [h] at HBl3; simp at HBl3; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hz4 : c.rangeEnd = [] ↔ ¬ sint.Z (W64 0) < sint.Z s4.len := by
    constructor
    · intro h; rw [h] at HBl4; simp at HBl4; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, f4, f5, u⟩
  simp only at hz3 HBl3 hz4 HBl4 ⊢
  have hnum1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hnum2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hnum3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hnum64 : uint.nat (W64 64) < 2 ^ 61 := by decide
  have hnum4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hnum5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hnum6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have hnum7 : uint.nat (W64 7) < 2 ^ 61 := by decide
  have hnum8 : uint.nat (W64 8) < 2 ^ 61 := by decide
  have htyp0 : uint.nat (W64 0) < 8 := by decide
  have htyp2 : uint.nat (W64 2) < 8 := by decide
  -- the fields: each `if` joined into the buffer holding the encoding so far (`sliceKeep` restated as the
  -- joins state it, for `iframe`)
  ihave Hkp : (sliceKeep w8 b b : IProp GF) $$ [Hkp]
  · iexact Hkp
  -- `Result`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF1" ∷ l.[etcdserverpb.Compare, go!"Result"] ↦{dq} f1 ∗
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
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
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
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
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
  -- `Target`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF2" ∷ l.[etcdserverpb.Compare, go!"Target"] ↦{dq} f2 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2))))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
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
                rw [if_neg (show ¬ W64 (sint.Z f2) = 0 from fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f2) = 0 from fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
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
                rw [if_neg (show ¬ W64 (sint.Z f2) = 0 from fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f2) = 0 from fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))))]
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
  -- `Key`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF3" ∷ l.[etcdserverpb.Compare, go!"Key"] ↦{dq} s3 ∗ "HB3" ∷ s3 ↦*{d3} f3 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF3 HB3 Hb Hcap Hkp] as ⟨%bk3, b, m, HF3, HB3, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB3] as %b2' ⟨Hb, Hcap, HB3, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2))))), ← cmp_payload_len f3]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2))))), ← cmp_payload_len f3]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB3] as %b2' ⟨Hb, Hcap, HB3, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2))))), ← cmp_payload_len f3]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2))))), ← cmp_payload_len f3]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF4" ∷ l.[etcdserverpb.Compare, go!"RangeEnd"] ↦{dq} s4 ∗ "HB4" ∷ s4 ↦*{d4} f4 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3)) ++ (if f4 = [] then [] else Wire.tag 64 2 ++ (varintEnc f4.length ++ f4))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF4 HB4 Hb Hcap Hkp] as ⟨%bk4, b, m, HF4, HB4, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB4] as %b2' ⟨Hb, Hcap, HB4, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HBl4; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))), ← cmp_payload_len f4]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HBl4; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))), ← cmp_payload_len f4]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB4] as %b2' ⟨Hb, Hcap, HB4, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HBl4; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))), ← cmp_payload_len f4]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HBl4; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))), ← cmp_payload_len f4]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
  -- `TargetUnion`: the type switch, one case per member set
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF5" ∷ l.[etcdserverpb.Compare, go!"TargetUnion"] ↦{dq} iv ∗ "HT" ∷ cmpTUAt iv dt db f5 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3)) ++ (if f4 = [] then [] else Wire.tag 64 2 ++ (varintEnc f4.length ++ f4)) ++ cmpTUEnc f5) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk) at next
      with [b m HF5 HT Hb Hcap Hkp] as ⟨%bk5, b, m, HF5, HT, Hb, Hcap, Hkp⟩
    rcases f5 with _ | (v | v | v | bs5 | v)
    · iunfold cmpTUAt at HT
      icases HT with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; ipureintro; rfl
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply (wp_AppendTag _ _ _ _ hnum4 htyp0) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply (wp_AppendTag _ _ _ _ hnum5 htyp0) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply (wp_AppendTag _ _ _ _ hnum6 htyp0) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %sv, %hiv, HV, HVB⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply (wp_AppendTag _ _ _ _ hnum7 htyp2) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendBytes $$ [$Hb $Hcap $HVB] as %b2' ⟨Hb, Hcap, HVB, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; iexists p, sv; iframe; ipureintro; exact ⟨rfl, hp⟩
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply (wp_AppendTag _ _ _ _ hnum8 htyp0) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
      ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
      try wp_auto
      first | wp_join_done | skip
      iexists _
      simp only [cmpTUEnc, cmp_payload_len, List.append_assoc, List.append_nil]
      iframe
      iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold cmpFields
    have heq : bs ++ cmpEnc ⟨f1, f2, f3, f4, f5, u⟩ = bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if W64 (sint.Z f2) = 0 then [] else Wire.tag 2 0 ++ varintEnc (uint.nat (W64 (sint.Z f2)))) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3)) ++ (if f4 = [] then [] else Wire.tag 64 2 ++ (varintEnc f4.length ++ f4)) ++ cmpTUEnc f5 ++ u := by
      rw [cmpEnc_unfold]; simp only [List.append_assoc]
    rw [heq]
    iframe

end proof

end EtcdGrove
end Perennial
