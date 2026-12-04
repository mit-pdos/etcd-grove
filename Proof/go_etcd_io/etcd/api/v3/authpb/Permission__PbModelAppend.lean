/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Permission__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`), then the unknown fields; `permEnc_unfold`. Each field's `if` is
joined (`wp_join`) into the buffer holding the encoding so far, so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelAppend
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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem perm_payload_len (d : List w8) : (Wire.FVal.len d).payload = varintEnc d.length ++ d := by
  simp [Wire.FVal.payload]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Permission.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    Permission.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d2 d3 du s2 s3 us c b bs cached Hl
  wp_start as ⟨Hf, HB2, HB3, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  iunfold permFields at Hf
  icases Hf with ⟨HF1, HF2, HF3⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  have hz2 : c.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z s2.len := by
    constructor
    · intro h; rw [h] at HBl2; simp at HBl2; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hz3 : c.rangeEnd = [] ↔ ¬ sint.Z (W64 0) < sint.Z s3.len := by
    constructor
    · intro h; rw [h] at HBl3; simp at HBl3; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, u⟩
  simp only at hz2 HBl2 hz3 HBl3 ⊢
  have hnum1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hnum2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hnum3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have htyp0 : uint.nat (W64 0) < 8 := by decide
  have htyp2 : uint.nat (W64 2) < 8 := by decide
  -- the fields: each `if` joined into the buffer holding the encoding so far (`sliceKeep` restated as the
  -- joins state it, for `iframe`)
  ihave Hkp : (sliceKeep w8 b b : IProp GF) $$ [Hkp]
  · iexact Hkp
  -- `PermType`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF1" ∷ l.[authpb.Permission, go!"PermType"] ↦{dq} f1 ∗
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
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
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
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f1) = 0 from fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)), ← List.append_assoc (bs)]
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
        "HF2" ∷ l.[authpb.Permission, go!"Key"] ↦{dq} s2 ∗ "HB2" ∷ s2 ↦*{d2} f2 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF2 HB2 Hb Hcap Hkp] as ⟨%bk2, b, m, HF2, HB2, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB2] as %b2' ⟨Hb, Hcap, HB2, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1))))), ← perm_payload_len f2]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1))))), ← perm_payload_len f2]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB2] as %b2' ⟨Hb, Hcap, HB2, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1))))), ← perm_payload_len f2]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1))))), ← perm_payload_len f2]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF3" ∷ l.[authpb.Permission, go!"RangeEnd"] ↦{dq} s3 ∗ "HB3" ∷ s3 ↦*{d3} f3 ∗
        "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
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
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))), ← perm_payload_len f3]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))), ← perm_payload_len f3]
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
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))), ← perm_payload_len f3]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HBl3; word), ← List.append_assoc (bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))), ← perm_payload_len f3]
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
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold permFields
    have heq : bs ++ permEnc ⟨f1, f2, f3, u⟩ = bs ++ (if W64 (sint.Z f1) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z f1)))) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = [] then [] else Wire.tag 3 2 ++ (varintEnc f3.length ++ f3)) ++ u := by
      rw [permEnc_unfold]; simp only [List.append_assoc]
    rw [heq]
    iframe

end proof

end EtcdGrove
end Perennial
