/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`), then the unknown fields; `rangeReqEnc_unfold`. Each field's `if` is
joined (`wp_join`) into the buffer holding the encoding so far, so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Spec.models_lab.pbcodec.EncodeBool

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

theorem rangeReq_payload_len (d : List w8) : (Wire.FVal.len d).payload = varintEnc d.length ++ d := by
  simp [Wire.FVal.payload]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG)) :
    RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 d2 du s1 s2 us c b bs cached Hl
  wp_start as ⟨Hf, HB1, HB2, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  iunfold rangeReqFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4, HF5, HF6, HF7, HF8, HF9, HF10, HF11, HF12, HF13⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  have hz1 : c.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z s1.len := by
    constructor
    · intro h; rw [h] at HBl1; simp at HBl1; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hz2 : c.rangeEnd = [] ↔ ¬ sint.Z (W64 0) < sint.Z s2.len := by
    constructor
    · intro h; rw [h] at HBl2; simp at HBl2; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  simp only at hz1 HBl1 hz2 HBl2 ⊢
  have hnum1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hnum2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hnum3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hnum4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hnum5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hnum6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have hnum7 : uint.nat (W64 7) < 2 ^ 61 := by decide
  have hnum8 : uint.nat (W64 8) < 2 ^ 61 := by decide
  have hnum9 : uint.nat (W64 9) < 2 ^ 61 := by decide
  have hnum10 : uint.nat (W64 10) < 2 ^ 61 := by decide
  have hnum11 : uint.nat (W64 11) < 2 ^ 61 := by decide
  have hnum12 : uint.nat (W64 12) < 2 ^ 61 := by decide
  have hnum13 : uint.nat (W64 13) < 2 ^ 61 := by decide
  have htyp0 : uint.nat (W64 0) < 8 := by decide
  have htyp2 : uint.nat (W64 2) < 8 := by decide
  -- the fields: each `if` joined into the buffer holding the encoding so far (`sliceKeep` restated as the
  -- joins state it, for `iframe`)
  ihave Hkp : (sliceKeep w8 b b : IProp GF) $$ [Hkp]
  · iexact Hkp
  -- `Key`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF1" ∷ l.[etcdserverpb.RangeRequest, go!"Key"] ↦{dq} s1 ∗ "HB1" ∷ s1 ↦*{d1} f1 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF1 HB1 Hb Hcap Hkp] as ⟨%bk1, b, m, HF1, HB1, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB1] as %b2' ⟨Hb, Hcap, HB1, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HBl1; word), ← List.append_assoc (bs), ← rangeReq_payload_len f1]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HBl1; word), ← List.append_assoc (bs), ← rangeReq_payload_len f1]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB1] as %b2' ⟨Hb, Hcap, HB1, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HBl1; word), ← List.append_assoc (bs), ← rangeReq_payload_len f1]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HBl1; word), ← List.append_assoc (bs), ← rangeReq_payload_len f1]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF2" ∷ l.[etcdserverpb.RangeRequest, go!"RangeEnd"] ↦{dq} s2 ∗ "HB2" ∷ s2 ↦*{d2} f2 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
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
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1))), ← rangeReq_payload_len f2]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1))), ← rangeReq_payload_len f2]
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
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1))), ← rangeReq_payload_len f2]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HBl2; word), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1))), ← rangeReq_payload_len f2]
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
  -- `Limit`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF3" ∷ l.[etcdserverpb.RangeRequest, go!"Limit"] ↦{dq} f3 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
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
                rw [if_neg (show ¬ f3 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)))]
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
                rw [if_neg (show ¬ f3 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)))]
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
  -- `Revision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF4" ∷ l.[etcdserverpb.RangeRequest, go!"Revision"] ↦{dq} f4 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF4 Hb Hcap Hkp] as ⟨%bk4, b, m, HF4, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f4 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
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
                rw [if_neg (show ¬ f4 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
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
  -- `SortOrder`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF5" ∷ l.[etcdserverpb.RangeRequest, go!"SortOrder"] ↦{dq} f5 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5))))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF5 Hb Hcap Hkp] as ⟨%bk5, b, m, HF5, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f5) = 0 from fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f5) = 0 from fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)))]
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
                rw [if_neg (show ¬ W64 (sint.Z f5) = 0 from fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f5) = 0 from fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)))]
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
  -- `SortTarget`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF6" ∷ l.[etcdserverpb.RangeRequest, go!"SortTarget"] ↦{dq} f6 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6))))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF6 Hb Hcap Hkp] as ⟨%bk6, b, m, HF6, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ W64 (sint.Z f6) = 0 from fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f6) = 0 from fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))))]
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
                rw [if_neg (show ¬ W64 (sint.Z f6) = 0 from fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ W64 (sint.Z f6) = 0 from fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))))]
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
  -- `Serializable`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF7" ∷ l.[etcdserverpb.RangeRequest, go!"Serializable"] ↦{dq} f7 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF7 Hb Hcap Hkp] as ⟨%bk7, b, m, HF7, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- `KeysOnly`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF8" ∷ l.[etcdserverpb.RangeRequest, go!"KeysOnly"] ↦{dq} f8 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF8 Hb Hcap Hkp] as ⟨%bk8, b, m, HF8, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- `CountOnly`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF9" ∷ l.[etcdserverpb.RangeRequest, go!"CountOnly"] ↦{dq} f9 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF9 Hb Hcap Hkp] as ⟨%bk9, b, m, HF9, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_neg (show ¬ (false = true) by decide)]); (try rw [List.append_nil])
                iframe
                try iframe
                done)))
  -- `MinModRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF10" ∷ l.[etcdserverpb.RangeRequest, go!"MinModRevision"] ↦{dq} f10 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF10 Hb Hcap Hkp] as ⟨%bk10, b, m, HF10, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f10 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f10 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []))]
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
                rw [if_neg (show ¬ f10 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f10 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []))]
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
  -- `MaxModRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF11" ∷ l.[etcdserverpb.RangeRequest, go!"MaxModRevision"] ↦{dq} f11 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF11 Hb Hcap Hkp] as ⟨%bk11, b, m, HF11, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f11 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f11 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)))]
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
                rw [if_neg (show ¬ f11 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f11 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)))]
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
  -- `MinCreateRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF12" ∷ l.[etcdserverpb.RangeRequest, go!"MinCreateRevision"] ↦{dq} f12 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF12 Hb Hcap Hkp] as ⟨%bk12, b, m, HF12, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f12 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f12 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)))]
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
                rw [if_neg (show ¬ f12 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f12 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)))]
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
  -- `MaxCreateRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF13" ∷ l.[etcdserverpb.RangeRequest, go!"MaxCreateRevision"] ↦{dq} f13 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)) ++ (if f13 = 0 then [] else Wire.tag 13 0 ++ varintEnc (uint.nat f13))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF13 Hb Hcap Hkp] as ⟨%bk13, b, m, HF13, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f13 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f13 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)))]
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
                rw [if_neg (show ¬ f13 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f13 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)))]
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
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold rangeReqFields
    have heq : bs ++ rangeReqEnc ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩ = bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat f4)) ++ (if W64 (sint.Z f5) = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat (W64 (sint.Z f5)))) ++ (if W64 (sint.Z f6) = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat (W64 (sint.Z f6)))) ++ (if f7 then Wire.tag 7 0 ++ varintEnc 1 else []) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ (if f9 then Wire.tag 9 0 ++ varintEnc 1 else []) ++ (if f10 = 0 then [] else Wire.tag 10 0 ++ varintEnc (uint.nat f10)) ++ (if f11 = 0 then [] else Wire.tag 11 0 ++ varintEnc (uint.nat f11)) ++ (if f12 = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat f12)) ++ (if f13 = 0 then [] else Wire.tag 13 0 ++ varintEnc (uint.nat f13)) ++ u := by
      rw [rangeReqEnc_unfold]; simp only [List.append_assoc]
    rw [heq]
    iframe

end proof

end EtcdGrove
end Perennial
