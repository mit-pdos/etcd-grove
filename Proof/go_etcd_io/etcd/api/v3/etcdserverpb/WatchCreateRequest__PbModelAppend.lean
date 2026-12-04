/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchCreateRequest__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`; the packed `filters` built in a buffer `p` by a loop of
`AppendVarint`s, `wcrPack`, then appended as a bytes record), then the unknown fields;
`watchCreateReqEnc_unfold`. Each field's `if` is joined (`wp_join`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Proof.go_etcd_io.raft.v3.PbEncLoop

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


theorem wcr_zero_nonneg : 0 ≤ sint.Z (W64 0) := by decide

/-- The packed payload of no element: `make([]byte, 0)`'s contents. -/
theorem wcrPack_take_zero (fs : List w32) :
    wcrPack (fs.take 0) = List.replicate 0 (zero_val w8) := by
  simp [wcrPack]

/-- The packed payload, one more element. -/
theorem wcrPack_take_succ' (fs : List w32) (j : Nat) (x : w32) (hx : fs[j]? = some x) :
    wcrPack (fs.take (j + 1)) = wcrPack (fs.take j) ++ varintEnc (uint.nat (W64 (sint.Z x))) := by
  rw [List.take_succ, hx]
  simp [wcrPack_append, wcrPack_singleton, wcrEnumEnc]

/-- The packed record appended after `P`. -/
theorem wcr_app5 (P : List w8) (fs : List w32) (hf : fs ≠ []) :
    (P ++ Wire.tag 5 2) ++ (Wire.FVal.len (wcrPack fs)).payload =
      P ++ (if fs = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack fs).length ++ wcrPack fs)) := by
  rw [if_neg hf, rangeReq_payload_len, List.append_assoc]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchCreateRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG)) :
    WatchCreateRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 d2 d3 du s1 s2 s3 us c b bs cached Hl
  wp_start as ⟨Hf, HB1, HB2, HB3, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  iunfold watchCreateReqFields at Hf
  icases Hf with ⟨HF1, HF2, HF3, HF4, HF5, HF6, HF7, HF8⟩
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
  rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, u⟩
  simp only at hz1 HBl1 hz2 HBl2 HBl3 ⊢
  have hnum1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hnum2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hnum3 : uint.nat (W64 3) < 2 ^ 61 := by decide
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
  -- `Key`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF1" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Key"] ↦{dq} s1 ∗ "HB1" ∷ s1 ↦*{d1} f1 ∗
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
        "HF2" ∷ l.[etcdserverpb.WatchCreateRequest, go!"RangeEnd"] ↦{dq} s2 ∗ "HB2" ∷ s2 ↦*{d2} f2 ∗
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
  -- `StartRevision`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF3" ∷ l.[etcdserverpb.WatchCreateRequest, go!"StartRevision"] ↦{dq} f3 ∗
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
  -- `ProgressNotify`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF4" ∷ l.[etcdserverpb.WatchCreateRequest, go!"ProgressNotify"] ↦{dq} f4 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF4 Hb Hcap Hkp] as ⟨%bk4, b, m, HF4, Hb, Hcap, Hkp⟩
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)))]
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
  -- `Filters`: the packed payload built element by element (`wcrPack`), then its record
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF5" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Filters"] ↦{dq} s3 ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF5 HB3 Hb Hcap Hkp] as ⟨%bk5, b, m, HF5, HB3, Hb, Hcap, Hkp⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f5 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f5 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
        | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at HBl3; word
           try wp_auto
           wp_apply (wp_slice_make2 (V := w8) (W64 0)) as %p0 ⟨Hp0, Hp0c⟩
           · ipureintro; exact wcr_zero_nonneg
           try wp_auto
           ihave HI : (∃ (j : Nat) (pv : GoSlice) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "p" ∷ p_ptr ↦ pv ∗
               "e" ∷ e_ptr ↦ ev ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗ "Hp" ∷ pv ↦* wcrPack (f5.take j) ∗
               "Hpc" ∷ ownSliceCap w8 pv (DFrac.own 1) ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ : IProp GF)
             $$ [i p e HB3 Hp0 Hp0c]
           · iexists 0, _, _
             rw [wcrPack_take_zero f5]
             iframe
             ipureintro
             exact Nat.zero_le _
           wp_for HI
           by_cases hj : j < f5.length
           · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
             obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
             simp only [decide_eq_true hc, ↓reduceIte]
             try simp only [_root_.decide_true, ↓reduceIte]
             wp_auto
             simp only [h0, hc, _root_.and_self, ↓reduceIte]
             obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
             wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 d3 x h0) $$ [HB3] as HB3
             · iframe; ipureintro; rw [hsj]; exact hx
             try wp_auto
             wp_apply wp_AppendVarint $$ [$Hp $Hpc] as %p1 ⟨Hp, Hpc, -⟩
             try wp_auto
             wp_for_post
             iframe
             iexists (j + 1), _, x
             rw [hw, wcrPack_take_succ' f5 j x hx]
             iframe
             ipureintro
             exact Nat.succ_le_of_lt hj
           · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
             have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
             have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
             simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
             have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
             try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
             have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
             subst hjl
             rw [List.take_length]
             try wp_auto
             wp_apply (wp_AppendTag _ _ _ _ hnum5 htyp2) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
             ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
             try wp_auto
             wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hp] as %b2' ⟨Hb, Hcap, Hp, Hk1⟩
             ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
             try wp_auto
             first | wp_join_done | skip
             (first
               | (iexists _
                  rw [← wcr_app5 _ f5 hf5]
                  iframe
                  try iframe
                  done)
               | (isplitr
                  · ipureintro; rfl
                  iexists _
                  rw [← wcr_app5 _ f5 hf5]
                  iframe
                  try iframe
                  done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f5 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f5 = [] from List.eq_nil_of_length_eq_zero (by word)), List.append_nil]
                iframe
                try iframe
                done)))
        | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at HBl3; word
           try wp_auto
           wp_apply (wp_slice_make2 (V := w8) (W64 0)) as %p0 ⟨Hp0, Hp0c⟩
           · ipureintro; exact wcr_zero_nonneg
           try wp_auto
           ihave HI : (∃ (j : Nat) (pv : GoSlice) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "p" ∷ p_ptr ↦ pv ∗
               "e" ∷ e_ptr ↦ ev ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗ "Hp" ∷ pv ↦* wcrPack (f5.take j) ∗
               "Hpc" ∷ ownSliceCap w8 pv (DFrac.own 1) ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ : IProp GF)
             $$ [i p e HB3 Hp0 Hp0c]
           · iexists 0, _, _
             rw [wcrPack_take_zero f5]
             iframe
             ipureintro
             exact Nat.zero_le _
           wp_for HI
           by_cases hj : j < f5.length
           · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
             obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
             simp only [decide_eq_true hc, ↓reduceIte]
             try simp only [_root_.decide_true, ↓reduceIte]
             wp_auto
             simp only [h0, hc, _root_.and_self, ↓reduceIte]
             obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
             wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 d3 x h0) $$ [HB3] as HB3
             · iframe; ipureintro; rw [hsj]; exact hx
             try wp_auto
             wp_apply wp_AppendVarint $$ [$Hp $Hpc] as %p1 ⟨Hp, Hpc, -⟩
             try wp_auto
             wp_for_post
             iframe
             iexists (j + 1), _, x
             rw [hw, wcrPack_take_succ' f5 j x hx]
             iframe
             ipureintro
             exact Nat.succ_le_of_lt hj
           · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
             have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
             have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
             simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
             have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
             try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
             have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
             subst hjl
             rw [List.take_length]
             try wp_auto
             wp_apply (wp_AppendTag _ _ _ _ hnum5 htyp2) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
             ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
             try wp_auto
             wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hp] as %b2' ⟨Hb, Hcap, Hp, Hk1⟩
             ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
             try wp_auto
             first | wp_join_done | skip
             (first
               | (iexists _
                  rw [← wcr_app5 _ f5 hf5]
                  iframe
                  try iframe
                  done)
               | (isplitr
                  · ipureintro; rfl
                  iexists _
                  rw [← wcr_app5 _ f5 hf5]
                  iframe
                  try iframe
                  done)))
  -- `PrevKv`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF6" ∷ l.[etcdserverpb.WatchCreateRequest, go!"PrevKv"] ↦{dq} f6 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF6 Hb Hcap Hkp] as ⟨%bk6, b, m, HF6, Hb, Hcap, Hkp⟩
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)))]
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)))]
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
  -- `WatchId`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF7" ∷ l.[etcdserverpb.WatchCreateRequest, go!"WatchId"] ↦{dq} f7 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7))) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
      with [b m HF7 Hb Hcap Hkp] as ⟨%bk7, b, m, HF7, Hb, Hcap, Hkp⟩
    · first
        | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
           ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f7 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f7 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []))]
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
                rw [if_neg (show ¬ f7 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f7 = 0 by assumption), ← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []))]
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
  -- `Fragment`
  all_goals
    wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
        "HF8" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Fragment"] ↦{dq} f8 ∗
        "Hb" ∷ bk ↦* (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else [])) ∗ "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)))]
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
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)))]
                iframe
                try iframe
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                (try rw [if_pos (show (true = true) from rfl)]); rw [← List.append_assoc (bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)))]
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
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold watchCreateReqFields
    have heq : bs ++ watchCreateReqEnc ⟨f1, f2, f3, f4, f5, f6, f7, f8, u⟩ = bs ++ (if f1 = [] then [] else Wire.tag 1 2 ++ (varintEnc f1.length ++ f1)) ++ (if f2 = [] then [] else Wire.tag 2 2 ++ (varintEnc f2.length ++ f2)) ++ (if f3 = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat f3)) ++ (if f4 then Wire.tag 4 0 ++ varintEnc 1 else []) ++ (if f5 = [] then [] else Wire.tag 5 2 ++ (varintEnc (wcrPack f5).length ++ wcrPack f5)) ++ (if f6 then Wire.tag 6 0 ++ varintEnc 1 else []) ++ (if f7 = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat f7)) ++ (if f8 then Wire.tag 8 0 ++ varintEnc 1 else []) ++ u := by
      rw [watchCreateReqEnc_unfold]; simp only [List.append_assoc]
    rw [heq]
    iframe

end proof

end EtcdGrove
end Perennial
