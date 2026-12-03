/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__PbModelAppend.lean`: each non-zero field's tag (`pbcodec.AppendTag`) and
value (`AppendBytes`, `AppendVarint`), then the unknown fields; `delRangeReqEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelAppend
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

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem DeleteRangeRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG)) :
    DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d1 d2 du s1 s2 us c b bs cached Hl
  wp_start as ⟨Hf, HB1, HB2, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  iunfold delRangeReqFields at Hf
  icases Hf with ⟨HF1, HF2, HF3⟩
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
  rcases c with ⟨f1, f2, f3, u⟩
  simp only at hz1 HBl1 hz2 HBl2 ⊢
  -- the fields, each iff non-zero
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB1] as %b2' ⟨Hb, Hcap, HB1, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB2] as %b2' ⟨Hb, Hcap, HB2, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_EncodeBool
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold delRangeReqFields
    rw [delRangeReqEnc_unfold]
    simp only []
    first
      | (have hne : ¬ f1 = [] := fun h => hz1.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f1 = [] := hz1.mpr (by assumption)
         simp only [he, ite_true])
    first
      | (have hne : ¬ f2 = [] := fun h => hz2.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f2 = [] := hz2.mpr (by assumption)
         simp only [he, ite_true])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, ite_true,
      ite_false, Bool.false_eq_true, show uint.nat (W64 1) = 1 from rfl]
    iframe

end proof

end EtcdGrove
end Perennial
