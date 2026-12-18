/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/KeyValue__PbModelAppend.lean`: each non-zero
field's tag (`pbcodec.AppendTag`) and value (`AppendBytes`, `AppendVarint`), then the unknown fields;
`kvEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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
variable [package_sem : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem mvccpb.KeyValue.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq dk dv du ks vs us c b bs cached Hl
  wp_start as ⟨Hf, Hk, Hv, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hvl := ownSlice_len _ _ _ $$ Hv
  iunfold kvFields at Hf
  icases Hf with ⟨HK, HV, HL, HP, HI, HJ⟩
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  have hkz : c.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z ks.len := by
    constructor
    · intro h; rw [h] at Hkl; simp at Hkl; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hvz : c.value = [] ↔ ¬ sint.Z (W64 0) < sint.Z vs.len := by
    constructor
    · intro h; rw [h] at Hvl; simp at Hvl; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨k, x2, x3, x4, v, x6, u⟩
  simp only at hkz hvz Hkl Hvl ⊢
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have hn5 : uint.nat (W64 5) < 2 ^ 61 := by decide
  have hn6 : uint.nat (W64 6) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  -- the fields, each iff non-zero
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hk] as %b2' ⟨Hb, Hcap, Hk, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $Hv] as %b2' ⟨Hb, Hcap, Hv, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1]
    iapply HΦ
    iunfold kvFields
    rw [kvEnc_unfold]
    simp only []
    first
      | (have hkne : ¬ k = [] := fun h => hkz.mp h (by assumption)
         simp only [hkne, ite_false])
      | (have hke : k = [] := hkz.mpr (by assumption)
         simp only [hke, ite_true])
    first
      | (have hvne : ¬ v = [] := fun h => hvz.mp h (by assumption)
         simp only [hvne, ite_false])
      | (have hve : v = [] := hvz.mpr (by assumption)
         simp only [hve, ite_true])
    try (have hx2 : ¬ x2 = 0 := by assumption
         rw [if_neg hx2])
    try (have hx3 : ¬ x3 = 0 := by assumption
         rw [if_neg hx3])
    try (have hx4 : ¬ x4 = 0 := by assumption
         rw [if_neg hx4])
    try (have hx6 : ¬ x6 = 0 := by assumption
         rw [if_neg hx6])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, ite_true,
      ite_false, Bool.false_eq_true, show uint.nat (W64 1) = 1 from rfl]
    iframe

end proof

end EtcdGrove
end Perennial
