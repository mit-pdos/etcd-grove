/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleRevokePermissionRequest__PbModelAppend.lean`: the string `Role`, if
non-empty, its tag (`pbcodec.AppendTag`), length and bytes (`AppendString`), its UTF-8 check passing (the premise:
`ValidString`); each non-empty `bytes` field (`Key`, `RangeEnd`) its tag and bytes (`AppendBytes`); then the unknown
fields; `authRoleRevokePermissionReqEnc_unfold`. (`AuthUserChangePasswordRequest`'s proof with `DeleteRangeRequest`'s
`bytes` fields.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs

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
theorem AuthRoleRevokePermissionRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    AuthRoleRevokePermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq d2 d3 du s2 s3 us c b bs cached Hl hutf
  wp_start as ⟨Hf, HB2, HB3, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  iunfold authRoleRevokePermissionReqFields at Hf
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
  rcases c with ⟨e, f2, f3, u⟩
  simp only [authRoleRevokePermissionReqStrOk] at hutf hz2 HBl2 hz3 HBl3 ⊢
  -- `Role` (valid UTF-8: the check passes)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  rw [hutf]
                  try wp_auto))
  -- `Key`, `RangeEnd`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB2] as %b2' ⟨Hb, Hcap, HB2, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB3] as %b2' ⟨Hb, Hcap, HB3, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iunfold authRoleRevokePermissionReqFields
    rw [authRoleRevokePermissionReqEnc_unfold]
    simp only []
    try (have he : ¬ e = [] := by
           have : e.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he])
    try (have he : e = [] := by
           have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    first
      | (have hne : ¬ f2 = [] := fun h => hz2.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f2 = [] := hz2.mpr (by assumption)
         simp only [he, ite_true])
    first
      | (have hne : ¬ f3 = [] := fun h => hz3.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f3 = [] := hz3.mpr (by assumption)
         simp only [he, ite_true])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, ite_true,
      ite_false, Bool.false_eq_true, show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the strings are valid UTF-8 (`wp_proof`'s code path, a
failing check returning at once). -/
theorem AuthRoleRevokePermissionRequest.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG)) :
    AuthRoleRevokePermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq d2 d3 du s2 s3 us c b bs cached Hl
  wp_start as ⟨Hf, HB2, HB3, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  iunfold authRoleRevokePermissionReqFields at Hf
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
  rcases c with ⟨e, f2, f3, u⟩
  simp only at hz2 HBl2 hz3 HBl3 ⊢
  -- `Role` (valid UTF-8: the check passes)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv0 : models_lab.pbcodec.utf8Valid e <;> (try rw [hv0]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iunfold authRoleRevokePermissionReqFields
       iframe
       ipureintro
       intro h
       simp [interface.mkOk] at h
       done)
    | skip)
  -- `Key`, `RangeEnd`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB2] as %b2' ⟨Hb, Hcap, HB2, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
                  wp_apply wp_AppendBytes $$ [$Hb $Hcap $HB3] as %b2' ⟨Hb, Hcap, HB3, Hk1⟩
                  ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iunfold authRoleRevokePermissionReqFields
    iframe
    ipureintro
    intro _
    simp only [authRoleRevokePermissionReqStrOk]
    first
      | exact hv0
      | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)

end proof

end EtcdGrove
end Perennial
