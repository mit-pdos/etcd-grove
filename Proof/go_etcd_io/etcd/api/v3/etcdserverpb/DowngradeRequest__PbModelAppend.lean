/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DowngradeRequest__PbModelAppend.lean`: the enum (`Action`), if non-zero, its
tag (`pbcodec.AppendTag`) and its sign extension's varint (`AppendVarint`, as `AlarmMember`'s `Alarm`); the string
(`Version`), if non-empty, its tag, length and bytes (`AppendString`), its UTF-8 check passing (the premise:
`ValidString`); then the unknown fields; `downgradeReqEnc_unfold`. (`AuthenticateRequest`'s proof, its first string
an enum.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendVarint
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
theorem DowngradeRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    DowngradeRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du us c b bs cached Hl hutf
  wp_start as ⟨Hf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold downgradeReqFields at Hf
  icases Hf with ⟨HN, HP⟩
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, w, u⟩
  simp only [downgradeReqStrOk] at hutf ⊢
  -- `Action`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Version` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  rw [hutf]
                  try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iunfold downgradeReqFields
    rw [downgradeReqEnc_unfold]
    simp only []
    try (have he : ¬ W64 (sint.Z e) = 0 :=
           fun h => (show ¬ e = 0 by assumption) ((alarmMem_sext_eq_zero e).1 h)
         rw [if_neg he])
    try (rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)])
    try (rw [if_pos (show W64 (sint.Z e) = 0 from (alarmMem_sext_eq_zero e).2 (by assumption))])
    try (have hw : ¬ w = [] := by
           have : w.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑w.length)›; word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hw])
    try (have hw : w = [] := by
           have : w.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑w.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos hw])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 2) = 2 from rfl]
    iframe

set_option maxHeartbeats 20000000 in
theorem DowngradeRequest.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    DowngradeRequest.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du us c b bs cached Hl
  wp_start as ⟨Hf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold downgradeReqFields at Hf
  icases Hf with ⟨HN, HP⟩
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, w, u⟩
  simp only [downgradeReqStrOk]
  -- `Action`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Version` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv : models_lab.pbcodec.utf8Valid w <;> (try rw [hv]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iunfold downgradeReqFields
       iframe
       iintro %h
       simp [interface.mkOk] at h
       done)
    | skip)
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iunfold downgradeReqFields
    iframe HN HP HU HUs
    iintro -
    have hsw : models_lab.pbcodec.utf8Valid w = true := by
      first
        | exact hv
        | (have he : w = [] := List.eq_nil_of_length_eq_zero (by word)
           subst he; rfl)
    rw [downgradeReqEnc_unfold]
    simp only []
    try (have he : ¬ W64 (sint.Z e) = 0 :=
           fun h => (show ¬ e = 0 by assumption) ((alarmMem_sext_eq_zero e).1 h)
         rw [if_neg he])
    try (rw [if_pos (show W64 (sint.Z (W32 0)) = 0 from rfl)])
    try (rw [if_pos (show W64 (sint.Z e) = 0 from (alarmMem_sext_eq_zero e).2 (by assumption))])
    try (have hw : ¬ w = [] := by
           have : w.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑w.length)›; word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hw])
    try (have hw : w = [] := by
           have : w.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑w.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos hw])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 2) = 2 from rfl]
    iframe
    try (ipureintro; exact hsw)

end proof

end EtcdGrove
end Perennial
