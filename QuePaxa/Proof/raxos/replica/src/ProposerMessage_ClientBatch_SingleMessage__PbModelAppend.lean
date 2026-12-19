/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch_SingleMessage__PbModelAppend.lean`: the string `Message`, if
non-empty, its tag (`pbcodec.AppendTag`), length and bytes (`AppendString`), its UTF-8 check passing (the
premise: `ValidString`); then the unknown fields; `qpPmSingleEnc_unfold`. (`LeaseStatus`'s proof with
`AuthenticateResponse`'s string part.)
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du us c b bs cached Hl hutf
  wp_start as ⟨Hf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpPmSingleFields at Hf
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, u⟩
  simp only at hutf ⊢
  -- `Message` (valid UTF-8: the check passes)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  wp_if_destruct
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
    iunfold qpPmSingleFields
    rw [qpPmSingleEnc_unfold]
    simp only []
    try (have he : ¬ e = [] := by
           have : e.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he])
    try (have he : e = [] := by
           have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl]
    iframe

set_option maxHeartbeats 20000000 in
/-- `specFail`: at any content, `nil` only if `Message` is valid UTF-8 (`wp_proof`'s code path, a failing
check returning the error). -/
theorem QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq du us c b bs cached Hl
  wp_start as ⟨Hf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  iunfold qpPmSingleFields at Hf
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨e, u⟩
  simp only
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  wp_if_destruct
  · wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
    ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
    wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
    ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
    wp_apply wp_ValidString
    cases hv : models_lab.pbcodec.utf8Valid e
    · try rw [hv]
      wp_auto
      wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iunfold qpPmSingleFields
      iframe
      ipureintro
      intro h
      simp [interface.mkOk] at h
    · try rw [hv]
      wp_auto
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk7⟩
      ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk7]
      iapply HΦ
      iunfold qpPmSingleFields
      iframe
      ipureintro
      intro _
      rfl
  · wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk7⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk7]
    iapply HΦ
    iunfold qpPmSingleFields
    iframe
    ipureintro
    intro _
    have he : e = [] := by
      have : e.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑e.length)›; word
      exact List.eq_nil_of_length_eq_zero this
    subst he
    rfl

end proof

end EtcdGrove
end Perennial
