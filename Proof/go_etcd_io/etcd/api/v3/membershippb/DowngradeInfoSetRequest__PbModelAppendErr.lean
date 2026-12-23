/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/DowngradeInfoSetRequest__PbModelAppendErr.lean`: each string, if not empty, is appended
and checked; the first that is not valid UTF-8 returns the error, and one is not.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelAppendErr
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 20000000 in
theorem DowngradeInfoSetRequest.PbModelAppend.wp_proofErr
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    DowngradeInfoSetRequest.PbModelAppend.specErr (GF := GF) (hG := hG) := by
  intro l c b bs cached hbad _
  simp only [downgradeInfoSetReqStrOk] at hbad
  wp_start as ⟨#Hro, -, Hb, Hcap⟩
  iunfold downgradeInfoSetReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, -, -⟩
  iunfold downgradeInfoSetReqCells at Hc
  iunfold downgradeInfoSetReqFields at Hc
  icases Hc with ⟨#HF0, #HF1⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Enabled`
  obtain ⟨en, hen⟩ : ∃ en, c.enabled = en := ⟨_, rfl⟩
  rw [hen]
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_EncodeBool
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Ver`: checked if not empty; the error if it is not valid UTF-8
  all_goals (
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_if_destruct
    focus (
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      wp_apply wp_ValidString
      cases hv1 : models_lab.pbcodec.utf8Valid c.ver
      · try rw [hv1]
        wp_auto
        wp_alloc pe as Hpe
        imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hpe with #Hpe
        try wp_auto
        iapply HΦ
        isplitl [Hb Hcap]
        · iexists _; iframe
        iframe Hkp
        iunfold pbUtf8Err
        iexists pe
        iframe Hpe
        itrivial
      try rw [hv1]
      try wp_auto)
    rotate_right 1
    focus
      have hv1 : models_lab.pbcodec.utf8Valid c.ver = true := by
        rw [List.eq_nil_of_length_eq_zero (show c.ver.length = 0 by word)]; rfl)
  all_goals exact absurd hv1 hbad

end proof

end EtcdGrove
end Perennial
