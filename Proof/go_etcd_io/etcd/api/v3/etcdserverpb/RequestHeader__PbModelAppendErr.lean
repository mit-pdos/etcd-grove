/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestHeader__PbModelAppendErr.lean`: `ID`, if set; then
`Username`, not empty since the empty string is valid UTF-8, whose check fails.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelAppendErr
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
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
theorem RequestHeader.PbModelAppend.wp_proofErr
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    RequestHeader.PbModelAppend.specErr (GF := GF) (hG := hG) := by
  intro l c b bs cached hbad _
  wp_start as ⟨#Hro, -, Hb, Hcap⟩
  iunfold reqHeaderRoC at Hro
  icases Hro with ⟨%Hl, #Hc, -, -⟩
  iunfold reqHeaderCells at Hc
  iunfold reqHeaderFields at Hc
  icases Hc with ⟨#HN, #HP, -⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨e, w, a, u⟩
  simp only [reqHeaderStrOk] at hbad ⊢
  have hv : models_lab.pbcodec.utf8Valid w = false := by simpa using hbad
  have hne : w.length ≠ 0 := by
    intro h; rw [List.eq_nil_of_length_eq_zero h] at hv; simp [models_lab.pbcodec.utf8Valid] at hv
  -- `ID`
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Username`: not empty, and not valid UTF-8
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_if_destruct
    · wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b6 ⟨Hb, Hcap, Hk6⟩
      ihave Hkp := sliceKeep_trans b _ b6 Hwf.1 $$ [$Hkp $Hk6]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b7 ⟨Hb, Hcap, Hk7⟩
      ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk7]
      wp_apply wp_ValidString
      rw [hv]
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
    · exfalso
      have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑w.length)›
      word

end proof

end EtcdGrove
end Perennial
