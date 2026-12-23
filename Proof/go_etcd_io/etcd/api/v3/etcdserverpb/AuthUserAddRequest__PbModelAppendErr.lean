/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelAppendErr.lean`: each string, if not empty, is appended
and checked; the first that is not valid UTF-8 returns the error, and one is not. `Options`, before
`HashedPassword`, holds no string: its append returns `nil`, and as many bytes as its size.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelAppendErr
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelAppend
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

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
theorem AuthUserAddRequest.PbModelAppend.wp_proofErr
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_UaoAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelAppend.specErr (GF := GF) (hG := hG) := by
  intro l c b bs cached hbad hbnd
  simp only [authUserAddReqStrOk] at hbad
  wp_start as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold authUserAddReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, -, -⟩
  iunfold authUserAddReqSubs at Hc
  icases Hc with ⟨%po, #HF0, #HF1, #HFo, #HF2, #Hh⟩
  ihave #Hsf : (if cached then authUserAddReqSubFresh (GF := GF) po c else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      iunfold authUserAddReqFresh at Hfr
      icases Hfr with ⟨-, %po', #HP', #Hsf⟩
      ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HFo HP'
      subst e1
      iexact Hsf
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Name`: checked if not empty; the error if it is not valid UTF-8
  all_goals (
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_if_destruct
    focus (
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      wp_apply wp_ValidString
      cases hv0 : models_lab.pbcodec.utf8Valid c.name
      · try rw [hv0]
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
      try rw [hv0]
      try wp_auto)
    rotate_right 1
    focus
      have hv0 : models_lab.pbcodec.utf8Valid c.name = true := by
        rw [List.eq_nil_of_length_eq_zero (show c.name.length = 0 by word)]; rfl)
  -- `Password`: checked if not empty; the error if it is not valid UTF-8
  all_goals (
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_if_destruct
    focus (
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      wp_apply wp_ValidString
      cases hv1 : models_lab.pbcodec.utf8Valid c.password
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
      have hv1 : models_lab.pbcodec.utf8Valid c.password = true := by
        rw [List.eq_nil_of_length_eq_zero (show c.password.length = 0 by word)]; rfl)
  -- `Options`: no string, so `nil`, and its bytes as many as its size
  all_goals (
    rcases hcx : c.options with _ | h
    focus
      ihave %Hph : ⌜po = null⌝ $$ []
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      subst Hph
      try wp_auto
    rotate_right 1
    focus
      ihave #Hx : userAddOptsRoC po h $$ []
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      ihave %Hphn : ⌜po ≠ null⌝ $$ []
      · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hhf : (if cached then userAddOptsFresh (GF := GF) po h else True) $$ []
      · cases cached
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]
          iunfold authUserAddReqSubFresh at Hsf
          rw [hcx]
          iexact Hsf
      have hbnd' := hbnd
      simp only [authUserAddReqSize, hcx, EtcdPb.optLenSize, Option.map] at hbnd'
      try wp_auto
      try simp only [decide_eq_false Hphn, Bool.not_false]
      try wp_auto
      wp_apply (wp_UaoSize po h cached cached) $$ [$Hpkg $Hx $Hhf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = userAddOptsSize h := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      iunfold userAddOptsRoC at Hx
      icases Hx with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold userAddOptsCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_UaoAppend po DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (userAddOptsEnc h).length = userAddOptsSize h := by exact userAddOptsEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except [Hwf, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
      try wp_auto)
  -- `HashedPassword`: checked if not empty; the error if it is not valid UTF-8
  all_goals (
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_if_destruct
    focus (
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
      ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
      ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
      wp_apply wp_ValidString
      cases hv2 : models_lab.pbcodec.utf8Valid c.hashedPassword
      · try rw [hv2]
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
      try rw [hv2]
      try wp_auto)
    rotate_right 1
    focus
      have hv2 : models_lab.pbcodec.utf8Valid c.hashedPassword = true := by
        rw [List.eq_nil_of_length_eq_zero (show c.hashedPassword.length = 0 by word)]; rfl)
  all_goals exact absurd ⟨hv0, hv1, hv2⟩ hbad

end proof

end EtcdGrove
end Perennial
