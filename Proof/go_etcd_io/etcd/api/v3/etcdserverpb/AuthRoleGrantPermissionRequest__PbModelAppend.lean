/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleGrantPermissionRequest__PbModelAppend.lean`: `Name`
(tag, length and bytes, if non-empty; its UTF-8 check passes: the premise), then `Perm` if present: its size
(`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length prefix, its encoding (its
`PbModelAppend` over its frozen fields and bytes, of that length: the size check passes), then the
unknown fields; `authRoleGrantPermissionReqEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem authRoleGrantPermissionReqSubFresh_grPerm2 (ph : Loc) (h : PermC) (n u : List w8) (fr : Bool) :
    (if fr then authRoleGrantPermissionReqSubFresh (GF := GF) ph ⟨n, some h, u⟩ else True) ⊢
      (if fr then permFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authRoleGrantPermissionReqSubFresh; iintro H; iexact H

instance authRoleGrantPermissionReq_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem authRoleGrantPermissionReq_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthRoleGrantPermissionRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_GrPermSize : Permission.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_GrPermAppend : Permission.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthRoleGrantPermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hm hbnd
  wp_start as ⟨HN, HH, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hn8 := hm
  rcases c with ⟨n, _ | h, u⟩
  all_goals simp only [optGrPerm, authRoleGrantPermissionReqSize, authRoleGrantPermissionReqStrOk, EtcdPb.optLenSize, Option.map] at hbnd hn8 ⊢
  -- `Name` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  rw [hn8]
                  try wp_auto))
  -- `Perm`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold permRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := authRoleGrantPermissionReqSubFresh_grPerm2 ph _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_GrPermSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = permSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold permRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold permCells at Hhc
       icases Hhc with ⟨%hs2, %hs3, #Hhf, #HhB2, #HhB3⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_GrPermAppend ph DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs2 hs3 hus h b2 _
           cached Hphn)
         $$ [$Hhf $HhB2 $HhB3 $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (permEnc h).length = permSize h := by exact permEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, hbnd, Hsl0, Hif, hk1, hlen, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [authRoleGrantPermissionReqEnc_unfold]
    simp only []
    try rw [authRoleGrantPermissionReq_uint_nat_of_sint _ _ hk1]
    try (have hne : ¬ n = [] := by
           have : n.length ≠ 0 := by (clear_props_except [Hsl0, Hif]; word)
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hne])
    try (have he : n = [] := by
           have : n.length = 0 := by (clear_props_except [Hsl0, Hif]; word)
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    try rw [if_pos (by assumption)]
    try rw [if_pos (by assumption)]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 1) = 1 from rfl]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the strings are valid UTF-8 (`wp_proof`'s code path, a
failing check returning at once). -/
theorem AuthRoleGrantPermissionRequest.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_GrPermSize : Permission.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_GrPermAppend : Permission.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthRoleGrantPermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hbnd
  wp_start as ⟨HN, HH, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨n, _ | h, u⟩
  all_goals simp only [optGrPerm, authRoleGrantPermissionReqSize, authRoleGrantPermissionReqStrOk, EtcdPb.optLenSize, Option.map] at hbnd ⊢
  -- `Name` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv0 : models_lab.pbcodec.utf8Valid n <;> (try rw [hv0]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iframe
       ipureintro
       intro h
       simp [interface.mkOk] at h
       done)
    | skip)
  -- `Perm`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold permRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := authRoleGrantPermissionReqSubFresh_grPerm2 ph _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_GrPermSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = permSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold permRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold permCells at Hhc
       icases Hhc with ⟨%hs2, %hs3, #Hhf, #HhB2, #HhB3⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_GrPermAppend ph DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs2 hs3 hus h b2 _
           cached Hphn)
         $$ [$Hhf $HhB2 $HhB3 $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (permEnc h).length = permSize h := by exact permEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, hbnd, Hsl0, Hif, hk1, hlen, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iframe
    try (try ipureintro
         intro _
         try simp only [authRoleGrantPermissionReqStrOk]
         first
           | rfl
           | trivial
           | exact hv0
           | (have he : n = [] := List.eq_nil_of_length_eq_zero (by word)
              subst he; try rfl))
    try (iclear ∗
         ipureintro
         intro _
         first | rfl | trivial)

set_option maxHeartbeats 400000000 in
/-- `specExact`: `wp_proofFail`'s path, the sub-message's size known only once compared with what was appended. -/
theorem AuthRoleGrantPermissionRequest.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_GrPermSize : Permission.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_GrPermAppend : Permission.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthRoleGrantPermissionRequest.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl
  wp_start as ⟨HN, HH, #Hh, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨n, _ | h, u⟩
  all_goals simp only [optGrPerm, authRoleGrantPermissionReqSize, authRoleGrantPermissionReqStrOk, EtcdPb.optLenSize, Option.map] at ⊢
  -- `Name` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv0 : models_lab.pbcodec.utf8Valid n <;> (try rw [hv0]) <;> try wp_auto))
  -- a failing check: the error, at once
  all_goals (first
    | (wp_alloc pe as Hpe
       try wp_auto
       iapply HΦ
       iframe
       iintro %h
       simp [interface.mkOk] at h
       done)
    | skip)
  -- `Perm`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold permRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_GrPermSize ph h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold permRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold permCells at Hhc
       icases Hhc with ⟨%hs2, %hs3, #Hhf, #HhB2, #HhB3⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_GrPermAppend ph DFrac.discard DFrac.discard DFrac.discard DFrac.discard hs2 hs3 hus h b2 _
           cached Hphn)
         $$ [$Hhf $HhB2 $HhB3 $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (permEnc h).length = permSize h := by exact permEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = permSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    iapply HΦ
    iframe HN HH HU HUs
    iintro -
    rw [authRoleGrantPermissionReqEnc_unfold]
    simp only []
    try rw [← hkv1, authRoleGrantPermissionReq_uint_nat_of_sint _ _ hk1]
    have hsn : models_lab.pbcodec.utf8Valid n = true := by
      first
        | exact hv0
        | (have he : n = [] := List.eq_nil_of_length_eq_zero (by word)
           subst he; rfl)
    first
      | (have hv := hv0
         have hne : ¬ n = [] := by
           have : n.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hne])
      | (have he : n = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he])
    try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 1) = 1 from rfl]
    isplitl [Hb]
    · iexact Hb
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    first | exact hsn | trivial

end proof

end EtcdGrove
end Perennial
