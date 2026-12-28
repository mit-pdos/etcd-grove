/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelAppend.lean`: `Name`, `Password`
(tag, length and bytes, if non-empty; their UTF-8 checks pass: the premise), then `Options` if present: its size
(`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length prefix, its encoding (its
`PbModelAppend`, of that length: the size check passes), then `HashedPassword` (as the other strings), then the
unknown fields; `authUserAddReqEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelAppend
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

theorem authUserAddReqSubFresh_uao2 (ph : Loc) (h : UserAddOptsC) (n w e u : List w8) (fr : Bool) :
    (if fr then authUserAddReqSubFresh (GF := GF) ph ⟨n, w, some h, e, u⟩ else True) ⊢
      (if fr then userAddOptsFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authUserAddReqSubFresh; iintro H; iexact H

instance authUserAddReq_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem authUserAddReqSubFresh_uao3 (ph : Loc) (c : AuthUserAddReqC) (h : UserAddOptsC) (hc : c.options = some h)
    (fr : Bool) :
    (if fr then authUserAddReqSubFresh (GF := GF) ph c else True) ⊢
      (if fr then userAddOptsFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authUserAddReqSubFresh; rw [hc]

theorem authUserAddReq_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_UaoAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hm hbnd
  wp_start as ⟨HN, HW, HH, HE, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have hn4 : uint.nat (W64 4) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨hn8, hw8, he8⟩ := hm
  -- `Name` (valid UTF-8: the check passes); each field's bytes joined (`wp_join`) into the bytes so far
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "HN" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"Name"] ↦{dq} c.name ∗
      "Hb" ∷ bc ↦* (bs ++
          (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m cached b HN Hb Hcap Hkp] as ⟨%bc1, m, cached, b, HN, Hb, Hcap, Hkp⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
         wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
         wp_apply wp_ValidString
         rw [hn8]
         try wp_auto
         wp_join_done
         iexists _
         have he : ¬ c.name = [] := by
           have : c.name.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he]
         simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4]
         iframe
         try iexact Hkp)
      | (try wp_auto
         wp_join_done
         iexists _
         have he : c.name = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he]
         simp only [List.append_nil]
         iframe
         try iexact Hkp)
  -- `Password` (valid UTF-8: the check passes)
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "HW" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"Password"] ↦{dq} c.password ∗
      "Hb" ∷ bc ↦* (bs ++
          (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
          (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m cached b HW Hb Hcap Hkp] as ⟨%bc2, m, cached, b, HW, Hb, Hcap, Hkp⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
         wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
         wp_apply wp_ValidString
         rw [hw8]
         try wp_auto
         wp_join_done
         iexists _
         have he : ¬ c.password = [] := by
           have : c.password.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he]
         simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4]
         iframe
         try iexact Hkp)
      | (try wp_auto
         wp_join_done
         iexists _
         have he : c.password = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he]
         simp only [List.append_nil, List.append_assoc]
         iframe
         try iexact Hkp)
  -- `Options`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "HH" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦{dq} ph ∗
      "Hb" ∷ bc ↦* (bs ++
          (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
          (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
          (match c.options with
            | none => [] | some o => Wire.tag 3 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m cached b HH Hb Hcap Hkp] as ⟨%bc3, m, cached, b, HH, Hb, Hcap, Hkp⟩
  · cases hcx : c.options with
    | none =>
      ihave %Hph : ⌜ph = null⌝ $$ [Hh]
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      subst Hph
      try wp_auto
      wp_join_done
      iexists _
      simp only [List.append_nil]
      iframe
      try iexact Hkp
    | some h =>
      ihave #Hx : userAddOptsRoC ph h $$ [Hh]
      · try rw [hcx]
        iunfold optUao at Hh; iexact Hh
      ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hx]
      · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hhf := authUserAddReqSubFresh_uao3 ph c h hcx cached $$ Hsf
      have hbnd' := hbnd
      simp only [authUserAddReqSize, hcx, EtcdPb.optLenSize, Option.map] at hbnd'
      try wp_auto
      try simp only [decide_eq_false Hphn, Bool.not_false]
      try wp_auto
      wp_apply (wp_UaoSize ph h cached cached) $$ [$Hpkg $Hx $Hhf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = userAddOptsSize h := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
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
      wp_apply (wp_UaoAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (userAddOptsEnc h).length = userAddOptsSize h := by exact userAddOptsEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [hbnd, Hwf, Hbl, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
        | (try wp_auto
           wp_join_done
           iexists _
           rw [authUserAddReq_uint_nat_of_sint _ _ hk1]
           simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4]
           iframe
           try iexact Hkp)
  -- `HashedPassword` (valid UTF-8: the check passes)
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "HE" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"HashedPassword"] ↦{dq} c.hashedPassword ∗
      "Hb" ∷ bc ↦* (bs ++
          (if c.name = [] then [] else Wire.tag 1 2 ++ (varintEnc c.name.length ++ c.name)) ++
          (if c.password = [] then [] else Wire.tag 2 2 ++ (varintEnc c.password.length ++ c.password)) ++
          (match c.options with
            | none => [] | some o => Wire.tag 3 2 ++ (varintEnc (userAddOptsSize o) ++ userAddOptsEnc o)) ++
          (if c.hashedPassword = [] then [] else
            Wire.tag 4 2 ++ (varintEnc c.hashedPassword.length ++ c.hashedPassword))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hkp" ∷ sliceKeep w8 b bc)
    at next with [m cached b HE Hb Hcap Hkp] as ⟨%bc4, m, cached, b, HE, Hb, Hcap, Hkp⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
         wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
         wp_apply wp_ValidString
         rw [he8]
         try wp_auto
         wp_join_done
         iexists _
         have he : ¬ c.hashedPassword = [] := by
           have : c.hashedPassword.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he]
         simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4]
         iframe
         try iexact Hkp)
      | (try wp_auto
         wp_join_done
         iexists _
         have he : c.hashedPassword = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he]
         simp only [List.append_nil, List.append_assoc]
         iframe
         try iexact Hkp)
  -- the unknown fields, then the result
  try wp_auto
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
  iapply HΦ
  rw [authUserAddReqEnc_unfold]
  simp only [List.append_assoc]
  iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only if the strings are valid UTF-8 (`wp_proof`'s code path, a
failing check returning at once). -/
theorem AuthUserAddRequest.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_UaoAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hbnd
  wp_start as ⟨HN, HW, HH, HE, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨n, w, _ | h, e, u⟩
  all_goals simp only [optUao, authUserAddReqSize, EtcdPb.optLenSize, Option.map] at hbnd ⊢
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
  -- `Password` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv1 : models_lab.pbcodec.utf8Valid w <;> (try rw [hv1]) <;> try wp_auto))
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
  -- `Options`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold userAddOptsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := authUserAddReqSubFresh_uao2 ph _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_UaoSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = userAddOptsSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold userAddOptsRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold userAddOptsCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_UaoAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (userAddOptsEnc h).length = userAddOptsSize h := by exact userAddOptsEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, hbnd, Hsl0, Hif, Hsl1, hk1, hlen, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- `HashedPassword` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv2 : models_lab.pbcodec.utf8Valid e <;> (try rw [hv2]) <;> try wp_auto))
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
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iframe
    ipureintro
    intro _
    simp only [authUserAddReqStrOk]
    refine ⟨?_, ?_, ?_⟩
    · first
      | exact hv0
      | (have he : n = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)
    · first
      | exact hv1
      | (have he : w = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)
    · first
      | exact hv2
      | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)

set_option maxHeartbeats 400000000 in
/-- `specExact`: `wp_proofFail`'s path, the sub-message's size known only once compared with what was appended. -/
theorem AuthUserAddRequest.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_UaoAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl
  wp_start as ⟨HN, HW, HH, HE, #Hh, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨n, w, _ | h, e, u⟩
  all_goals simp only [optUao, authUserAddReqSize, EtcdPb.optLenSize, Option.map] at ⊢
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
  -- `Password` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv1 : models_lab.pbcodec.utf8Valid w <;> (try rw [hv1]) <;> try wp_auto))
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
  -- `Options`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold userAddOptsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_UaoSize ph h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold userAddOptsRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold userAddOptsCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_UaoAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (userAddOptsEnc h).length = userAddOptsSize h := by exact userAddOptsEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = userAddOptsSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `HashedPassword` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  wp_apply wp_ValidString
                  cases hv2 : models_lab.pbcodec.utf8Valid e <;> (try rw [hv2]) <;> try wp_auto))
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
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    iapply HΦ
    iframe HN HW HH HE HU HUs
    iintro -
    rw [authUserAddReqEnc_unfold]
    simp only []
    try rw [← hkv1, authUserAddReq_uint_nat_of_sint _ _ hk1]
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
    have hsw : models_lab.pbcodec.utf8Valid w = true := by
      first
        | exact hv1
        | (have he : w = [] := List.eq_nil_of_length_eq_zero (by word)
           subst he; rfl)
    first
      | (have hv := hv1
         have hne : ¬ w = [] := by
           have : w.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hne])
      | (have he : w = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he])
    have hse : models_lab.pbcodec.utf8Valid e = true := by
      first
        | exact hv2
        | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
           subst he; rfl)
    first
      | (have hv := hv2
         have hne : ¬ e = [] := by
           have : e.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg hne])
      | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he])
    try simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 1) = 1 from rfl]
    isplitl [Hb]
    · iexact Hb
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    exact ⟨hsn, hsw, hse⟩

end proof

end EtcdGrove
end Perennial
