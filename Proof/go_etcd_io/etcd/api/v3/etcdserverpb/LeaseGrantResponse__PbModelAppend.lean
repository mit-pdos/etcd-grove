/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseGrantResponse__PbModelAppend.lean`: for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes); then `ID`, `TTL` (tag and
varint, if non-zero), `Error` (tag, length and bytes, if non-empty; its UTF-8 check passes: the premise), then
the unknown fields; `leaseGrantRespEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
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

theorem leaseGrantRespSubFresh_hdr2 (ph : Loc) (h : HdrC) (x y : w64) (e u : List w8) (fr : Bool) :
    (if fr then leaseGrantRespSubFresh (GF := GF) ph ⟨some h, x, y, e, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseGrantRespSubFresh; iintro H; iexact H

instance leaseGrantResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem leaseGrantResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseGrantResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG)) :
    LeaseGrantResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hutf hbnd
  wp_start as ⟨HH, HI, HT, HE, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨_ | h, x, y, e, u⟩
  all_goals simp only [optHdr, leaseGrantRespSize, optLenSize, Option.map] at hbnd hutf ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := leaseGrantRespSubFresh_hdr2 ph _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold hdrRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `ID`, `TTL`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Error` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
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
    rw [leaseGrantRespEnc_unfold]
    simp only []
    try rw [leaseGrantResp_uint_nat_of_sint _ _ hk1]
    try (have hx : ¬ x = 0 := by assumption
         rw [if_neg hx])
    try (have hy : ¬ y = 0 := by assumption
         rw [if_neg hy])
    try (have he : ¬ e = [] := by
           have : e.length ≠ 0 := by (clear_props_except [Hsl0, Hif]; word)
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he])
    try (have he : e = [] := by
           have : e.length = 0 := by (clear_props_except [Hsl0, Hif]; word)
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    try rw [if_pos (by assumption)]
    try rw [if_pos (by assumption)]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specFail`: at any content, `nil` only for a valid UTF-8 `error` (`wp_proof`'s code path, a failing
check returning at once). -/
theorem LeaseGrantResponse.PbModelAppend.wp_proofFail
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG)) :
    LeaseGrantResponse.PbModelAppend.specFail (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hbnd
  wp_start as ⟨HH, HI, HT, HE, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨_ | h, x, y, e, u⟩
  all_goals simp only [optHdr, leaseGrantRespSize, optLenSize, Option.map] at hbnd ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := leaseGrantRespSubFresh_hdr2 ph _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold hdrRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `ID`, `TTL`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Error` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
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
    first
    | assumption
    | rfl
    | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
       subst he; rfl)

/-! ## At every size (`specExact`): the same path, a sub-message's size known only once compared with what was appended -/

set_option maxHeartbeats 400000000 in
theorem LeaseGrantResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG)) :
    LeaseGrantResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl
  wp_start as ⟨HH, HI, HT, HE, #Hh, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨_ | h, x, y, e, u⟩
  all_goals simp only [optHdr, Option.map]
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold hdrRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = hdrSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `ID`, `TTL`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `Error` (valid UTF-8: the check passes)
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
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
    iframe HH HI HT HE HU HUs
    iintro -
    rw [leaseGrantRespEnc_unfold]
    simp only []
    try rw [← hkv1, leaseGrantResp_uint_nat_of_sint _ _ hk1]
    try (have hx : ¬ x = 0 := by assumption
         rw [if_neg hx])
    try (have hy : ¬ y = 0 := by assumption
         rw [if_neg hy])
    try (have he : ¬ e = [] := by
           have : e.length ≠ 0 := by (clear_props_except [Hsl0, Hif]; word)
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he])
    try (have he : e = [] := by
           have : e.length = 0 := by (clear_props_except [Hsl0, Hif]; word)
           exact List.eq_nil_of_length_eq_zero this
         rw [if_pos he])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    try rw [if_pos (by assumption)]
    try rw [if_pos (by assumption)]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl]
    isplitl [Hb]
    · iexact Hb
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    first
      | trivial
      | assumption
      | (have he : e = [] := List.eq_nil_of_length_eq_zero (by word)
         subst he; rfl)

end proof

end EtcdGrove
end Perennial
