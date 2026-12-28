/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeStreamResponse__PbModelAppend.lean`: for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes), then the unknown
fields; `rangeStreamRespEnc_unfold`. The frozen `RangeResponse` is appended through its frozen object
(`rangeStreamResp_rrAppendRo`, a copy of `ResponseOp__PbModelAppend.lean`'s `rangeRespAppendRo`: a proof file
imports no proof file).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseFresh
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

theorem rangeStreamRespSubFresh_rr2g (ph : Loc) (h : RangeRespC) (u : List w8) (fr : Bool) :
    (if fr then rangeStreamRespSubFresh (GF := GF) ph ⟨some h, u⟩ else True) ⊢
      (if fr then guardF (rangeRespSize h) (rangeRespFresh ph h) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeStreamRespSubFresh; iintro H; iexact H

theorem rangeStreamRespSubFresh_rr2 (ph : Loc) (h : RangeRespC) (u : List w8) (fr : Bool)
    (hsz : rangeRespSize h < 2 ^ 63) :
    (if fr then rangeStreamRespSubFresh (GF := GF) ph ⟨some h, u⟩ else True) ⊢
      (if fr then rangeRespFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeStreamRespSubFresh; iintro H; iapply (guardF_elim _ _ hsz); iexact H

instance rangeStreamResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem rangeStreamResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

theorem rangeStreamRespAp_bound (bs : List w8) (S U : Nat) (k : w64) (hk : sint.Z k = S)
    (hb : bs.length + (1 + varintSize S + S + U) < 2 ^ 48) :
    (bs ++ Wire.tag 1 2 ++ varintEnc (uint.nat k)).length + S < 2 ^ 48 := by
  rw [rangeStreamResp_uint_nat_of_sint _ _ hk]
  have := Wire.tag_length_small 1 2 (by decide)
  simp only [List.length_append, this]
  unfold varintSize at hb
  omega

set_option goose.wp.extras true

/-- A frozen `RangeResponse` appended (`ResponseOp__PbModelAppend.lean`'s `rangeRespAppendRo`). -/
theorem rangeStreamResp_rrAppendRo (wp_Append : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG)) (q : Loc)
    (r : RangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool) (hb : bs.length + rangeRespSize r < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespRoC (GF := GF) q r ∗
        (if cached then rangeRespFresh q r else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (bs ++ rangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }} := by
  wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold rangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold rangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HK, #HS, #HM, #HC, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave #Hsf : (if cached then rangeRespSubFresh ph ps r else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      ihave #X := rangeRespFresh_subG q r ph ss ps $$ HH HK HS Hfr
      iexact X
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq hb)
    $$ [$Hpkg $HH $HK $HS $HM $HC $Hh $Hks $Hsf $HU $HUs $Hb $Hcap] as %b' ⟨-, -, -, -, -, -, -, Hb, Hcap, Hk⟩
  iapply HΦ
  iframe

set_option maxHeartbeats 400000000 in
theorem RangeStreamResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RRSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RRAppend : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG)) :
    RangeStreamResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl hbnd
  wp_start as ⟨HH, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨_ | h, u⟩
  all_goals simp only [optRangeResp, rangeStreamRespSize, optLenSize, Option.map] at hbnd ⊢
  -- `RangeResponse`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold rangeRespRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := rangeStreamRespSubFresh_rr2 ph h u cached (by omega) $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_RRSize ph h cached cached (fun h _ => h)) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = rangeRespSize h := Hk1 (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       wp_apply (rangeStreamResp_rrAppendRo wp_RRAppend ph h b2 _ cached
           (rangeStreamRespAp_bound bs _ u.length k1 hk1 (by omega)))
         $$ [$Hpkg $Hh $Hhf $Hb $Hcap] as %b3 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (rangeRespEnc h).length = rangeRespSize h := by exact rangeRespEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       all_goals first
         | (exfalso; word)
         | (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [rangeStreamRespEnc_unfold]
    simp only []
    try rw [rangeStreamResp_uint_nat_of_sint _ _ hk1]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

/-- A frozen `RangeResponse` appended, at every size (`ResponseOp__PbModelAppend.lean`'s `rangeRespAppendRoX`). -/
theorem rangeStreamResp_rrAppendRoX (wp_Append : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) (q : Loc)
    (r : RangeRespC) (b : GoSlice) (bs : List w8) (cached : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ rangeRespRoC (GF := GF) q r ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (q @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelAppend"))
        (Val #b)) (Val #cached))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ rangeRespEnc r) ∗ ownSliceCap w8 b' (DFrac.own 1)) }} := by
  wp_start_folded as ⟨#Hro, Hb, Hcap⟩
  iunfold rangeRespRoC at Hro
  icases Hro with ⟨%Hq, #Hc, #Hpb, -⟩
  iunfold rangeRespSubs at Hc
  icases Hc with ⟨%ph, %ss, %ps, #HH, #HK, #HS, #HM, #HC, #Hh, #Hks⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  wp_apply (wp_Append q DFrac.discard DFrac.discard DFrac.discard ph ss ps us r b bs cached Hq)
    $$ [$Hpkg $HH $HK $HS $HM $HC $Hh $Hks $HU $HUs $Hb $Hcap] as %b' %err ⟨-, -, -, -, -, -, -, Hr⟩
  iapply HΦ
  iexact Hr

set_option maxHeartbeats 400000000 in
/-- The append at every size: the size check after the sub-message makes its length prefix right. -/
theorem RangeStreamResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_RRSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RRAppendX : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    RangeStreamResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du ph us c b bs cached Hl
  wp_start as ⟨HH, #Hh, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  rcases c with ⟨_ | h, u⟩
  · simp only [optRangeResp]
    icases Hh with %Hph
    subst Hph
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HH HU HUs
    iintro -
    rw [rangeStreamRespEnc_unfold]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe
  · simp only [optRangeResp]
    ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
    · iunfold rangeRespRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
    ihave #Hhg := rangeStreamRespSubFresh_rr2g ph h u cached $$ Hsf
    ihave #Hhf := guardF_ite cached (rangeRespSize h) (rangeRespFresh ph h) $$ Hhg
    try wp_auto
    try simp only [decide_eq_false Hphn, Bool.not_false]
    try wp_auto
    wp_apply (wp_RRSize ph h cached (cached && decide (rangeRespSize h < 2 ^ 63)) (fun h h' => guardFr h h'))
      $$ [$Hpkg $Hh $Hhf] as %k ⟨-, -⟩
    obtain ⟨kv, hkv⟩ : ∃ x, x = k := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    wp_apply (rangeStreamResp_rrAppendRoX wp_RRAppendX ph h b2 _ cached) $$ [$Hpkg $Hh $Hb $Hcap] as %b3 %err Hr
    rcases err with i | _
    · try wp_auto
      iapply HΦ
      iframe
      iintro %He
      cases He
    ihave ⟨Hb, Hcap⟩ := Hr $$ []
    · ipureintro; rfl
    try wp_auto
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (rangeRespEnc h).length = rangeRespSize h := rangeRespEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk : sint.Z kv = rangeRespSize h := by
      clear_props_except? [hkv, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    all_goals (try wp_auto)
    try wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs⟩
    try wp_auto
    iapply HΦ
    iframe HH HU HUs
    iintro -
    rw [rangeStreamRespEnc_unfold]
    rw [← hkv, rangeStreamResp_uint_nat_of_sint _ _ hk]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
