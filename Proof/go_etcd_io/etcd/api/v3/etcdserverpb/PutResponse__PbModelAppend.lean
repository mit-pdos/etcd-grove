/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutResponse__PbModelAppend.lean`: for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes), then the unknown
fields; `putRespEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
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

theorem putRespSubFresh_hdr2 (ph pk : Loc) (h : HdrC) (ok : Option KvC) (u : List w8) (fr : Bool) :
    (if fr then putRespSubFresh (GF := GF) ph pk ⟨some h, ok, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold putRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem putRespSubFresh_kv2 (ph pk : Loc) (oh : Option HdrC) (k : KvC) (u : List w8) (fr : Bool) :
    (if fr then putRespSubFresh (GF := GF) ph pk ⟨oh, some k, u⟩ else True) ⊢
      (if fr then kvFresh pk k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold putRespSubFresh; iintro ⟨-, H⟩; iexact H

instance ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem PutResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PutResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du ph pk us c b bs cached Hl hbnd
  wp_start as ⟨HH, HP, #Hh, #Hk, #Hsf, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨_ | h, _ | k, u⟩
  all_goals simp only [optHdr, optKv, putRespSize, optLenSize, Option.map] at hbnd ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := putRespSubFresh_hdr2 ph _ _ _ _ cached $$ Hsf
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
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `PrevKv`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pk ≠ null⌝ $$ [Hk]
       · iunfold kvRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hkf := putRespSubFresh_kv2 _ pk _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pk k cached cached) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, -⟩
       have hk2 : sint.Z k2 = kvSize k := Hk2 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold kvRoC at Hk
       icases Hk with ⟨-, #Hkc, #Hkpb, -⟩
       iunfold kvCells at Hkc
       icases Hkc with ⟨%kks, %kvs, #Hkfl, #Hkk, #Hkv⟩
       iunfold pbMsg at Hkpb
       icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
       wp_apply (wp_KvAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus k b2 _ cached Hpkn)
         $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc k).length = kvSize k := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk2, hlen, Hb4l, Hb5l, Hif, hk1, Hb2l, Hb3l]; word))
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [putRespEnc_unfold]
    simp only []
    try rw [uint_nat_of_sint _ _ hk1]
    try rw [uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specExact`: the same path, the sub-messages' sizes known only once compared with what was appended. -/
theorem PutResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du ph pk us c b bs cached Hl
  wp_start as ⟨HH, HP, #Hh, #Hk, HU, HUs, Hb, Hcap⟩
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
  rcases c with ⟨_ | h, _ | k, u⟩
  all_goals simp only [optHdr, optKv]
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
  -- `PrevKv`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pk ≠ null⌝ $$ [Hk]
       · iunfold kvRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pk k cached false) $$ [$Hpkg $Hk] as %k2 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv2, hkv2⟩ : ∃ x, x = k2 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb4l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold kvRoC at Hk
       icases Hk with ⟨-, #Hkc, #Hkpb, -⟩
       iunfold kvCells at Hkc
       icases Hkc with ⟨%kks, %kvs, #Hkfl, #Hkk, #Hkv⟩
       iunfold pbMsg at Hkpb
       icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
       wp_apply (wp_KvAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus k b2 _ cached Hpkn)
         $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc k).length = kvSize k := by first | exact hdrEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk2 : sint.Z kv2 = kvSize k := by
         clear_props_except? [hkv2, Hwf, Hbl, hlen, Hb4l, Hb5l, Hif]; word
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    iframe HH HP HU HUs
    iintro -
    rw [putRespEnc_unfold]
    simp only []
    try rw [← hkv1, uint_nat_of_sint _ _ hk1]
    try rw [← hkv2, uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
