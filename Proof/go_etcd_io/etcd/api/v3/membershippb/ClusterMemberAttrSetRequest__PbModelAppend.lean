/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelAppend.lean`: `Member_ID`
(tag and varint, if non-zero), then `MemberAttributes` if present (its strings UTF-8: the premise): its size
(`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length prefix, its encoding (its
`PbModelAppend` over its frozen fields and bytes, of that length: the size check passes), then the
unknown fields; `clusterMemberAttrSetReqEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Net.Proof.models_lab.pbcodec.WireDefs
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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem clusterMemberAttrSetReqSubFresh_attrs2 (ph : Loc) (h : AttrsC) (n : w64) (u : List w8) (fr : Bool) :
    (if fr then clusterMemberAttrSetReqSubFresh (GF := GF) ph ⟨n, some h, u⟩ else True) ⊢
      (if fr then attrsFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold clusterMemberAttrSetReqSubFresh; iintro H; iexact H

instance clusterMemberAttrSetReq_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem clusterMemberAttrSetReq_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem ClusterMemberAttrSetRequest.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AttrsSize : Attributes.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AttrsAppend : Attributes.PbModelAppend.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelAppend.spec (GF := GF) (hG := hG) := by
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
  rcases c with ⟨n, _ | h, u⟩
  all_goals simp only [optAttributes, clusterMemberAttrSetReqSize, EtcdPb.optLenSize, Option.map] at hbnd ⊢
  -- `Member_ID`
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `MemberAttributes` (its strings UTF-8: the premise)
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold attrsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := clusterMemberAttrSetReqSubFresh_attrs2 ph _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_AttrsSize ph h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = attrsSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold attrsRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold attrsCells at Hhc
       icases Hhc with ⟨%hs1, #Hhf, #HhB1⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_AttrsAppend ph DFrac.discard DFrac.discard DFrac.discard hs1 hus h b2 _
           cached Hphn (hm h rfl))
         $$ [$Hhf $HhB1 $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (attrsEnc h).length = attrsSize h := by exact attrsEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except? [Hwf, Hbl, hbnd, hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [clusterMemberAttrSetReqEnc_unfold]
    simp only []
    try rw [clusterMemberAttrSetReq_uint_nat_of_sint _ _ hk1]
    try (rw [if_neg (show ¬ n = 0 by assumption)])
    try (rw [if_pos (show n = 0 by assumption)])
    try simp only [show (W64 0 : w64) = 0 from rfl, ite_true]
    try rw [if_pos (by assumption)]
    try rw [if_pos (by assumption)]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil,
      show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 4) = 4 from rfl,
      show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 1) = 1 from rfl]
    iframe

end proof

end EtcdGrove
end Perennial
