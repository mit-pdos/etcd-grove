/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelAppendErr.lean`: `Member_ID`; then the `Attributes`, present
(else there is no string), whose own append returns the error (`Attributes.PbModelAppend.specErr`), passed up as is, before
the size check.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelAppendErr
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppendErr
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
theorem ClusterMemberAttrSetRequest.PbModelAppend.wp_proofErr
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AttrsSize : Attributes.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AttrsAppendErr : Attributes.PbModelAppend.specErr (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelAppend.specErr (GF := GF) (hG := hG) := by
  intro l c b bs cached hbad hbnd
  wp_start as ⟨#Hro, #Hfr, Hb, Hcap⟩
  iunfold clusterMemberAttrSetReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, -, -⟩
  iunfold clusterMemberAttrSetReqSubs at Hc
  icases Hc with ⟨%po, #HF0, #HFo, #Hh⟩
  ihave #Hsf : (if cached then clusterMemberAttrSetReqSubFresh (GF := GF) po c else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      iunfold clusterMemberAttrSetReqFresh at Hfr
      icases Hfr with ⟨-, %po', #HP', #Hsf⟩
      ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HFo HP'
      subst e1
      iexact Hsf
  obtain ⟨h, hch, hbh⟩ : ∃ h, c.memberAttributes = some h ∧ ¬ attrsStrValid h := by
    simpa [clusterMemberAttrSetReqStrOk] using hbad
  rw [hch]
  iunfold optAttributes at Hh
  ihave #Hhf : (if cached then attrsFresh (GF := GF) po h else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      iunfold clusterMemberAttrSetReqSubFresh at Hsf
      rw [hch]
      iexact Hsf
  ihave %Hphn : ⌜po ≠ null⌝ $$ []
  · iunfold attrsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  simp only [clusterMemberAttrSetReqSize, hch, EtcdPb.optLenSize, Option.map] at hbnd
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Member_ID`
  obtain ⟨n, hn⟩ : ∃ n, c.memberID = n := ⟨_, rfl⟩
  rw [hn]
  have hvs : varSize c.memberID = if n = 0 then 0 else 1 + varintSize (uint.nat n) := by
    rw [hn]; unfold varSize; rfl
  rw [hvs] at hbnd
  wp_if_destruct
  all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                  ihave Hkp := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hkp $Hk4]
                  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                  ihave Hkp := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hkp $Hk5]
                  try wp_auto))
  -- `MemberAttributes`: its append returns the error
  all_goals
    try simp only [decide_eq_false Hphn, Bool.not_false]
    try wp_auto
    wp_apply (wp_AttrsSize po h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
    have hk1 : sint.Z k1 = attrsSize h := Hk1 (by cases cached <;> simp) (by omega)
    have hk1' : uint.nat k1 = attrsSize h := by word
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
    try wp_auto
    wp_apply (wp_AttrsAppendErr po h b2 _ cached hbh ?_) $$ [$Hpkg $Hh $Hhf $Hb $Hcap] as %b3 %err ⟨Hb, Hk1', #Herr⟩
    · rw [hk1']
      simp only [List.length_append, Wire.tag_length_small 2 2 (by decide), varintSize,
        show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, show uint.nat (W64 2) = 2 from rfl,
        Wire.tag_length_small 1 0 (by decide)] at hbnd ⊢
      first
        | (rw [if_neg (by assumption)] at hbnd; omega)
        | omega
    ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
    iunfold pbUtf8Err at Herr
    icases Herr with ⟨%e, %he, #He⟩
    subst he
    try wp_auto
    iapply HΦ
    iframe Hb Hkp
    iunfold pbUtf8Err
    iexists e
    iframe He
    itrivial

end proof

end EtcdGrove
end Perennial
