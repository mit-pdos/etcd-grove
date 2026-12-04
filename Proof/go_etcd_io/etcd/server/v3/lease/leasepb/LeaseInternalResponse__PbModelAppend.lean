/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/LeaseInternalResponse__PbModelAppend.lean`: for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes), then the unknown
fields; `leaseIntRespEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem leaseIntRespSubFresh_hdr2 (ph : Loc) (h : LeaseTTLRespC) (u : List w8) (fr : Bool) :
    (if fr then leaseIntRespSubFresh (GF := GF) ph ⟨some h, u⟩ else True) ⊢
      (if fr then leaseTTLRespFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseIntRespSubFresh; iintro H; iexact H

instance leaseIntResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem leaseIntResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- The sub-message's witness gives its own sub-message's (its `Header`'s), at its `Header` pointer. -/
theorem leaseIntResp_subFresh (p php : Loc) (h : LeaseTTLRespC) (cached : Bool) :
    (p.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ php : IProp GF) -∗
      (if cached then leaseTTLRespFresh p h else True) -∗ (if cached then leaseTTLRespSubFresh php h else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte]
    unfold leaseTTLRespFresh
    iintro #HH ⟨-, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iexact Hsf

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseInternalResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_HdrSize : LeaseTimeToLiveResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : LeaseTimeToLiveResponse.PbModelAppend.spec (GF := GF) (hG := hG)) :
    LeaseInternalResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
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
  all_goals simp only [optTtlResp, leaseIntRespSize, optLenSize, Option.map] at hbnd ⊢
  -- `LeaseTimeToLiveResponse`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold leaseTTLRespRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := leaseIntRespSubFresh_hdr2 ph _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph h cached cached (fun h => h)) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = leaseTTLRespSize h := Hk1 (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold leaseTTLRespRoC at Hh
       icases Hh with ⟨-, #Hhs, #Hhpb, -⟩
       iunfold leaseTTLRespSubs at Hhs
       icases Hhs with ⟨%hph, %hks, %hss, #HH1, #HH2, #HH3, #HH4, #HH5, #HH6, #HHk, #HHh⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       ihave #Hhsf := leaseIntResp_subFresh ph hph h cached $$ HH1 Hhf
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard DFrac.discard hph hks hss hus h b2 _ cached Hphn
           (by rw [leaseIntResp_uint_nat_of_sint _ _ hk1]
               simp only [List.length_append, Wire.tag_length_small 1 2 (by decide), show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 2) = 2 from rfl]
               unfold varintSize at hbnd; omega))
         $$ [$HH1 $HH2 $HH3 $HH4 $HH5 $HH6 $HHk $HHh $Hhsf $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (leaseTTLRespEnc h).length = leaseTTLRespSize h := by first | exact leaseTTLRespEnc_length _ | exact kvEnc_length _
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
    rw [leaseIntRespEnc_unfold]
    simp only []
    try rw [leaseIntResp_uint_nat_of_sint _ _ hk1]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
