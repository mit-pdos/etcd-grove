/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/StatusResponse__PbModelAppend.lean`: each field's statement
joined (`wp_join ... at next`) into the bytes so far: the `Header` and the `DowngradeInfo` as `MemberAddResponse`'s
sub-messages (tag, size by their `PbModelSize(cached)` under their witnesses when cached, encoding by their
`PbModelAppend`, whose length is that size: the size check passes), the scalars, strings (UTF-8: the premise) and
bool as `Member`'s, a range loop over `Errors` (as `Member`'s over `PeerURLs`); then the unknown fields;
`statusRespEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient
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

theorem statusRespSubFresh_hdr2 (ph pd : Loc) (c : StatusRespC) (h : HdrC) (hh : c.header = some h) (fr : Bool) :
    (if fr then statusRespSubFresh (GF := GF) ph pd c else True) ⊢ (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold statusRespSubFresh; simp only [hh]; iintro ⟨H, -⟩; iexact H

theorem statusRespSubFresh_dgi2 (ph pd : Loc) (c : StatusRespC) (m : DowngradeInfoC) (hm : c.downgradeInfo = some m)
    (fr : Bool) :
    (if fr then statusRespSubFresh (GF := GF) ph pd c else True) ⊢ (if fr then downgradeInfoFresh pd m else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold statusRespSubFresh; simp only [hm]; iintro ⟨-, H⟩; iexact H

instance statusResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- `Header`'s bytes. -/
def statusRespHdrPart (oh : Option HdrC) : List w8 :=
  match oh with | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)

/-- `DowngradeInfo`'s bytes. -/
def statusRespDgiPart (od : Option DowngradeInfoC) : List w8 :=
  match od with | none => [] | some m => Wire.tag 13 2 ++ (varintEnc (downgradeInfoSize m) ++ downgradeInfoEnc m)

theorem statusRespEnc_parts (c : StatusRespC) :
    statusRespEnc c = statusRespHdrPart c.header ++ (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++ (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++ (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++ (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++ (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++ (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++ c.errors.flatMap (bytesRec 8) ++ (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++ (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++ (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++ (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++ statusRespDgiPart c.downgradeInfo ++ c.uf := by
  rw [statusRespEnc_unfold]; rfl

/-- The fields' parts and the unknown fields make up the size. -/
theorem statusResp_parts_len (c : StatusRespC) :
    (statusRespHdrPart c.header ++ (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++ (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++ (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++ (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++ (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++ (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++ c.errors.flatMap (bytesRec 8) ++ (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++ (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++ (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++ (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++ statusRespDgiPart c.downgradeInfo).length + c.uf.length = statusRespSize c := by
  rw [← statusRespEnc_length, statusRespEnc_parts]
  (try simp only [List.length_append])
  (try omega)

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DgiSize : DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DgiAppend : DowngradeInfo.PbModelAppend.spec (GF := GF) (hG := hG)) :
    StatusResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ph pd ss us c b bs cached Hl hutf hbnd
  wp_start as ⟨HF, HS, #Hh, #Hd, #Hsf, HU, HUs, Hb, Hcap⟩
  iunfold statusRespFields at HF
  icases HF with ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  have hpl := statusResp_parts_len c
  simp only [List.length_append] at hpl
  obtain ⟨hut2, hut8, hut11, hutd⟩ := hutf
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  have hu5 : uint.nat (W64 5) = 5 := rfl
  have hu6 : uint.nat (W64 6) = 6 := rfl
  have hu7 : uint.nat (W64 7) = 7 := rfl
  have hu8 : uint.nat (W64 8) = 8 := rfl
  have hu9 : uint.nat (W64 9) = 9 := rfl
  have hu10 : uint.nat (W64 10) = 10 := rfl
  have hu11 : uint.nat (W64 11) = 11 := rfl
  have hu12 : uint.nat (W64 12) = 12 := rfl
  have hu13 : uint.nat (W64 13) = 13 := rfl
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Header`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F1" ∷ l.[etcdserverpb.StatusResponse, go!"Header"] ↦{dq} ph ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F1 Hb Hcap Hk] as ⟨%bc1, m, cached, b, F1, Hb, Hcap, Hk⟩
  · cases hcx : c.header with
    | none =>
      ihave %Hpn : ⌜ph = null⌝ $$ [Hh]
      · try rw [hcx]
        iunfold optHdr at Hh; iexact Hh
      subst Hpn
      try wp_auto
      wp_join_done
      iexists _
      simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
      iframe
      try iexact Hk
    | some h =>
      ihave #Hx : hdrRoC ph h $$ [Hh]
      · try rw [hcx]
        iunfold optHdr at Hh; iexact Hh
      ihave %Hpn : ⌜ph ≠ null⌝ $$ [Hx]
      · iunfold hdrRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hxf := statusRespSubFresh_hdr2 ph pd c h hcx cached $$ Hsf
      have hpl' := hpl
      simp only [hcx, statusRespHdrPart, statusRespDgiPart] at hpl'
      have hkb : hdrSize h < 2 ^ 48 := by
        simp only [List.length_append, hdrEnc_length] at hpl'
        omega
      try wp_auto
      try simp only [decide_eq_false Hpn, Bool.not_false]
      try wp_auto
      wp_apply (wp_HdrSize ph h cached cached) $$ [$Hpkg $Hx $Hxf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = hdrSize h := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hh2 := Hx
      iunfold hdrRoC at Hh2
      icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold hdrCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h _ _ cached Hpn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [Hwf, Hsl, hkb, hk1, hlen, Hb2l, Hb3l, Hif]; word))
        | (try wp_auto
           wp_join_done
           iexists _
           first
             | (have hkv : uint.nat (b3.len - b2.len) = hdrSize h := by (clear_props_except [Hwf, hkb, hlen, hk1, Hb2l, Hb3l]; word)
                rw [hkv])
             | (have hkv : uint.nat k1 = hdrSize h := by word
                rw [hkv])
             | skip
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
  -- `Version`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F2" ∷ l.[etcdserverpb.StatusResponse, go!"Version"] ↦{dq} c.version ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F2 Hb Hcap Hk] as ⟨%bc2, m, cached, b, F2, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         wp_apply wp_ValidString
         rw [hut2]
         try wp_auto
         wp_join_done
         iexists _
         have he : ¬ c.version = [] := by
           have : c.version.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         have he : c.version = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `DbSize`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F3" ∷ l.[etcdserverpb.StatusResponse, go!"DbSize"] ↦{dq} c.dbSize ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F3 Hb Hcap Hk] as ⟨%bc3, m, cached, b, F3, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.dbSize = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.dbSize = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `Leader`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F4" ∷ l.[etcdserverpb.StatusResponse, go!"Leader"] ↦{dq} c.leader ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F4 Hb Hcap Hk] as ⟨%bc4, m, cached, b, F4, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.leader = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.leader = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `RaftIndex`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F5" ∷ l.[etcdserverpb.StatusResponse, go!"RaftIndex"] ↦{dq} c.raftIndex ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F5 Hb Hcap Hk] as ⟨%bc5, m, cached, b, F5, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.raftIndex = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.raftIndex = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `RaftTerm`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F6" ∷ l.[etcdserverpb.StatusResponse, go!"RaftTerm"] ↦{dq} c.raftTerm ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F6 Hb Hcap Hk] as ⟨%bc6, m, cached, b, F6, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.raftTerm = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.raftTerm = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `RaftAppliedIndex`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F7" ∷ l.[etcdserverpb.StatusResponse, go!"RaftAppliedIndex"] ↦{dq} c.raftAppliedIndex ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F7 Hb Hcap Hk] as ⟨%bc7, m, cached, b, F7, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.raftAppliedIndex = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.raftAppliedIndex = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `Errors`
  -- `Errors`
  ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
      "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} c.errors ∗ "%Hj" ∷ ⌜j ≤ c.errors.length⌝ ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++ (c.errors.take j).flatMap (bytesRec 8)) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
      $$ [i b e HS Hb Hcap Hk]
  · iexists 0, _, _
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < c.errors.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
    try simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨en, hen⟩ : ∃ en, c.errors[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (V := GoString) ss (sint.Z (W64 (j : Int))) c.errors ds en h0) $$ [HS] as HS
    · iframe; ipureintro; rw [hsj]; exact hen
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
    ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
    wp_apply wp_ValidString
    have hv : models_lab.pbcodec.utf8Valid en = true := hut8 en (List.mem_of_getElem? hen)
    rw [hv]
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _, en
    rw [hw]
    rw [flatMap_bytesRec_take_succ 8 c.errors j en hen]
    simp only [bytesRec, Wire.FVal.payload, List.append_assoc, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = c.errors.length := by omega
  rw [hjl, List.take_length]
  clear Hj hj hc hjl
  try wp_auto
  -- `DbSizeInUse`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F9" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeInUse"] ↦{dq} c.dbSizeInUse ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
          c.errors.flatMap (bytesRec 8) ++
          (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F9 Hb Hcap Hk] as ⟨%bc9, m, cached, b, F9, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.dbSizeInUse = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.dbSizeInUse = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `IsLearner`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F10" ∷ l.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦{dq} c.isLearner ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
          c.errors.flatMap (bytesRec 8) ++
          (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
          (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else [])) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F10 Hb Hcap Hk] as ⟨%bc10, m, cached, b, F10, Hb, Hcap, Hk⟩
  · cases hbx : c.isLearner
    all_goals first
      | (try wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_EncodeBool
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13, ite_true, ↓reduceIte]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13, Bool.false_eq_true, ite_false, ↓reduceIte]
         iframe
         try iexact Hk)
  -- `StorageVersion`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F11" ∷ l.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦{dq} c.storageVersion ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
          c.errors.flatMap (bytesRec 8) ++
          (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
          (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
          (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F11 Hb Hcap Hk] as ⟨%bc11, m, cached, b, F11, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl11
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         wp_apply wp_ValidString
         rw [hut11]
         try wp_auto
         wp_join_done
         iexists _
         have he : ¬ c.storageVersion = [] := by
           have : c.storageVersion.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         rw [if_neg he]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         have he : c.storageVersion = [] := List.eq_nil_of_length_eq_zero (by word)
         rw [if_pos he]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `DbSizeQuota`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F12" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦{dq} c.dbSizeQuota ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
          c.errors.flatMap (bytesRec 8) ++
          (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
          (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
          (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
          (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota))) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F12 Hb Hcap Hk] as ⟨%bc12, m, cached, b, F12, Hb, Hcap, Hk⟩
  · try wp_auto
    wp_if_destruct
    all_goals first
      | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
         ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
         ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
         try wp_auto
         wp_join_done
         iexists _
         rw [if_neg (show ¬ c.dbSizeQuota = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
      | (try wp_auto
         wp_join_done
         iexists _
         rw [if_pos (show c.dbSizeQuota = 0 by assumption)]
         simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
         iframe
         try iexact Hk)
  -- `DowngradeInfo`
  wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
      "F13" ∷ l.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦{dq} pd ∗
      "Hb" ∷ bc ↦* (bs ++
          statusRespHdrPart c.header ++
          (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
          (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
          (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
          (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
          (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
          (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
          c.errors.flatMap (bytesRec 8) ++
          (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
          (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
          (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
          (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++
          statusRespDgiPart c.downgradeInfo) ∗
      "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
    at next with [m cached b F13 Hb Hcap Hk] as ⟨%bc13, m, cached, b, F13, Hb, Hcap, Hk⟩
  · cases hcx : c.downgradeInfo with
    | none =>
      ihave %Hpn : ⌜pd = null⌝ $$ [Hd]
      · try rw [hcx]
        iunfold optDowngradeInfo at Hd; iexact Hd
      subst Hpn
      try wp_auto
      wp_join_done
      iexists _
      simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
      iframe
      try iexact Hk
    | some m =>
      ihave #Hx : downgradeInfoRoC pd m $$ [Hd]
      · try rw [hcx]
        iunfold optDowngradeInfo at Hd; iexact Hd
      ihave %Hpn : ⌜pd ≠ null⌝ $$ [Hx]
      · iunfold downgradeInfoRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      ihave #Hxf := statusRespSubFresh_dgi2 ph pd c m hcx cached $$ Hsf
      have hpl' := hpl
      simp only [hcx, statusRespHdrPart, statusRespDgiPart] at hpl'
      have hkb : downgradeInfoSize m < 2 ^ 48 := by
        simp only [List.length_append, downgradeInfoEnc_length] at hpl'
        omega
      try wp_auto
      try simp only [decide_eq_false Hpn, Bool.not_false]
      try wp_auto
      wp_apply (wp_DgiSize pd m cached cached) $$ [$Hpkg $Hx $Hxf] as %k1 ⟨%Hk1, -⟩
      have hk1 : sint.Z k1 = downgradeInfoSize m := Hk1 (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hh2 := Hx
      iunfold downgradeInfoRoC at Hh2
      icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold downgradeInfoCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_DgiAppend pd DFrac.discard DFrac.discard hus m _ _ cached Hpn (hutd m hcx))
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (downgradeInfoEnc m).length = downgradeInfoSize m := downgradeInfoEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [Hwf, Hsl, hpl, hpl', hkb, hk1, hlen, Hb2l, Hb3l, Hif]; word))
        | (try wp_auto
           wp_join_done
           iexists _
           first
             | (have hkv : uint.nat (b3.len - b2.len) = downgradeInfoSize m := by word
                rw [hkv])
             | (have hkv : uint.nat k1 = downgradeInfoSize m := by word
                rw [hkv])
             | skip
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
  -- the unknown fields, then the result
  wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
  ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
  try wp_auto
  iapply HΦ
  iunfold statusRespFields
  rw [statusRespEnc_parts]
  simp only [List.append_assoc]
  iframe

/-! ## At any content and any size-cache state (`specExact`): a string that is not UTF-8 and a sub-message whose size differs from what
was appended return at once; otherwise the path above -/

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_DgiSize : DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DgiAppend : DowngradeInfo.PbModelAppend.specExact (GF := GF) (hG := hG)) :
    StatusResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ph pd ss us c b bs cached Hl
  wp_start as ⟨HF, HS, #Hh, #Hd, HU, HUs, Hb, Hcap⟩
  iunfold statusRespFields at HF
  icases HF with ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hk := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  have hu0 : uint.nat (W64 0) = 0 := rfl
  have hu1 : uint.nat (W64 1) = 1 := rfl
  have hu2 : uint.nat (W64 2) = 2 := rfl
  have hu3 : uint.nat (W64 3) = 3 := rfl
  have hu4 : uint.nat (W64 4) = 4 := rfl
  have hu5 : uint.nat (W64 5) = 5 := rfl
  have hu6 : uint.nat (W64 6) = 6 := rfl
  have hu7 : uint.nat (W64 7) = 7 := rfl
  have hu8 : uint.nat (W64 8) = 8 := rfl
  have hu9 : uint.nat (W64 9) = 9 := rfl
  have hu10 : uint.nat (W64 10) = 10 := rfl
  have hu11 : uint.nat (W64 11) = 11 := rfl
  have hu12 : uint.nat (W64 12) = 12 := rfl
  have hu13 : uint.nat (W64 13) = 13 := rfl
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- `Header`: both cases reach the same state
  rcases hcx : c.header with _ | h
  focus
    ihave %Hpn : ⌜ph = null⌝ $$ [Hh]
    · try rw [hcx]
      iunfold optHdr at Hh; iexact Hh
    try simp only [Hpn]
    try wp_auto
    ihave Hb : (b ↦* (bs ++ statusRespHdrPart c.header)) $$ [Hb]
    · rw [hcx]; simp only [statusRespHdrPart, List.append_nil, List.append_assoc]; iexact Hb
  rotate_left
  focus
    ihave #Hx : hdrRoC ph h $$ [Hh]
    · try rw [hcx]
      iunfold optHdr at Hh; iexact Hh
    ihave %Hpn : ⌜ph ≠ null⌝ $$ [Hx]
    · iunfold hdrRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
    try wp_auto
    try simp only [decide_eq_false Hpn, Bool.not_false]
    try wp_auto
    wp_apply (wp_HdrSize ph h cached false) $$ [$Hpkg $Hx] as %k1 ⟨-, -⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
    try wp_auto
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
    ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1']
    wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
    ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1']
    ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    ihave #Hh2 := Hx
    iunfold hdrRoC at Hh2
    icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
    iunfold hdrCells at Hhc
    iunfold pbMsg at Hhpb
    icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
    wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h _ _ cached Hpn)
      $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
    ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1']
    ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
    try wp_auto
    have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
    simp only [List.length_append, hlen] at Hb2l Hb3l
    wp_if_destruct
    rotate_left
    · wp_alloc pe as Hpe
      try wp_auto
      iapply HΦ
      iunfold statusRespFields
      iframe
      iintro %He
      simp [interface.mkOk] at He
    have hk1 : uint.nat kv1 = hdrSize h := by
      clear_props_except? [hkv1, Hwf, hlen, Hb2l, Hb3l, Hif]; word
    try wp_auto
    ihave Hb : (b3 ↦* (bs ++ statusRespHdrPart c.header)) $$ [Hb]
    · rw [hcx]
      simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
      rw [← hk1, hkv1]
      iexact Hb
  all_goals
    -- `Version` not UTF-8: the error, at once
    cases hut2 : models_lab.pbcodec.utf8Valid c.version
    · try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %HslX
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           wp_apply wp_ValidString
           rw [hut2]
           try wp_auto
           wp_alloc pe as Hpe
           try wp_auto
           iapply HΦ
           iunfold statusRespFields
           iframe
           iintro %He
           simp [interface.mkOk] at He)
        | (exfalso
           have he : c.version = [] := List.eq_nil_of_length_eq_zero (by word)
           rw [he] at hut2; revert hut2; decide)
    -- `Version`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F2" ∷ l.[etcdserverpb.StatusResponse, go!"Version"] ↦{dq} c.version ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F2 Hb Hcap Hk] as ⟨%bc2, m, cached, b, F2, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           wp_apply wp_ValidString
           rw [hut2]
           try wp_auto
           wp_join_done
           iexists _
           have he : ¬ c.version = [] := by
             have : c.version.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           rw [if_neg he]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           have he : c.version = [] := List.eq_nil_of_length_eq_zero (by word)
           rw [if_pos he]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `DbSize`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F3" ∷ l.[etcdserverpb.StatusResponse, go!"DbSize"] ↦{dq} c.dbSize ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F3 Hb Hcap Hk] as ⟨%bc3, m, cached, b, F3, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.dbSize = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.dbSize = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `Leader`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F4" ∷ l.[etcdserverpb.StatusResponse, go!"Leader"] ↦{dq} c.leader ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F4 Hb Hcap Hk] as ⟨%bc4, m, cached, b, F4, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.leader = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.leader = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `RaftIndex`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F5" ∷ l.[etcdserverpb.StatusResponse, go!"RaftIndex"] ↦{dq} c.raftIndex ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F5 Hb Hcap Hk] as ⟨%bc5, m, cached, b, F5, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.raftIndex = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.raftIndex = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `RaftTerm`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F6" ∷ l.[etcdserverpb.StatusResponse, go!"RaftTerm"] ↦{dq} c.raftTerm ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F6 Hb Hcap Hk] as ⟨%bc6, m, cached, b, F6, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.raftTerm = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.raftTerm = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `RaftAppliedIndex`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F7" ∷ l.[etcdserverpb.StatusResponse, go!"RaftAppliedIndex"] ↦{dq} c.raftAppliedIndex ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F7 Hb Hcap Hk] as ⟨%bc7, m, cached, b, F7, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.raftAppliedIndex = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.raftAppliedIndex = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `Errors`
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} c.errors ∗ "%Hj" ∷ ⌜j ≤ c.errors.length ∧ ∀ s ∈ c.errors.take j, models_lab.pbcodec.utf8Valid s = true⌝ ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++ (c.errors.take j).flatMap (bytesRec 8)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hk]
    · iexists 0, _, _
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      iframe
      ipureintro; exact ⟨by omega, by simp⟩
    wp_for HI
    obtain ⟨Hj, Hv⟩ := Hj
    by_cases hj : j < c.errors.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, c.errors[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) ss (sint.Z (W64 (j : Int))) c.errors ds en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_ValidString
      cases hv : models_lab.pbcodec.utf8Valid en
      · try rw [hv]
        try wp_auto
        wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iunfold statusRespFields
        iframe
        iintro %He
        simp [interface.mkOk] at He
      try rw [hv]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      rw [flatMap_bytesRec_take_succ 8 c.errors j en hen]
      simp only [bytesRec, Wire.FVal.payload, List.append_assoc, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
      iframe
      ipureintro
      refine ⟨hj, fun s hs => ?_⟩
      rw [List.take_add_one, hen] at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact Hv s hs
      · rw [List.mem_singleton.1 hs]; exact hv
    have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = c.errors.length := by omega
    have hut8 : ∀ s ∈ c.errors, models_lab.pbcodec.utf8Valid s = true := by
      intro s hs; exact Hv s (by rw [hjl, List.take_length]; exact hs)
    rw [hjl, List.take_length]
    clear Hj hj hc hjl
    try wp_auto
    -- `DbSizeInUse`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F9" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeInUse"] ↦{dq} c.dbSizeInUse ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F9 Hb Hcap Hk] as ⟨%bc9, m, cached, b, F9, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.dbSizeInUse = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.dbSizeInUse = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `IsLearner`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F10" ∷ l.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦{dq} c.isLearner ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
            (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else [])) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F10 Hb Hcap Hk] as ⟨%bc10, m, cached, b, F10, Hb, Hcap, Hk⟩
    · cases hbx : c.isLearner
      all_goals first
        | (try wp_auto
           wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_EncodeBool
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13, ite_true, ↓reduceIte]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13, Bool.false_eq_true, ite_false, ↓reduceIte]
           iframe
           try iexact Hk)
    -- `StorageVersion` not UTF-8: the error, at once
    cases hut11 : models_lab.pbcodec.utf8Valid c.storageVersion
    · try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %HslX
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           wp_apply wp_ValidString
           rw [hut11]
           try wp_auto
           wp_alloc pe as Hpe
           try wp_auto
           iapply HΦ
           iunfold statusRespFields
           iframe
           iintro %He
           simp [interface.mkOk] at He)
        | (exfalso
           have he : c.storageVersion = [] := List.eq_nil_of_length_eq_zero (by word)
           rw [he] at hut11; revert hut11; decide)
    -- `StorageVersion`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F11" ∷ l.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦{dq} c.storageVersion ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
            (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
            (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F11 Hb Hcap Hk] as ⟨%bc11, m, cached, b, F11, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl11
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendString $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           wp_apply wp_ValidString
           rw [hut11]
           try wp_auto
           wp_join_done
           iexists _
           have he : ¬ c.storageVersion = [] := by
             have : c.storageVersion.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           rw [if_neg he]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           have he : c.storageVersion = [] := List.eq_nil_of_length_eq_zero (by word)
           rw [if_pos he]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `DbSizeQuota`
    wp_join iprop(∃ bc : GoSlice, "m" ∷ m_ptr ↦ l ∗ "cached" ∷ cached_ptr ↦ cached ∗ "b" ∷ b_ptr ↦ bc ∗
        "F12" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦{dq} c.dbSizeQuota ∗
        "Hb" ∷ bc ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
            (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
            (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
            (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota))) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc)
      at next with [m cached b F12 Hb Hcap Hk] as ⟨%bc12, m, cached, b, F12, Hb, Hcap, Hk⟩
    · try wp_auto
      wp_if_destruct
      all_goals first
        | (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
           ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
           wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
           ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
           try wp_auto
           wp_join_done
           iexists _
           rw [if_neg (show ¬ c.dbSizeQuota = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
        | (try wp_auto
           wp_join_done
           iexists _
           rw [if_pos (show c.dbSizeQuota = 0 by assumption)]
           simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
           iframe
           try iexact Hk)
    -- `DowngradeInfo`: both cases reach the same state
    rcases hcd : c.downgradeInfo with _ | m
    focus
      ihave %Hpn : ⌜pd = null⌝ $$ [Hd]
      · try rw [hcd]
        iunfold optDowngradeInfo at Hd; iexact Hd
      try simp only [Hpn]
      try wp_auto
      ihave Hb : (bc12 ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
            (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
            (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
            (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++
            statusRespDgiPart c.downgradeInfo)) $$ [Hb]
      · rw [hcd]; simp only [statusRespDgiPart, List.append_nil, List.append_assoc]; iexact Hb
    rotate_left
    focus
      ihave #Hx : downgradeInfoRoC pd m $$ [Hd]
      · try rw [hcd]
        iunfold optDowngradeInfo at Hd; iexact Hd
      ihave %Hpn : ⌜pd ≠ null⌝ $$ [Hx]
      · iunfold downgradeInfoRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      try simp only [decide_eq_false Hpn, Bool.not_false]
      try wp_auto
      wp_apply (wp_DgiSize pd m cached false) $$ [$Hpkg $Hx] as %k1 ⟨-, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1']
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1']
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hh2 := Hx
      iunfold downgradeInfoRoC at Hh2
      icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
      iunfold downgradeInfoCells at Hhc
      iunfold pbMsg at Hhpb
      icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
      wp_apply (wp_DgiAppend pd DFrac.discard DFrac.discard hus m _ _ cached Hpn)
        $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 %err ⟨-, -, -, Hr⟩
      rcases err with i | _
      · try wp_auto
        iapply HΦ
        iunfold statusRespFields
        iframe
        iintro %He
        cases He
      ihave ⟨Hb, Hcap, %hum⟩ := Hr $$ []
      · ipureintro; rfl
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (downgradeInfoEnc m).length = downgradeInfoSize m := downgradeInfoEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        iapply HΦ
        iunfold statusRespFields
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hk1 : uint.nat kv1 = downgradeInfoSize m := by
        clear_props_except? [hkv1, Hwf, hlen, Hb2l, Hb3l, Hif]; word
      try wp_auto
      ihave Hb : (b3 ↦* (bs ++
            statusRespHdrPart c.header ++
            (if c.version = [] then [] else Wire.tag 2 2 ++ (varintEnc c.version.length ++ c.version)) ++
            (if c.dbSize = 0 then [] else Wire.tag 3 0 ++ varintEnc (uint.nat c.dbSize)) ++
            (if c.leader = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.leader)) ++
            (if c.raftIndex = 0 then [] else Wire.tag 5 0 ++ varintEnc (uint.nat c.raftIndex)) ++
            (if c.raftTerm = 0 then [] else Wire.tag 6 0 ++ varintEnc (uint.nat c.raftTerm)) ++
            (if c.raftAppliedIndex = 0 then [] else Wire.tag 7 0 ++ varintEnc (uint.nat c.raftAppliedIndex)) ++
            c.errors.flatMap (bytesRec 8) ++
            (if c.dbSizeInUse = 0 then [] else Wire.tag 9 0 ++ varintEnc (uint.nat c.dbSizeInUse)) ++
            (if c.isLearner then Wire.tag 10 0 ++ varintEnc 1 else []) ++
            (if c.storageVersion = [] then [] else Wire.tag 11 2 ++ (varintEnc c.storageVersion.length ++ c.storageVersion)) ++
            (if c.dbSizeQuota = 0 then [] else Wire.tag 12 0 ++ varintEnc (uint.nat c.dbSizeQuota)) ++
            statusRespDgiPart c.downgradeInfo)) $$ [Hb]
      · rw [hcd]
        simp only [statusRespHdrPart, statusRespDgiPart, Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10, hu11, hu12, hu13]
        rw [← hk1, hkv1]
        iexact Hb
    -- the unknown fields, then the result
    all_goals
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      try wp_auto
      iapply HΦ
      iunfold statusRespFields
      iframe F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 HS HU HUs
      iintro -
      rw [statusRespEnc_parts]
      simp only [List.append_assoc]
      isplitl [Hb]
      · iexact Hb
      isplitl [Hcap]
      · iexact Hcap
      ipureintro
      refine ⟨hut2, hut8, hut11, fun m' hm' => ?_⟩
      first
        | (rw [hcd] at hm'; cases hm'; done)
        | (rw [hcd] at hm'; obtain rfl := Option.some.inj hm'; exact hum)

end proof

end EtcdGrove
end Perennial
