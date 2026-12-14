/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberAddResponse__PbModelAppend.lean`: the `Header`
as `CompactionResponse`'s, then the `Member` the same way (its `PbModelAppend` under the UTF-8 premise), then a
range loop over `Members` (as
`raftpb.ConfChangeV2`'s): each element's tag, its size (`Member`'s `PbModelSize(cached)`, under its witness
when cached: so exact) and its encoding (`Member`'s `PbModelAppend`), whose length is that size, so the
size check passes; then the unknown fields; `memberAddRespEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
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

theorem memberAddRespSubFresh_hdr2 (ph pm : Loc) (ps : List Loc) (h : HdrC) (om : Option MemberC)
    (ks : List MemberC) (u : List w8) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps ⟨some h, om, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh; iintro ⟨H, -, -⟩; iexact H

theorem memberAddRespSubFresh_mem2 (ph pm : Loc) (ps : List Loc) (oh : Option HdrC) (m : MemberC)
    (ks : List MemberC) (u : List w8) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps ⟨oh, some m, ks, u⟩ else True) ⊢
      (if fr then memberFresh pm m else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh; iintro ⟨-, H, -⟩; iexact H

theorem memberAddRespSubFresh_kv2 (ph pm : Loc) (ps : List Loc) (c : MemberAddRespC) (j : Nat) (p : Loc) (k : MemberC)
    (hp : ps[j]? = some p) (hk : c.members[j]? = some k) (fr : Bool) :
    (if fr then memberAddRespSubFresh (GF := GF) ph pm ps c else True) ⊢ (if fr then memberFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold memberAddRespSubFresh
    iintro ⟨-, -, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberFresh (GF := GF) a b) hp hk)
    iexact H

instance memberAddResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem memberAddResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- `Header`'s bytes. -/
def memberAddRespHdrPart (oh : Option HdrC) : List w8 :=
  match oh with | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)

/-- `Member`'s bytes. -/
def memberAddRespMemPart (om : Option MemberC) : List w8 :=
  match om with | none => [] | some m => Wire.tag 2 2 ++ (varintEnc (memberSize m) ++ memberEnc m)

theorem memberAddRespEnc_parts (c : MemberAddRespC) :
    memberAddRespEnc c = memberAddRespHdrPart c.header ++ memberAddRespMemPart c.member ++
      c.members.flatMap (memberRec 3) ++ c.uf := by
  rw [memberAddRespEnc_unfold]; rfl

theorem memberRecSize_bound (c : MemberAddRespC) (j : Nat) (k : MemberC) (hk : c.members[j]? = some k) (n : Nat)
    (hb : n + memberAddRespSize c < 2 ^ 48) : memberSize k < 2 ^ 48 := by
  have := memberRepSize_mem_le c.members k (List.mem_of_getElem? hk)
  unfold memberRecSize at this
  unfold memberAddRespSize at hb
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberAddResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_MemberSize : Member.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_MemberAppend : Member.PbModelAppend.spec (GF := GF) (hG := hG)) :
    MemberAddResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ph pm ss ps us c b bs cached Hl hutf hbnd
  wp_start as ⟨HH, HM, HP, HS, #Hh, #Hm, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨_ | h, _ | m, ks, u⟩
  all_goals simp only [optHdr, optMember, memberAddRespSize, EtcdPb.optLenSize, Option.map] at hbnd Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := memberAddRespSubFresh_hdr2 ph pm ps _ _ _ _ cached $$ Hsf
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
       ihave #Hh2 := Hh
       iunfold hdrRoC at Hh2
       icases Hh2 with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold hdrCells at Hhc
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_HdrAppend ph DFrac.discard DFrac.discard hus h b2 _ cached Hphn)
         $$ [$Hhc $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (hdrEnc h).length = hdrSize h := hdrEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · (exfalso; (clear_props_except [Hwf, Hbl, Hsl, hbnd, Hll, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- `Member` (its strings UTF-8: the premise)
  all_goals first
    | (icases Hm with %Hpm
       subst Hpm
       try wp_auto)
    | (ihave %Hpmn : ⌜pm ≠ null⌝ $$ [Hm]
       · iunfold memberRoC at Hm; icases Hm with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hmf := memberAddRespSubFresh_mem2 _ pm ps _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpmn, Bool.not_false]
       try wp_auto
       wp_apply (wp_MemberSize pm m cached cached) $$ [$Hpkg $Hm $Hmf] as %km ⟨%Hkm, -⟩
       have hkm : sint.Z km = memberSize m := Hkm (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       ihave #Hm2 := Hm
       iunfold memberRoC at Hm2
       icases Hm2 with ⟨-, #Hmc, #Hmpb, -⟩
       iunfold memberCells at Hmc
       icases Hmc with ⟨%ms1, %ms2, #Hmfl, #HmS1, #HmS2⟩
       iunfold pbMsg at Hmpb
       icases Hmpb with ⟨-, ⟨%mus, #HmU, #HmUs⟩, -⟩
       wp_apply (wp_MemberAppend pm DFrac.discard DFrac.discard DFrac.discard DFrac.discard ms1 ms2 mus m b2 _ cached
           Hpmn (hutf.1 m rfl))
         $$ [$Hmfl $HmS1 $HmS2 $HmU $HmUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (memberEnc m).length = memberSize m := memberEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       all_goals first
         | (exfalso; (clear_props_except [Hb2l, Hb3l, Hif, hkm]; word))
         | (try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ memberAddRespHdrPart rc.header ++ memberAddRespMemPart rc.member ++
          (ks.take j).flatMap (memberRec 3)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [memberAddRespHdrPart, memberAddRespMemPart, List.take_zero, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      try rw [memberAddResp_uint_nat_of_sint _ _ hk1]
      try rw [memberAddResp_uint_nat_of_sint _ _ hkm]
      try simp only [List.append_assoc, List.nil_append, List.append_nil]
      iframe
      first
        | (ipureintro; omega)
        | (isplitr
           · ipureintro; omega
           iexact Hkp)
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      have hen' : rc.members[j]? = some en := by subst hrc; exact hen
      have hkb : memberSize en < 2 ^ 48 := memberRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => memberRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := memberAddRespSubFresh_kv2 _ _ ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_MemberSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = memberSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold memberRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold memberCells at Hkc
      icases Hkc with ⟨%ks1, %ks2, #Hkf, #HkS1, #HkS2⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      have hutfk : memberStrValid en := hutf.2 en (by subst hrc; exact List.mem_of_getElem? hen)
      wp_apply (wp_MemberAppend p DFrac.discard DFrac.discard DFrac.discard DFrac.discard ks1 ks2 kus en b2 _ cached
          Hpn hutfk)
        $$ [$Hkf $HkS1 $HkS2 $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (memberEnc en).length = memberSize en := memberEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [memberAddResp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      all_goals first
        | (exfalso; (clear_props_except [Hb2l, Hb3l, Hif, hkw]; word))
        | skip
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ memberAddRespHdrPart rc.header ++ memberAddRespMemPart rc.member ++
            (ks.take (j + 1)).flatMap (memberRec 3) =
          bs ++ memberAddRespHdrPart rc.header ++ memberAddRespMemPart rc.member ++
            (ks.take j).flatMap (memberRec 3) ++ Wire.tag 3 2 ++ varintEnc (memberSize en) ++ memberEnc en := by
        rw [flatMap_memberRec_take_succ 3 ks j en hen]
        simp only [memberRec, List.append_assoc]
      rw [hlist]
      iframe
      ipureintro; exact hj
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      rw [List.take_length]
      try wp_auto
      -- the unknown fields, then the result
      wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
      ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
      try wp_auto
      iapply HΦ
      subst hrc
      rw [memberAddRespEnc_parts]
      simp only [List.append_assoc]
      iframe

end proof

end EtcdGrove
end Perennial
