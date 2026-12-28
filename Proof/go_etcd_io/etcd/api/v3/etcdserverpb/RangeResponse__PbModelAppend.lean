/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeResponse__PbModelAppend.lean`: the `Header`
as `CompactionResponse`'s, then a range loop over `Kvs` (as
`raftpb.ConfChangeV2`'s): each element's tag, its size (`KeyValue`'s `PbModelSize(cached)`, under its witness
when cached: so exact) and its encoding (`KeyValue`'s `PbModelAppend`), whose length is that size, so the
size check passes; then the unknown fields; `rangeRespEnc_unfold`.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import Proof.github_com.mit_pdos.etcd_grove.ClearPropsLenient

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -11% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

theorem rangeRespSubFresh_hdr2 (ph : Loc) (ps : List Loc) (h : HdrC) (ks : List KvC) (mo : Bool) (x : w64)
    (u : List w8) (fr : Bool) :
    (if fr then rangeRespSubFresh (GF := GF) ph ps ⟨some h, ks, mo, x, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem rangeRespSubFresh_kv2 (ph : Loc) (ps : List Loc) (c : RangeRespC) (j : Nat) (p : Loc) (k : KvC)
    (hp : ps[j]? = some p) (hk : c.kvs[j]? = some k) (fr : Bool) :
    (if fr then rangeRespSubFresh (GF := GF) ph ps c else True) ⊢ (if fr then kvFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvFresh (GF := GF) a b) hp hk)
    iexact H

instance rangeResp_ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem rangeResp_uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

/-- `Header`'s bytes. -/
def rangeRespHdrPart (oh : Option HdrC) : List w8 :=
  match oh with | none => [] | some h => Wire.tag 1 2 ++ (varintEnc (hdrSize h) ++ hdrEnc h)

theorem rangeRespEnc_parts (c : RangeRespC) :
    rangeRespEnc c = rangeRespHdrPart c.header ++ c.kvs.flatMap (kvRec 2) ++
      (if c.more then Wire.tag 3 0 ++ varintEnc 1 else []) ++
      (if c.count = 0 then [] else Wire.tag 4 0 ++ varintEnc (uint.nat c.count)) ++ c.uf := by
  rw [rangeRespEnc_unfold]; rfl

theorem rangeResp_kvRecSize_bound (c : RangeRespC) (j : Nat) (k : KvC) (hk : c.kvs[j]? = some k) (n : Nat)
    (hb : n + rangeRespSize c < 2 ^ 48) : kvSize k < 2 ^ 48 := by
  have := kvRepSize_mem_le c.kvs k (List.mem_of_getElem? hk)
  unfold kvRecSize at this
  unfold rangeRespSize at hb
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeResponse.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq ds du ph ss ps us c b bs cached Hl hbnd
  wp_start as ⟨HH, HP, HS, HM, HC, #Hh, #Hks, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  have hbnd' := hbnd
  rcases c with ⟨_ | h, ks, mo, x, u⟩
  all_goals simp only [optHdr, rangeRespSize, EtcdPb.optLenSize, Option.map] at hbnd Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := rangeRespSubFresh_hdr2 ph ps _ _ _ _ _ cached $$ Hsf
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
       · (exfalso; (clear_props_except? [Hwf, Hbl, Hsl, hbnd, Hll, hbnd', hk1, hlen, Hb2l, Hb3l, Hif]; word))
       all_goals (try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ rangeRespHdrPart rc.header ++ (ks.take j).flatMap (kvRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [rangeRespHdrPart, List.take_zero, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      try rw [rangeResp_uint_nat_of_sint _ _ hk1]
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
      have hen' : rc.kvs[j]? = some en := by subst hrc; exact hen
      have hkb : kvSize en < 2 ^ 48 := rangeResp_kvRecSize_bound rc j en hen' bs.length (by subst hrc; exact hbnd')
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := rangeRespSubFresh_kv2 _ ps rc j p en hp hen' cached $$ [Hsf]
      · subst hrc; iexact Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en cached cached) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
      have hkw : sint.Z kw = kvSize en := Hkw (by cases cached <;> simp) (by omega)
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold kvRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold kvCells at Hkc
      icases Hkc with ⟨%kks, %kvs, #Hkfl, #Hkk, #Hkv⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      wp_apply (wp_KvAppend p DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus en b2 _ cached Hpn)
        $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (kvEnc en).length = kvSize en := kvEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      rw [rangeResp_uint_nat_of_sint _ _ hkw]
      wp_if_destruct
      rotate_left
      · (exfalso; (clear_props_except? [Hwf, hc, h0, hkb, hkw, hlen, Hb2l, Hb3l, Hif, Hbl, hbnd, hbnd', hk1]; word))
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ rangeRespHdrPart rc.header ++ (ks.take (j + 1)).flatMap (kvRec 2) =
          bs ++ rangeRespHdrPart rc.header ++
            (ks.take j).flatMap (kvRec 2) ++ Wire.tag 2 2 ++ varintEnc (kvSize en) ++ kvEnc en := by
        rw [flatMap_kvRec_take_succ 2 ks j en hen]
        simp only [kvRec, List.append_assoc]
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
      -- `More`, `Count`
      wp_if_destruct
      all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                      ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
                      wp_apply wp_EncodeBool
                      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                      ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
                      try wp_auto))
      all_goals wp_if_destruct
      all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                      ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
                      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                      ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
                      try wp_auto))
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        subst hrc
        rw [rangeRespEnc_parts]
        first
          | (have hx : ¬ x = 0 := by assumption
             rw [if_neg hx])
          | (simp only [show (W64 0 : w64) = 0 from rfl, ite_true])
          | skip
        simp only [List.append_assoc, List.nil_append, List.append_nil, ite_true, ite_false,
          Bool.false_eq_true, ↓reduceIte, show uint.nat (W64 1) = 1 from rfl]
        iframe

set_option maxHeartbeats 400000000 in
/-- `specExact`: the same path, the sub-messages' sizes known only once compared with what was appended. -/
theorem RangeResponse.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_HdrAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq ds du ph ss ps us c b bs cached Hl
  wp_start as ⟨HH, HP, HS, HM, HC, #Hh, #Hks, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨_ | h, ks, mo, x, u⟩
  all_goals simp only [optHdr] at Hll ⊢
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
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = hdrSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "b" ∷ b_ptr ↦ bc ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "Hb" ∷ bc ↦* (bs ++ rangeRespHdrPart rc.header ++ (ks.take j).flatMap (kvRec 2)) ∗
        "Hcap" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc : IProp GF)
        $$ [i b e HS Hb Hcap Hkp]
    · iexists 0, _, _
      subst hrc
      simp only [rangeRespHdrPart, List.take_zero, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      try rw [← hkv1, rangeResp_uint_nat_of_sint _ _ hk1]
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
      have hen' : rc.kvs[j]? = some en := by subst hrc; exact hen
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en cached false) $$ [$Hpkg $Hx] as %kw ⟨-, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      obtain ⟨kwv, hkwv⟩ : ∃ x, x = kw := ⟨_, rfl⟩
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      ihave #Hx2 := Hx
      iunfold kvRoC at Hx2
      icases Hx2 with ⟨%Hpn, #Hkc, #Hkpb, -⟩
      iunfold kvCells at Hkc
      icases Hkc with ⟨%kks, %kvs, #Hkfl, #Hkk, #Hkv⟩
      iunfold pbMsg at Hkpb
      icases Hkpb with ⟨-, ⟨%kus, #HkU, #HkUs⟩, -⟩
      wp_apply (wp_KvAppend p DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus en b2 _ cached Hpn)
        $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlen : (kvEnc en).length = kvSize en := kvEnc_length _
      simp only [List.length_append, hlen] at Hb2l Hb3l
      wp_if_destruct
      rotate_left
      · wp_alloc pe as Hpe
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        iintro %He
        simp [interface.mkOk] at He
      have hkw : sint.Z kwv = kvSize en := by
        clear_props_except? [hkwv, Hwf, hlen, Hb2l, Hb3l, Hif, Hbl]; word
      rw [← hkwv, rangeResp_uint_nat_of_sint _ _ hkw]
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      have hlist : bs ++ rangeRespHdrPart rc.header ++ (ks.take (j + 1)).flatMap (kvRec 2) =
          bs ++ rangeRespHdrPart rc.header ++
            (ks.take j).flatMap (kvRec 2) ++ Wire.tag 2 2 ++ varintEnc (kvSize en) ++ kvEnc en := by
        rw [flatMap_kvRec_take_succ 2 ks j en hen]
        simp only [kvRec, List.append_assoc]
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
      -- `More`, `Count`
      wp_if_destruct
      all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                      ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
                      wp_apply wp_EncodeBool
                      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                      ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
                      try wp_auto))
      all_goals wp_if_destruct
      all_goals (try (wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b4 ⟨Hb, Hcap, Hk4⟩
                      ihave Hk := sliceKeep_trans b _ b4 Hwf.1 $$ [$Hk $Hk4]
                      wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b5 ⟨Hb, Hcap, Hk5⟩
                      ihave Hk := sliceKeep_trans b _ b5 Hwf.1 $$ [$Hk $Hk5]
                      try wp_auto))
      -- the unknown fields, then the result
      all_goals
        wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
        ihave Hk := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hk $Hk1']
        try wp_auto
        iapply HΦ
        subst hrc
        iframe HH HP HS HM HC HU HUs
        iintro -
        rw [rangeRespEnc_parts]
        first
          | (have hx : ¬ x = 0 := by assumption
             rw [if_neg hx])
          | (simp only [show (W64 0 : w64) = 0 from rfl, ite_true])
          | skip
        simp only [List.append_assoc, List.nil_append, List.append_nil, ite_true, ite_false,
          Bool.false_eq_true, ↓reduceIte, show uint.nat (W64 1) = 1 from rfl]
        iframe

end proof

end EtcdGrove
end Perennial
