/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/Event__PbModelAppend.lean` (#37 S4.3 batch G; `PutResponse`'s, the enum `Type` added): for each present
sub-message, its size (`PbModelSize(cached)`, exact: uncached, or under its witness), its tag and length
prefix, its encoding (its `PbModelAppend`, of that length: the size check passes), then the unknown
fields; `eventEnc_unfold`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelAppend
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

theorem eventSubFresh_hdr2 (pk pp : Loc) (t : w32) (h : KvC) (ok : Option KvC) (u : List w8) (fr : Bool) :
    (if fr then eventSubFresh (GF := GF) pk pp ⟨t, some h, ok, u⟩ else True) ⊢
      (if fr then kvFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold eventSubFresh; iintro ⟨H, -⟩; iexact H

theorem eventSubFresh_kv2 (pk pp : Loc) (t : w32) (oh : Option KvC) (k : KvC) (u : List w8) (fr : Bool) :
    (if fr then eventSubFresh (GF := GF) pk pp ⟨t, oh, some k, u⟩ else True) ⊢
      (if fr then kvFresh pp k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold eventSubFresh; iintro ⟨-, H⟩; iexact H

instance ite_persistent2 (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem uint_nat_of_sint (X : w64) (n : Nat) (h : sint.Z X = n) : uint.nat X = n := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem mvccpb.Event.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro l dq du pk pp us c b bs cached Hl hbnd
  wp_start as ⟨HT, HH, HP, #Hh, #Hk, #Hsf, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨t, oh, ok, u⟩
  try simp only at hbnd hrc ⊢
  -- `Type`
  wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
      "HT" ∷ l.[mvccpb.Event, go!"Type"] ↦{dq} t ∗
      "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z t) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z t))))) ∗
      "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
    with [b m HT Hb Hcap Hkp] as ⟨%bk0, b, m, HT, Hb, Hcap, Hkp⟩
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optKv, optKv, eventSize, optLenSize, Option.map] at hbnd ⊢
  -- `Kv`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold kvRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := eventSubFresh_hdr2 pk _ _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pk h cached cached) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, -⟩
       have hk1 : sint.Z k1 = kvSize h := Hk1 (by cases cached <;> simp) (by omega)
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold kvRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold kvCells at Hhc
       icases Hhc with ⟨%hks, %hvs, #Hhfl, #Hhk, #Hhv⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_KvAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hks hvs hus h b2 _ cached Hphn)
         $$ [$Hhfl $Hhk $Hhv $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc h).length = kvSize h := by first | exact kvEnc_length _ | exact kvEnc_length _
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
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold kvRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hkf := eventSubFresh_kv2 _ pp _ _ _ _ cached $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pp k cached cached) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, -⟩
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
       wp_apply (wp_KvAppend pp DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus k b2 _ cached Hpkn)
         $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc k).length = kvSize k := by first | exact kvEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb4l Hb5l
       wp_if_destruct
       all_goals first
         | (exfalso; (clear_props_except [Hb4l, Hb5l, Hif, hk2]; word))
         | (try wp_auto))
  -- the unknown fields, then the result
  all_goals
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b7 ⟨Hb, Hcap, HUs, Hk1'⟩
    ihave Hkp := sliceKeep_trans b _ b7 Hwf.1 $$ [$Hkp $Hk1']
    iapply HΦ
    rw [eventEnc_unfold]
    simp only []
    try rw [uint_nat_of_sint _ _ hk1]
    try rw [uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

set_option maxHeartbeats 400000000 in
/-- `specExact`: the same path, the sub-messages' sizes known only once compared with what was appended. -/
theorem mvccpb.Event.PbModelAppend.wp_proofExact
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelAppend.specExact (GF := GF) (hG := hG) := by
  intro l dq du pk pp us c b bs cached Hl
  wp_start as ⟨HT, HH, HP, #Hh, #Hk, HU, HUs, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave Hkp := sliceKeep_refl (V := w8) b Hwf
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  have hn1 : uint.nat (W64 1) < 2 ^ 61 := by decide
  have hn2 : uint.nat (W64 2) < 2 ^ 61 := by decide
  have hn3 : uint.nat (W64 3) < 2 ^ 61 := by decide
  have ht2 : uint.nat (W64 2) < 8 := by decide
  have ht0 : uint.nat (W64 0) < 8 := by decide
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨t, oh, ok, u⟩
  try simp only at hrc ⊢
  -- `Type`
  wp_join iprop(∃ bk : GoSlice, "b" ∷ b_ptr ↦ bk ∗ "m" ∷ m_ptr ↦ l ∗
      "HT" ∷ l.[mvccpb.Event, go!"Type"] ↦{dq} t ∗
      "Hb" ∷ bk ↦* (bs ++ (if W64 (sint.Z t) = 0 then [] else Wire.tag 1 0 ++ varintEnc (uint.nat (W64 (sint.Z t))))) ∗
      "Hcap" ∷ ownSliceCap w8 bk (DFrac.own 1) ∗ sliceKeep w8 b bk)
    with [b m HT Hb Hcap Hkp] as ⟨%bk0, b, m, HT, Hb, Hcap, Hkp⟩
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  · first
      | (wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b1' Hwf.1 $$ [$Hkp $Hk1]
         wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2' ⟨Hb, Hcap, Hk1⟩
         ihave Hkp := sliceKeep_trans b _ b2' Hwf.1 $$ [$Hkp $Hk1]
         try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_neg (show ¬ W64 (sint.Z t) = 0 from fun h => (show ¬ t = 0 by assumption) ((rangeReq_sext_eq_zero t).1 h)), ← List.append_assoc bs]
              iframe
              try iframe
              try iexact Hkp
              done)))
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)
           | (isplitr
              · ipureintro; rfl
              iexists _
              rw [if_pos ((rangeReq_sext_eq_zero (W32 0)).2 rfl), List.append_nil]
              iframe
              try iframe
              try iexact Hkp
              done)))
  rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optKv, optKv, Option.map]
  -- `Kv`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold kvRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pk h cached false) $$ [$Hpkg $Hh] as %k1 ⟨-, -⟩
       · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
       obtain ⟨kv1, hkv1⟩ : ∃ x, x = k1 := ⟨_, rfl⟩
       try wp_auto
       wp_apply (wp_AppendTag _ _ _ _ (by assumption) (by assumption)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hkp $Hk1']
       wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       iunfold kvRoC at Hh
       icases Hh with ⟨-, #Hhc, #Hhpb, -⟩
       iunfold kvCells at Hhc
       icases Hhc with ⟨%hks, %hvs, #Hhfl, #Hhk, #Hhv⟩
       iunfold pbMsg at Hhpb
       icases Hhpb with ⟨-, ⟨%hus, #HhU, #HhUs⟩, -⟩
       wp_apply (wp_KvAppend pk DFrac.discard DFrac.discard DFrac.discard DFrac.discard hks hvs hus h b2 _ cached Hphn)
         $$ [$Hhfl $Hhk $Hhv $HhU $HhUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc h).length = kvSize h := by first | exact kvEnc_length _ | exact kvEnc_length _
       simp only [List.length_append, hlen] at Hb2l Hb3l
       wp_if_destruct
       rotate_left
       · wp_alloc pe as Hpe
         try wp_auto
         iapply HΦ
         iframe
         iintro %He
         simp [interface.mkOk] at He
       have hk1 : sint.Z kv1 = kvSize h := by
         clear_props_except? [hkv1, Hwf, Hbl, hlen, Hb2l, Hb3l, Hif]; word
       all_goals (try wp_auto))
  -- `PrevKv`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold kvRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pp k cached false) $$ [$Hpkg $Hk] as %k2 ⟨-, -⟩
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
       wp_apply (wp_KvAppend pp DFrac.discard DFrac.discard DFrac.discard DFrac.discard kks kvs kus k b2 _ cached Hpkn)
         $$ [$Hkfl $Hkk $Hkv $HkU $HkUs $Hb $Hcap] as %b3 ⟨-, -, -, -, -, Hb, Hcap, Hk1'⟩
       ihave Hkp := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hkp $Hk1']
       ihave %Hb5l := ownSlice_len _ _ _ $$ Hb
       try wp_auto
       have hlen : (kvEnc k).length = kvSize k := by first | exact kvEnc_length _ | exact kvEnc_length _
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
    iframe HT HH HP HU HUs
    iintro -
    rw [eventEnc_unfold]
    simp only []
    try rw [← hkv1, uint_nat_of_sint _ _ hk1]
    try rw [← hkv2, uint_nat_of_sint _ _ hk2]
    simp only [Wire.FVal.payload, List.append_assoc, List.nil_append, List.append_nil]
    iframe

end proof

end EtcdGrove
end Perennial
