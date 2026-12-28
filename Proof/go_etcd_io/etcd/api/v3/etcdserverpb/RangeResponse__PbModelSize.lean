/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeResponse__PbModelSize.lean`: as
`CompactionResponse`'s (the `Header` by its own `PbModelSize(cached)`, under its witness when cached), then
a range loop over `Kvs` (as `raftpb.ConfChangeV2`'s, `PbEncLoop.lean`'s
`sizeStep`): each element's size by `KeyValue`'s `PbModelSize(cached)` (under its witness when cached),
the running sum `kvRepSize` of the elements so far, and, uncached, their witnesses collected; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -5% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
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

instance rangeResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem rangeResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem rangeResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem rangeRespFresh_split (l : Loc) (c : RangeRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then rangeRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.RangeResponse l c.uf (rangeRespSize c) else True) ∗
      (if fr then rangeRespSubFresh ph ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold rangeRespFresh
    iintro #HH #HP #HS ⟨#Hpf, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem rangeRespSubFresh_hdr (ph : Loc) (ps : List Loc) (h : HdrC) (ks : List KvC) (mo : Bool) (x : w64)
    (u : List w8) (fr : Bool) :
    (if fr then rangeRespSubFresh (GF := GF) ph ps ⟨some h, ks, mo, x, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem rangeRespSubFresh_kv (ph : Loc) (ps : List Loc) (c : RangeRespC) (j : Nat) (p : Loc) (k : KvC)
    (hp : ps[j]? = some p) (hk : c.kvs[j]? = some k) (fr : Bool) :
    (if fr then rangeRespSubFresh (GF := GF) ph ps c else True) ⊢ (if fr then kvFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem rangeResp_kvFresh_acc_step (ps : List Loc) (ks : List KvC) (j : Nat) (p : Loc) (k : KvC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → kvSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, kvFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ kvFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), kvFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem rangeResp_kvRecSize_of_mem_le (ks : List KvC) (j : Nat) (k : KvC) (hk : ks[j]? = some k) :
    kvRecSize k ≤ kvRepSize ks :=
  kvRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem rangeResp_kvRepSize_take_le (ks : List KvC) (j : Nat) : kvRepSize (ks.take j) ≤ kvRepSize ks := by
  unfold kvRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: `Header`'s part. -/
abbrev rangeRespPre (c : RangeRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

/-- The size after the loop: `More`'s and `Count`'s parts. -/
abbrev rangeRespTail (c : RangeRespC) : Nat := (if c.more then 2 else 0) + varSize c.count

theorem rangeRespSize_eq (c : RangeRespC) :
    rangeRespSize c = rangeRespPre c + kvRepSize c.kvs + rangeRespTail c + c.uf.length := by
  simp only [rangeRespSize, rangeRespPre, rangeRespTail]; omega

/-- One element's size added to the running sum. -/
theorem rangeResp_loopStep (c : RangeRespC) (j : Nat) (k : KvC) (hk : c.kvs[j]? = some k)
    (nv kw : w64) (hn : rangeRespSize c < 2 ^ 63 → sint.Z nv = (rangeRespPre c + kvRepSize (c.kvs.take j) : Nat))
    (hkw : kvSize k < 2 ^ 63 → sint.Z kw = kvSize k) :
    rangeRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (rangeRespPre c + kvRepSize (c.kvs.take (j + 1)) : Nat) := by
  intro hb
  have hle := rangeResp_kvRepSize_take_le c.kvs (j + 1)
  rw [kvRepSize_take_succ c.kvs j k hk] at hle ⊢
  have hs := rangeRespSize_eq c
  have hkr : kvRecSize k = 1 + varintSize (kvSize k) + kvSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((rangeRespPre c + kvRepSize (c.kvs.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem rangeResp_loopEnd (c : RangeRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : rangeRespSize c < 2 ^ 63 → sint.Z nv = (rangeRespPre c + kvRepSize c.kvs + rangeRespTail c : Nat)) :
    rangeRespSize c < 2 ^ 63 → sint.Z (nv + L) = rangeRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [rangeRespSize_eq] at hb; omega)]
  rw [rangeRespSize_eq]
  push_cast; omega

/-- The size before the loop, in each of its two forms. -/
theorem rangeResp_pre0 (u : List w8) (ks : List KvC) (mo : Bool) (x : w64) :
    sint.Z (W64 0) = (rangeRespPre ⟨none, ks, mo, x, u⟩ + kvRepSize (ks.take 0) : Nat) := by
  simp [rangeRespPre, EtcdPb.optLenSize, kvRepSize]

theorem rangeResp_preH (h : HdrC) (u : List w8) (ks : List KvC) (mo : Bool) (x : w64) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : rangeRespSize ⟨some h, ks, mo, x, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) =
      (rangeRespPre ⟨some h, ks, mo, x, u⟩ + kvRepSize (ks.take 0) : Nat) := by
  rw [rangeRespSize_eq] at hb
  simp only [rangeRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp [kvRepSize]

/-- A set `bool` field's part (its varint, one byte). -/
theorem rangeResp_stepB (nv e : w64) (A : Nat) (he : uint.nat e = 1) (hn : sint.Z nv = A) (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat e) : Int)) = A + 2 := by
  rw [he]
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

/-- `More`'s part after the loop: set (its tag and the one-byte varint of `1`). -/
theorem rangeResp_moreT (c : RangeRespC) (nv : w64) (hm : c.more = true)
    (hn : rangeRespSize c < 2 ^ 63 → sint.Z nv = (rangeRespPre c + kvRepSize c.kvs : Nat)) :
    rangeRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) =
      (rangeRespPre c + kvRepSize c.kvs + (if c.more then 2 else 0) : Nat) := by
  intro hb
  have hs := rangeRespSize_eq c
  simp only [rangeRespTail, hm, ↓reduceIte] at hs ⊢
  have h := rangeResp_stepB nv (W64 1) _ rfl (hn hb) (by omega)
  rw [show uint.nat (W64 1) = 1 from rfl] at h
  rw [h]; push_cast; omega

/-- `More`'s part after the loop: unset. -/
theorem rangeResp_moreF (c : RangeRespC) (nv : w64) (hm : c.more = false)
    (hn : rangeRespSize c < 2 ^ 63 → sint.Z nv = (rangeRespPre c + kvRepSize c.kvs : Nat)) :
    rangeRespSize c < 2 ^ 63 → sint.Z nv =
      (rangeRespPre c + kvRepSize c.kvs + (if c.more then 2 else 0) : Nat) := by
  intro hb; rw [hn hb, hm]; simp

/-- `Count`'s part after `More`'s: set. -/
theorem rangeResp_countX (c : RangeRespC) (nv x : w64) (hxc : c.count = x) (hx : ¬ x = 0)
    (hn : rangeRespSize c < 2 ^ 63 →
      sint.Z nv = (rangeRespPre c + kvRepSize c.kvs + (if c.more then 2 else 0) : Nat)) :
    rangeRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (rangeRespPre c + kvRepSize c.kvs + rangeRespTail c : Nat) := by
  intro hb
  subst hxc
  have hs := rangeRespSize_eq c
  have ht : rangeRespTail c = (if c.more then 2 else 0) + (1 + varintSize (uint.nat c.count)) := by
    unfold rangeRespTail varSize; rw [if_neg hx]
  rw [ht] at hs ⊢
  rw [sizeStep1 nv c.count _ (hn hb) (by rw [show (uint.Z c.count).toNat = uint.nat c.count from rfl]; omega)]
  rw [show (uint.Z c.count).toNat = uint.nat c.count from rfl]
  push_cast; omega

/-- `Count`'s part after `More`'s: unset. -/
theorem rangeResp_count0 (c : RangeRespC) (nv x : w64) (hxc : c.count = x) (hx : x = 0)
    (hn : rangeRespSize c < 2 ^ 63 →
      sint.Z nv = (rangeRespPre c + kvRepSize c.kvs + (if c.more then 2 else 0) : Nat)) :
    rangeRespSize c < 2 ^ 63 → sint.Z nv = (rangeRespPre c + kvRepSize c.kvs + rangeRespTail c : Nat) := by
  intro hb; subst hxc; rw [hn hb]; unfold rangeRespTail varSize; rw [if_pos hx]; simp

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := rangeRespRoC_cells l c $$ Hro
  iunfold rangeRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold rangeRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #HM, #HC, #Hh, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := rangeRespFresh_split l c ph ss ps fr $$ HH HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.RangeResponse l c.uf (rangeRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.RangeResponse l c.uf γ sc o (rangeRespSize c) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h.1
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, ks, mo, x, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := rangeRespSubFresh_hdr ph ps _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.kvs = ks ∧ rangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (rangeRespPre rc + kvRepSize (rc.kvs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      try have hfr' := hcf rfl hb
      first
        | exact rangeResp_pre0 u ks mo x
        | exact rangeResp_preH _ u ks mo x k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr hfr')
            (by rw [rangeRespSize_eq] at hb; simp [rangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := rangeRespSubFresh_kv _ ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.kvs[j]? = some en := by subst hrc; exact hen
      have hkb : rangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := rangeResp_kvRecSize_of_mem_le rc.kvs j en hen'
        rw [rangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (rangeResp_kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl (by rw [← hrc]; exact h.2); subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      intro hT
      try have hfr' := hcf rfl (by rw [← hrc]; exact hT)
      exact rangeResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr hfr') hb | exact Hkw trivial hb | exact Hkw hb) hT
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.kvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : rangeRespSize rc < 2 ^ 63 → sint.Z nv = (rangeRespPre rc + kvRepSize rc.kvs : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- `More`
      wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
          "%Hn1" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv1 = (rangeRespPre rc + kvRepSize rc.kvs + (if rc.more then 2 else 0) : Nat)⌝)
        with [n m] as ⟨%nv1, n, m, %Hn1⟩
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      -- `Count`
      wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
          "%Hn2" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv2 = (rangeRespPre rc + kvRepSize rc.kvs + rangeRespTail rc : Nat)⌝)
        with [n m] as ⟨%nv2, n, m, %Hn2⟩
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      -- the unknown fields, then the cache
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : rangeRespSize rc < 2 ^ 63 → sint.Z M = rangeRespSize rc := by
          rw [hM]
          exact rangeResp_loopEnd rc _ us.len hul' Hn2
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
        icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc'
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        imod pbCacheSt_store_set etcdserverpb.RangeResponse l _ γ sc' o' _ _
            (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
              (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact key
        · iintro %Hc
          first
            | (exfalso; revert Hc; simp; done)
            | (unfold rangeRespFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _, _
               iframe HH HP HS
               unfold rangeRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc.2
                      rw [rangeRespSize_eq] at this
                      simp only [rangeRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem rangeRespOwnPre_split (sc : w32) (ph : Loc) (ps : List Loc) (c : RangeRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (rangeRespSize c)⌝ ∗ rangeRespSubFresh (GF := GF) ph ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (rangeRespSize c)⌝ ∗
        (if cached then rangeRespSubFresh ph ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem RangeResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := rangeRespOwnPre_split sc ph ps c cached $$ Hpre
  iunfold rangeRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hss, hmo, hco, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, SS, MO, CO, us, S⟩
  simp only at hph hss hmo hco hsc Hul ⊢
  subst PH SS MO CO S
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl0]; wp_auto)
  rotate_left
  -- cached: the size cache (the size: the caller's premise)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold rangeRespOwnP
      iexists (etcdserverpb.RangeResponse.mk st ph ss c.more c.count us _)
      isplitl [state Header Kvs More Count unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      refine ⟨?_, hsc⟩
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %_; iexact Hsf
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, ks, mo, x, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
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
       first
         | ihave #Hhf := rangeRespSubFresh_hdr ph ps _ _ _ _ _ _ $$ Hsf
         | (ihave #Hsf0 := Hsf
            iunfold rangeRespSubFresh at Hsf0
            icases Hsf0 with ⟨#H, -⟩
            ihave #Hhf := rangeResp_iteT _ $$ H)
         | ihave #Hhf := rangeResp_iteF (hdrFresh (GF := GF) ph h)
       wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.kvs = ks ∧ rangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (rangeRespPre rc + kvRepSize (rc.kvs.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      first
        | exact rangeResp_pre0 u ks mo x
        | exact rangeResp_preH _ u ks mo x k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl)
            (by rw [rangeRespSize_eq] at hb; simp [rangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := rangeRespSubFresh_kv _ ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold rangeRespSubFresh at Hsf'
           icases Hsf' with ⟨-, #H⟩
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := rangeResp_iteT _ $$ H')
        | ihave #Hxf := rangeResp_iteF (kvFresh (GF := GF) p en)
      wp_apply (wp_KvSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.kvs[j]? = some en := by subst hrc; exact hen
      have hkb : rangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := rangeResp_kvRecSize_of_mem_le rc.kvs j en hen'
        rw [rangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (rangeResp_kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact rangeResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr rfl) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.kvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : rangeRespSize rc < 2 ^ 63 → sint.Z nv = (rangeRespPre rc + kvRepSize rc.kvs : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- `More`
      wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
          "More" ∷ l.[etcdserverpb.RangeResponse, go!"More"] ↦ mo ∗
          "%Hn1" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv1 = (rangeRespPre rc + kvRepSize rc.kvs + (if rc.more then 2 else 0) : Nat)⌝)
        with [n m More] as ⟨%nv1, n, m, More, %Hn1⟩
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      -- `Count`
      wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
          "Count" ∷ l.[etcdserverpb.RangeResponse, go!"Count"] ↦ x ∗
          "%Hn2" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv2 = (rangeRespPre rc + kvRepSize rc.kvs + rangeRespTail rc : Nat)⌝)
        with [n m Count] as ⟨%nv2, n, m, Count, %Hn2⟩
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      -- the unknown fields, then the cache
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : rangeRespSize rc < 2 ^ 63 → sint.Z M = rangeRespSize rc := by
          rw [hM]
          exact rangeResp_loopEnd rc _ us.len hul' Hn2
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
        iintro Hclose
        inext
        iexists _
        iframe sizeCache
        iintro sizeCache
        imod Hclose with -
        imodintro
        wp_auto
        iapply HΦ
        iexists _
        isplitl [state Header Kvs More Count unknownFields sizeCache HUs HS]
        · unfold rangeRespOwnP
          iexists (etcdserverpb.RangeResponse.mk st _ _ _ _ us _)
          isplitl [state Header Kvs More Count unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
          simp only [optHdr]
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold rangeRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc
                      rw [rangeRespSize_eq] at this
                      simp only [rangeRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc))

set_option maxHeartbeats 400000000 in
/-- `specHdrLent`: `wp_proof`'s uncached walk, the header by its `specLent`, the store by
`pbCacheSt_store_lent` over the whole lent reply (`rangeRespLent_cells`). -/
theorem RangeResponse.PbModelSize.wp_proofHdrLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) := by
  intro l c dqI dqR
  wp_start as Hlent
  iunfold rangeRespLent at Hlent
  icases Hlent with ⟨%Hl, Hsubs, #Hpb, %Huf⟩
  iunfold rangeRespSubsLent at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #HM, #HC, Hh, #Hks⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  ihave #Hsf : iprop(True) $$ []
  · itrivial
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, ks, mo, x, u⟩
  all_goals simp only [optHdrLent] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       try wp_auto
       try simp only [Hph, decide_true, Bool.not_true]
       try wp_auto)
    | (iunfold hdrLent at Hh
       icases Hh with ⟨%Hphn, Hhr⟩
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSizeLent ph _ dqI dqR) $$ [$Hpkg Hhr] as %k1 ⟨%Hk1L, Hh⟩
       · iunfold hdrLent
         isplitr
         · ipureintro; exact Hphn
         iexact Hhr
       have Hk1 := fun (_ : false = false ∨ false = true) => Hk1L
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.kvs = ks ∧ rangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (rangeRespPre rc + kvRepSize (rc.kvs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      first
        | exact rangeResp_pre0 u ks mo x
        | exact rangeResp_preH _ u ks mo x k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
            (by rw [rangeRespSize_eq] at hb; simp [rangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf : iprop(if false = true then kvFresh p en else True) $$ []
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en _ false) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.kvs[j]? = some en := by subst hrc; exact hen
      have hkb : rangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := rangeResp_kvRecSize_of_mem_le rc.kvs j en hen'
        rw [rangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (rangeResp_kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact rangeResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (hcf rfl)) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.kvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : rangeRespSize rc < 2 ^ 63 → sint.Z nv = (rangeRespPre rc + kvRepSize rc.kvs : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- `More`
      wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
          "%Hn1" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv1 = (rangeRespPre rc + kvRepSize rc.kvs + (if rc.more then 2 else 0) : Nat)⌝)
        with [n m] as ⟨%nv1, n, m, %Hn1⟩
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      · first
          | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : rc.more = true := (by subst hrc; first | rfl | assumption); exact rangeResp_moreT rc nv _g Hn')
               | (have _g : rc.more = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption)); exact rangeResp_moreF rc nv _g Hn'))
      -- `Count`
      wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
          "%Hn2" ∷ ⌜rangeRespSize rc < 2 ^ 63 →
            sint.Z nv2 = (rangeRespPre rc + kvRepSize rc.kvs + rangeRespTail rc : Nat)⌝)
        with [n m] as ⟨%nv2, n, m, %Hn2⟩
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ x = 0 := (by assumption); exact rangeResp_countX rc nv1 _ (by subst hrc; rfl) _g Hn1)
               | exact rangeResp_count0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | exact Hif) Hn1)
      -- the unknown fields, then the cache
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : rangeRespSize rc < 2 ^ 63 → sint.Z M = rangeRespSize rc := by
          rw [hM]
          exact rangeResp_loopEnd rc _ us.len hul' Hn2
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
        icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc'
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        first
          | imod pbCacheSt_store_lent etcdserverpb.RangeResponse l _ γ sc' o' _ _
              (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
                (key hsz)) _ _ (rangeRespLent_cells l dqI dqR _)
              $$ Ho [Hh] with ⟨HR, %o'', Ho⟩
          | imod pbCacheSt_store_lent etcdserverpb.RangeResponse l _ γ sc' o' _ _
              (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
                (key hsz)) _ _ (rangeRespLent_cells l dqI dqR _)
              $$ Ho [] with ⟨HR, %o'', Ho⟩
        · iunfold rangeRespLent
          isplitr
          · ipureintro; exact Hl
          isplitl
          · iunfold rangeRespSubsLent
            simp only [optHdrLent]
            iexists _, _, _
            iframe HH HP HS HM HC Hks
            all_goals first | iexact Hh | (ipureintro; first | assumption | rfl | trivial) | skip
          isplitr
          · iexact Hpb
          · ipureintro; exact Huf
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        iframe HR
        ipureintro; exact key


end proof

end EtcdGrove
end Perennial
