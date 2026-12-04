/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/HashKVResponse__PbModelSize.lean`: as
`CompactionResponse`'s, the `Header`'s size by its own `PbModelSize(cached)` (under its witness, the parent's,
when cached); then each scalar field's part (`Hash`: the varint of its zero extension; `CompactRevision`, `HashRevision`: tag and varint if non-zero) joined (`wp_join`) into the running sum claimed under the size bound (as `raftpb.Message`'s),
so the code after each field is proved once; the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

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

instance hashKVResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem hashKVRespFresh_split (l : Loc) (c : HashKVRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.HashKVResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then hashKVRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.HashKVResponse l c.uf (hashKVRespSize c) else True) ∗
      (if fr then hashKVRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold hashKVRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem hashKVRespSubFresh_hdr (ph : Loc) (h : HdrC) (z : w32) (x y : w64) (u : List w8) (fr : Bool) :
    (if fr then hashKVRespSubFresh (GF := GF) ph ⟨some h, z, x, y, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold hashKVRespSubFresh; iintro H; iexact H

theorem hashKVRespSubFresh_hdr' (ph : Loc) (h : HdrC) (z : w32) (x y : w64) (u : List w8) :
    hashKVRespSubFresh (GF := GF) ph ⟨some h, z, x, y, u⟩ ⊢ hdrFresh ph h := by
  unfold hashKVRespSubFresh; iintro H; iexact H

/-- The size before the scalars: `Header`'s part. -/
abbrev hashKVRespPre0 (c : HashKVRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

/-- The size before the `int64`s: `Header`'s and `Hash`'s parts. -/
abbrev hashKVRespPre (c : HashKVRespC) : Nat := hashKVRespPre0 c + varSize (W64 (uint.Z c.hash))

theorem hashKVRespSize_eq (c : HashKVRespC) :
    hashKVRespSize c = hashKVRespPre c + varSize c.compactRevision + varSize c.hashRevision + c.uf.length := by
  simp only [hashKVRespSize, hashKVRespPre, hashKVRespPre0]

theorem hashKVResp_hdrBound (c : HashKVRespC) (h : HdrC) (hh : c.header = some h)
    (hb : hashKVRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := hashKVRespSize_eq c
  simp only [hashKVRespPre, hashKVRespPre0, hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem hashKVResp_pre0 (c : HashKVRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (hashKVRespPre0 c : Nat) := by
  simp [hashKVRespPre0, hh, EtcdPb.optLenSize]

theorem hashKVResp_preH (c : HashKVRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : hashKVRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (hashKVRespPre0 c : Nat) := by
  have hs := hashKVRespSize_eq c
  simp only [hashKVRespPre, hashKVRespPre0, hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

/-- A set `int64`'s part (its tag and varint). -/
theorem hashKVResp_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem hashKVResp_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem hashKVResp_hashX (c : HashKVRespC) (nv : w64) (x : w32) (hxc : c.hash = x) (hx : ¬ x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre0 c : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 (uint.Z x))) : Int)) =
      (hashKVRespPre c : Nat) := by
  intro hb; subst hxc; have hs := hashKVRespSize_eq c
  simp only [hashKVRespPre] at hs ⊢
  exact hashKVResp_varStep nv (W64 (uint.Z c.hash)) _ (fun h => hx ((hashResp_zext_eq_zero _).1 h)) (hn hb)
    (by omega)

theorem hashKVResp_hash0 (c : HashKVRespC) (nv : w64) (x : w32) (hxc : c.hash = x) (hx : x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre0 c : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c : Nat) := by
  intro hb; subst hx; simp only [hashKVRespPre]; rw [hxc]
  exact hashKVResp_var0 nv (W64 (uint.Z (0 : w32))) _ rfl (hn hb)

theorem hashKVResp_idX (c : HashKVRespC) (nv x : w64) (hxc : c.compactRevision = x) (hx : ¬ x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (hashKVRespPre c + varSize c.compactRevision : Nat) := by
  intro hb; subst hxc; have hs := hashKVRespSize_eq c
  exact hashKVResp_varStep nv c.compactRevision _ hx (hn hb) (by omega)

theorem hashKVResp_id0 (c : HashKVRespC) (nv x : w64) (hxc : c.compactRevision = x) (hx : x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c + varSize c.compactRevision : Nat) := by
  intro hb; subst hxc; exact hashKVResp_var0 nv c.compactRevision _ hx (hn hb)

theorem hashKVResp_ttlX (c : HashKVRespC) (nv x : w64) (hxc : c.hashRevision = x) (hx : ¬ x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c + varSize c.compactRevision : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (hashKVRespPre c + varSize c.compactRevision + varSize c.hashRevision : Nat) := by
  intro hb; subst hxc; have hs := hashKVRespSize_eq c
  exact hashKVResp_varStep nv c.hashRevision _ hx (hn hb) (by omega)

theorem hashKVResp_ttl0 (c : HashKVRespC) (nv x : w64) (hxc : c.hashRevision = x) (hx : x = 0)
    (hn : hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c + varSize c.compactRevision : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z nv = (hashKVRespPre c + varSize c.compactRevision + varSize c.hashRevision : Nat) := by
  intro hb; subst hxc; exact hashKVResp_var0 nv c.hashRevision _ hx (hn hb)

/-- The size after the scalars and the unknown fields. -/
theorem hashKVResp_end (c : HashKVRespC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : hashKVRespSize c < 2 ^ 63 →
      sint.Z nv = (hashKVRespPre c + varSize c.compactRevision + varSize c.hashRevision : Nat)) :
    hashKVRespSize c < 2 ^ 63 → sint.Z (nv + L) = hashKVRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := hashKVRespSize_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem HashKVResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    HashKVResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := hashKVRespRoC_cells l c $$ Hro
  iunfold hashKVRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold hashKVRespSubs at Hsubs
  icases Hsubs with ⟨%ph, #HH, #HZ, #HI, #HT, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := hashKVRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.HashKVResponse l c.uf (hashKVRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.HashKVResponse l c.uf γ sc o (hashKVRespSize c) fr $$ Ho Hset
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
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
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
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, z, x, y, u⟩
  all_goals simp only [optHdr] at Huf Hul ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := hashKVRespSubFresh_hdr ph _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hnz" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv = (hashKVRespPre0 rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact hashKVResp_pre0 rc (by subst hrc; rfl)
        | exact hashKVResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (hashKVResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nvz, n, %Hnz⟩
  -- `Hash`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn0" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv0 = (hashKVRespPre rc : Nat)⌝)
      with [n m] as ⟨%nv0, n, m, %Hn0⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv1 = (hashKVRespPre rc + varSize rc.compactRevision : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `HashRevision`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv2 = (hashKVRespPre rc + varSize rc.compactRevision + varSize rc.hashRevision : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : hashKVRespSize rc < 2 ^ 63 → sint.Z M = hashKVRespSize rc := by
      rw [hM]; exact hashKVResp_end rc _ us.len hul' Hnv2
    subst hrc
    rw [← hM] at Hif ⊢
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
    imod pbCacheSt_store_set etcdserverpb.HashKVResponse l _ γ sc' o' _ _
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
      all_goals (try (exfalso; revert Hc; simp; done))
      all_goals
        unfold hashKVRespFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold hashKVRespSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [hashKVRespSize, EtcdPb.optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem hashKVRespOwnPre_split (sc : w32) (ph : Loc) (c : HashKVRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (hashKVRespSize c)⌝ ∗ hashKVRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (hashKVRespSize c)⌝ ∗
        (if cached then hashKVRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem HashKVResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    HashKVResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := hashKVRespOwnPre_split sc ph c cached $$ Hpre
  iunfold hashKVRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hz, hcr, hhr, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, Zv, CRv, HRv, us, S⟩
  simp only at hph hz hcr hhr hsc Hul ⊢
  subst PH Zv CRv HRv S
  iStructNamed Hl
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
    · unfold hashKVRespOwnP
      iexists (etcdserverpb.HashKVResponse.mk st ph c.hash c.compactRevision c.hashRevision us _)
      isplitl [state Header Hash CompactRevision HashRevision unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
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
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, z, x, y, u⟩
  all_goals simp only [optHdr] at Huf Hul ⊢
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
         | (wp_apply (wp_HdrSize ph h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_HdrSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply hashKVRespSubFresh_hdr' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hnz" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv = (hashKVRespPre0 rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact hashKVResp_pre0 rc (by subst hrc; rfl)
        | exact hashKVResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (hashKVResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nvz, n, %Hnz⟩
  -- `Hash`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗
        "Hash" ∷ l.[etcdserverpb.HashKVResponse, go!"Hash"] ↦ z ∗
        "%Hn0" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv0 = (hashKVRespPre rc : Nat)⌝)
      with [n m Hash] as ⟨%nv0, n, m, Hash, %Hn0⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact hashKVResp_hashX rc nvz _ (by subst hrc; rfl) _g Hnz)
             | exact hashKVResp_hash0 rc nvz _ (by subst hrc; rfl) (by first | rfl | assumption) Hnz)
  -- `CompactRevision`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "CompactRevision" ∷ l.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦ x ∗
        "%Hnv1" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv1 = (hashKVRespPre rc + varSize rc.compactRevision : Nat)⌝)
      with [n m CompactRevision] as ⟨%nv1, n, m, CompactRevision, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact hashKVResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact hashKVResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `HashRevision`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "HashRevision" ∷ l.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦ y ∗
        "%Hnv2" ∷ ⌜hashKVRespSize rc < 2 ^ 63 → sint.Z nv2 = (hashKVRespPre rc + varSize rc.compactRevision + varSize rc.hashRevision : Nat)⌝)
      with [n m HashRevision] as ⟨%nv2, n, m, HashRevision, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact hashKVResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact hashKVResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : hashKVRespSize rc < 2 ^ 63 → sint.Z M = hashKVRespSize rc := by
      rw [hM]; exact hashKVResp_end rc _ us.len hul' Hnv2
    subst hrc
    rw [← hM] at Hif ⊢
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
    isplitl [state Header Hash CompactRevision HashRevision unknownFields sizeCache HUs]
    · unfold hashKVRespOwnP
      iexists (etcdserverpb.HashKVResponse.mk st _ _ _ _ us _)
      isplitl [state Header Hash CompactRevision HashRevision unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      simp only [optHdr]
      try iframe #
      try iframe
      try (iexists du; iexact HUs)
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · iintro %Hc
      first
        | iexact Hsf
        | (unfold hashKVRespSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [hashKVRespSize, EtcdPb.optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

end proof

end EtcdGrove
end Perennial
