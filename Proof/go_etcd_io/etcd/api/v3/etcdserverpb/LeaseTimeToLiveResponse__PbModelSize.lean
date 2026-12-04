/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseTimeToLiveResponse__PbModelSize.lean`: as
`LeaseGrantResponse`'s, the `Header`'s size by its own `PbModelSize(cached)` (under its witness, the parent's,
when cached), then each `int64`'s part (`ID`, `TTL`, `GrantedTTL`: tag and varint if non-zero) joined
(`wp_join`) into the running sum claimed under the size bound; then a range loop over `Keys` (as
`LeaseLeasesResponse`'s over `Leases`, `PbEncLoop.lean`'s `sizeStep`): each key's tag, length and bytes, its
length read off its frozen slice, the running sum `bytesRepSize` of the keys so far; the cache stored into the
level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelSize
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

instance leaseTTLResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem leaseTTLRespFresh_split (l : Loc) (c : LeaseTTLRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.LeaseTimeToLiveResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then leaseTTLRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.LeaseTimeToLiveResponse l c.uf (leaseTTLRespSize c) else True) ∗
      (if fr then leaseTTLRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold leaseTTLRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem leaseTTLRespSubFresh_hdr (ph : Loc) (h : HdrC) (x y z : w64) (ks : List (List w8)) (u : List w8) (fr : Bool) :
    (if fr then leaseTTLRespSubFresh (GF := GF) ph ⟨some h, x, y, z, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseTTLRespSubFresh; iintro H; iexact H

theorem leaseTTLRespSubFresh_hdr' (ph : Loc) (h : HdrC) (x y z : w64) (ks : List (List w8)) (u : List w8) :
    leaseTTLRespSubFresh (GF := GF) ph ⟨some h, x, y, z, ks, u⟩ ⊢ hdrFresh ph h := by
  unfold leaseTTLRespSubFresh; iintro H; iexact H

/-- The size before the scalars: `Header`'s part. -/
abbrev leaseTTLRespPre (c : LeaseTTLRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

theorem leaseTTLRespSize_eq (c : LeaseTTLRespC) :
    leaseTTLRespSize c = leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl +
      bytesRepSize c.keys + c.uf.length := by
  simp only [leaseTTLRespSize, leaseTTLRespPre]

theorem leaseTTLResp_hdrBound (c : LeaseTTLRespC) (h : HdrC) (hh : c.header = some h)
    (hb : leaseTTLRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := leaseTTLRespSize_eq c
  simp only [leaseTTLRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem leaseTTLResp_pre0 (c : LeaseTTLRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (leaseTTLRespPre c : Nat) := by
  simp [leaseTTLRespPre, hh, EtcdPb.optLenSize]

theorem leaseTTLResp_preH (c : LeaseTTLRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : leaseTTLRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (leaseTTLRespPre c : Nat) := by
  have hs := leaseTTLRespSize_eq c
  simp only [leaseTTLRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

/-- A set `int64`'s part (its tag and varint). -/
theorem leaseTTLResp_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem leaseTTLResp_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem leaseTTLResp_idX (c : LeaseTTLRespC) (nv x : w64) (hxc : c.id = x) (hx : ¬ x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (leaseTTLRespPre c + varSize c.id : Nat) := by
  intro hb; subst hxc; have hs := leaseTTLRespSize_eq c
  exact leaseTTLResp_varStep nv c.id _ hx (hn hb) (by omega)

theorem leaseTTLResp_id0 (c : LeaseTTLRespC) (nv x : w64) (hxc : c.id = x) (hx : x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id : Nat) := by
  intro hb; subst hxc; exact leaseTTLResp_var0 nv c.id _ hx (hn hb)

theorem leaseTTLResp_ttlX (c : LeaseTTLRespC) (nv x : w64) (hxc : c.ttl = x) (hx : ¬ x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (leaseTTLRespPre c + varSize c.id + varSize c.ttl : Nat) := by
  intro hb; subst hxc; have hs := leaseTTLRespSize_eq c
  exact leaseTTLResp_varStep nv c.ttl _ hx (hn hb) (by omega)

theorem leaseTTLResp_ttl0 (c : LeaseTTLRespC) (nv x : w64) (hxc : c.ttl = x) (hx : x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id + varSize c.ttl : Nat) := by
  intro hb; subst hxc; exact leaseTTLResp_var0 nv c.ttl _ hx (hn hb)

theorem leaseTTLResp_gttlX (c : LeaseTTLRespC) (nv x : w64) (hxc : c.grantedTtl = x) (hx : ¬ x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id + varSize c.ttl : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl : Nat) := by
  intro hb; subst hxc; have hs := leaseTTLRespSize_eq c
  exact leaseTTLResp_varStep nv c.grantedTtl _ hx (hn hb) (by omega)

theorem leaseTTLResp_gttl0 (c : LeaseTTLRespC) (nv x : w64) (hxc : c.grantedTtl = x) (hx : x = 0)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre c + varSize c.id + varSize c.ttl : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 →
      sint.Z nv = (leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl : Nat) := by
  intro hb; subst hxc; exact leaseTTLResp_var0 nv c.grantedTtl _ hx (hn hb)

/-- The size before the loop: `Header`'s part and the scalars'. -/
abbrev leaseTTLRespP3 (c : LeaseTTLRespC) : Nat :=
  leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl

theorem bytesRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The loop's start: the scalars' part, no key yet. -/
theorem leaseTTLResp_loop0 (c : LeaseTTLRespC) (nv : w64)
    (hn : leaseTTLRespSize c < 2 ^ 63 →
      sint.Z nv = (leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespP3 c + bytesRepSize (c.keys.take 0) : Nat) := by
  intro hb; rw [hn hb]; simp [leaseTTLRespP3, bytesRepSize]

/-- One key's part added to the running sum (its slice's length `L`). -/
theorem leaseTTLResp_loopStep (c : LeaseTTLRespC) (j : Nat) (k : List w8) (hk : c.keys[j]? = some k)
    (nv L : w64) (hL : k.length = sint.nat L ∧ 0 ≤ sint.Z L)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespP3 c + bytesRepSize (c.keys.take j) : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) =
        (leaseTTLRespP3 c + bytesRepSize (c.keys.take (j + 1)) : Nat) := by
  intro hb
  have hle := bytesRepSize_take_le c.keys (j + 1)
  rw [bytesRepSize_take_succ c.keys j k hk] at hle ⊢
  have hs := leaseTTLRespSize_eq c
  have hP3 : leaseTTLRespP3 c = leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl := rfl
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hu : uint.nat L = k.length := models_lab.pbcodec.uintOfSint L k.length hL
  have hLz : sint.Z L = k.length := by have := hL.2; word
  have hn' : sint.Z nv = ((leaseTTLRespP3 c + bytesRepSize (c.keys.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv L _ _ hn' hLz (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem leaseTTLResp_loopEnd (c : LeaseTTLRespC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : leaseTTLRespSize c < 2 ^ 63 → sint.Z nv = (leaseTTLRespP3 c + bytesRepSize c.keys : Nat)) :
    leaseTTLRespSize c < 2 ^ 63 → sint.Z (nv + L) = leaseTTLRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := leaseTTLRespSize_eq c
  have hP3 : leaseTTLRespP3 c = leaseTTLRespPre c + varSize c.id + varSize c.ttl + varSize c.grantedTtl := rfl
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseTimeToLiveResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseTimeToLiveResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := leaseTTLRespRoC_cells l c $$ Hro
  iunfold leaseTTLRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold leaseTTLRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ks, %ss, #HH, #HI, #HT, #HG, #HK, #HS, #Hk, #Hh⟩
  iunfold keysFz at Hk
  ihave ⟨Hpf, #Hsf⟩ := leaseTTLRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.LeaseTimeToLiveResponse l c.uf (leaseTTLRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hk
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.LeaseTimeToLiveResponse l c.uf γ sc o (leaseTTLRespSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨_ | h, x, y, z, kl, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := leaseTTLRespSubFresh_hdr ph _ _ _ _ _ _ fr $$ Hsf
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
        "%Hn0" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact leaseTTLResp_pre0 rc (by subst hrc; rfl)
        | exact leaseTTLResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (leaseTTLResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv1 = (leaseTTLRespPre rc + varSize rc.id : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `TTL`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv2 = (leaseTTLRespPre rc + varSize rc.id + varSize rc.ttl : Nat)⌝)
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
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- `GrantedTTL`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv3 = (leaseTTLRespPre rc + varSize rc.id + varSize rc.ttl + varSize rc.grantedTtl : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
  -- `Keys`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoSlice), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 →
          sint.Z nv = (leaseTTLRespP3 rc + bytesRepSize (rc.keys.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, leaseTTLResp_loop0 rc nv3 Hnv3⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ks.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ss[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => (a ↦*□ b : IProp GF)) hp hen $$ Hk
      ihave %Hxl := ownSlice_len _ _ _ $$ Hx
      wp_apply (wp_load_slice_index (V := GoSlice) ks (sint.Z (W64 (j : Int))) ss DFrac.discard p h0) as HS'
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseTTLResp_loopStep rc j en (by subst hrc; exact hen) nv p.len Hxl Hn
    · have hc := rangeIdx_end j ks.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.keys = kl := by subst hrc; rfl
      have Hn' : leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv = (leaseTTLRespP3 rc + bytesRepSize rc.keys : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      have key0 := leaseTTLResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : leaseTTLRespSize rc < 2 ^ 63 → sint.Z M = leaseTTLRespSize rc := by
          rw [hM]; exact key0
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
        imod pbCacheSt_store_set etcdserverpb.LeaseTimeToLiveResponse l _ γ sc' o' _ _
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
            unfold leaseTTLRespFresh
            isplitl [Hrf]
            · unfold pbFresh pbCacheInv
              iexists γ
              iframe Hinv
              iapply Hrf
              ipureintro; exact Hc.2
            iexists _
            iframe HH
            unfold leaseTTLRespSubFresh
            simp only
            first
              | (iapply Hhfr
                 ipureintro
                 have := Hc.2
                 simp only [leaseTTLRespSize, EtcdPb.optLenSize, Option.map] at this
                 first | exact ⟨Hc.1, by omega⟩ | omega)
              | itrivial


/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem leaseTTLRespOwnPre_split (sc : w32) (ph : Loc) (c : LeaseTTLRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (leaseTTLRespSize c)⌝ ∗ leaseTTLRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (leaseTTLRespSize c)⌝ ∗
        (if cached then leaseTTLRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem LeaseTimeToLiveResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseTimeToLiveResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ks ss cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := leaseTTLRespOwnPre_split sc ph c cached $$ Hpre
  iunfold leaseTTLRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hk, ⟨%du, HUs⟩⟩
  iunfold keysFz at Hk
  obtain ⟨hph, hid, httl, hgt, hks, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hk
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, IDv, TTLv, GTv, KS, us, S⟩
  simp only at hph hid httl hgt hks hsc Hul ⊢
  subst PH IDv TTLv GTv KS S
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
    · unfold leaseTTLRespOwnP
      iexists (etcdserverpb.LeaseTimeToLiveResponse.mk st ph c.id c.ttl c.grantedTtl ks us _)
      isplitl [state Header ID TTL GrantedTTL Keys unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iunfold keysFz
      iframe Hh Hk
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
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, y, z, kl, u⟩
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
         | (wp_apply (wp_HdrSize ph h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_HdrSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply leaseTTLRespSubFresh_hdr' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv = (leaseTTLRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact leaseTTLResp_pre0 rc (by subst hrc; rfl)
        | exact leaseTTLResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (leaseTTLResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "ID" ∷ l.[etcdserverpb.LeaseTimeToLiveResponse, go!"ID"] ↦ x ∗
        "%Hnv1" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv1 = (leaseTTLRespPre rc + varSize rc.id : Nat)⌝)
      with [n m ID] as ⟨%nv1, n, m, ID, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact leaseTTLResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact leaseTTLResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `TTL`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "TTL" ∷ l.[etcdserverpb.LeaseTimeToLiveResponse, go!"TTL"] ↦ y ∗
        "%Hnv2" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv2 = (leaseTTLRespPre rc + varSize rc.id + varSize rc.ttl : Nat)⌝)
      with [n m TTL] as ⟨%nv2, n, m, TTL, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact leaseTTLResp_ttlX rc nv1 _ (by subst hrc; rfl) _g Hnv1)
             | exact leaseTTLResp_ttl0 rc nv1 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- `GrantedTTL`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "GrantedTTL" ∷ l.[etcdserverpb.LeaseTimeToLiveResponse, go!"GrantedTTL"] ↦ z ∗
        "%Hnv3" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv3 = (leaseTTLRespPre rc + varSize rc.id + varSize rc.ttl + varSize rc.grantedTtl : Nat)⌝)
      with [n m GrantedTTL] as ⟨%nv3, n, m, GrantedTTL, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact leaseTTLResp_gttlX rc nv2 _ (by subst hrc; rfl) _g Hnv2)
             | exact leaseTTLResp_gttl0 rc nv2 _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
  -- `Keys`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoSlice), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ks ↦*{ds} ss ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜leaseTTLRespSize rc < 2 ^ 63 →
          sint.Z nv = (leaseTTLRespP3 rc + bytesRepSize (rc.keys.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, leaseTTLResp_loop0 rc nv3 Hnv3⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ks.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ss[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => (a ↦*□ b : IProp GF)) hp hen $$ Hk
      ihave %Hxl := ownSlice_len _ _ _ $$ Hx
      wp_apply (wp_load_slice_index (V := GoSlice) ks (sint.Z (W64 (j : Int))) ss ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseTTLResp_loopStep rc j en (by subst hrc; exact hen) nv p.len Hxl Hn
    · have hc := rangeIdx_end j ks.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.keys = kl := by subst hrc; rfl
      have Hn' : leaseTTLRespSize rc < 2 ^ 63 → sint.Z nv = (leaseTTLRespP3 rc + bytesRepSize rc.keys : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      have key0 := leaseTTLResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : leaseTTLRespSize rc < 2 ^ 63 → sint.Z M = leaseTTLRespSize rc := by
          rw [hM]; exact key0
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
        isplitl [state Header ID TTL GrantedTTL Keys unknownFields sizeCache HUs HS]
        · unfold leaseTTLRespOwnP
          iexists (etcdserverpb.LeaseTimeToLiveResponse.mk st _ _ _ _ _ us _)
          isplitl [state Header ID TTL GrantedTTL Keys unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
          simp only [optHdr]
          unfold keysFz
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
            | (unfold leaseTTLRespSubFresh
               simp only
               first
                 | (iapply Hhfr
                    ipureintro
                    simp only [leaseTTLRespSize, EtcdPb.optLenSize, Option.map] at Hc
                    first | exact ⟨rfl, by omega⟩ | omega)
                 | itrivial)

end proof

end EtcdGrove
end Perennial
