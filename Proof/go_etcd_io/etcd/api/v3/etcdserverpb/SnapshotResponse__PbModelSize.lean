/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/SnapshotResponse__PbModelSize.lean`: as
`CompactionResponse`'s, the `Header`'s size by its own `PbModelSize(cached)` (under its witness, the parent's,
when cached); then each field's part (`RemainingBytes`: tag and varint if non-zero; `Blob`, `Version`: tag, length
and bytes if non-empty; `Blob`'s length its slice's) joined (`wp_join`) into the running sum claimed under the size bound (as `raftpb.Message`'s),
so the code after each field is proved once; the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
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

instance snapshotResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem snapshotRespFresh_split (l : Loc) (c : SnapshotRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.SnapshotResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then snapshotRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.SnapshotResponse l c.uf (snapshotRespSize c) else True) ∗
      (if fr then snapshotRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold snapshotRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem snapshotRespSubFresh_hdr (ph : Loc) (h : HdrC) (x : w64) (y e u : List w8) (fr : Bool) :
    (if fr then snapshotRespSubFresh (GF := GF) ph ⟨some h, x, y, e, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold snapshotRespSubFresh; iintro H; iexact H

theorem snapshotRespSubFresh_hdr' (ph : Loc) (h : HdrC) (x : w64) (y e u : List w8) :
    snapshotRespSubFresh (GF := GF) ph ⟨some h, x, y, e, u⟩ ⊢ hdrFresh ph h := by
  unfold snapshotRespSubFresh; iintro H; iexact H

/-- The size before the scalars: `Header`'s part. -/
abbrev snapshotRespPre (c : SnapshotRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

theorem snapshotRespSize_eq (c : SnapshotRespC) :
    snapshotRespSize c = snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob + EtcdPb.lenSize c.version +
      c.uf.length := by
  simp only [snapshotRespSize, snapshotRespPre]

theorem snapshotResp_hdrBound (c : SnapshotRespC) (h : HdrC) (hh : c.header = some h)
    (hb : snapshotRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := snapshotRespSize_eq c
  simp only [snapshotRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem snapshotResp_pre0 (c : SnapshotRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (snapshotRespPre c : Nat) := by
  simp [snapshotRespPre, hh, EtcdPb.optLenSize]

theorem snapshotResp_preH (c : SnapshotRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : snapshotRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (snapshotRespPre c : Nat) := by
  have hs := snapshotRespSize_eq c
  simp only [snapshotRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

/-- A set `int64`'s part (its tag and varint). -/
theorem snapshotResp_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem snapshotResp_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

/-- A non-empty string's part (its tag, length and bytes). -/
theorem snapshotResp_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem snapshotResp_str0 (nv : w64) (e : List w8) (A : Nat) (he : e = []) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.lenSize e : Nat) := by
  rw [hn]; simp [EtcdPb.lenSize, he]

theorem snapshotResp_idX (c : SnapshotRespC) (nv x : w64) (hxc : c.remainingBytes = x) (hx : ¬ x = 0)
    (hn : snapshotRespSize c < 2 ^ 63 → sint.Z nv = (snapshotRespPre c : Nat)) :
    snapshotRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (snapshotRespPre c + varSize c.remainingBytes : Nat) := by
  intro hb; subst hxc; have hs := snapshotRespSize_eq c
  exact snapshotResp_varStep nv c.remainingBytes _ hx (hn hb) (by omega)

theorem snapshotResp_id0 (c : SnapshotRespC) (nv x : w64) (hxc : c.remainingBytes = x) (hx : x = 0)
    (hn : snapshotRespSize c < 2 ^ 63 → sint.Z nv = (snapshotRespPre c : Nat)) :
    snapshotRespSize c < 2 ^ 63 → sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes : Nat) := by
  intro hb; subst hxc; exact snapshotResp_var0 nv c.remainingBytes _ hx (hn hb)

/-- `Blob`'s part, non-empty: its tag, its length's varint and its bytes. -/
theorem snapshotResp_blobX (c : SnapshotRespC) (nv L : w64) (hL : c.blob.length = sint.nat L ∧ 0 ≤ sint.Z L)
    (hpos : sint.Z (W64 0) < sint.Z L)
    (hn : snapshotRespSize c < 2 ^ 63 → sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes : Nat)) :
    snapshotRespSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) =
      (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob : Nat) := by
  intro hb
  have hs := snapshotRespSize_eq c
  have hne : ¬ c.blob = [] := by intro h; rw [h] at hL; simp at hL; word
  have hu : uint.nat L = c.blob.length := by rw [hL.1]; word
  have hls : EtcdPb.lenSize c.blob = 1 + varintSize c.blob.length + c.blob.length := by
    unfold EtcdPb.lenSize; rw [if_neg hne]
  have h0 := hn hb
  rw [hls] at hs ⊢
  have hL' : L = W64 (c.blob.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hu]; simp [uint.nat]
  subst hL'
  have hk : sint.Z (W64 (c.blob.length : Int)) = c.blob.length := by word
  rw [sizeStep nv (W64 (c.blob.length : Int)) _ c.blob.length h0 hk (by omega)]
  push_cast; omega

/-- `Blob`'s part, empty: nothing. -/
theorem snapshotResp_blob0 (c : SnapshotRespC) (nv L : w64) (hL : c.blob.length = sint.nat L ∧ 0 ≤ sint.Z L)
    (hz : ¬ sint.Z (W64 0) < sint.Z L)
    (hn : snapshotRespSize c < 2 ^ 63 → sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes : Nat)) :
    snapshotRespSize c < 2 ^ 63 →
      sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob : Nat) := by
  intro hb
  have he : c.blob = [] := by apply List.eq_nil_of_length_eq_zero; rw [hL.1]; word
  rw [hn hb, he]; simp [EtcdPb.lenSize]

theorem snapshotResp_errX (c : SnapshotRespC) (nv : w64) (e : List w8) (hec : c.version = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63)
    (hn : snapshotRespSize c < 2 ^ 63 →
      sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob : Nat)) :
    snapshotRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob + EtcdPb.lenSize c.version : Nat) := by
  intro hb; subst hec; have hs := snapshotRespSize_eq c
  exact snapshotResp_strStep nv c.version _ he hl (hn hb) (by omega)

theorem snapshotResp_err0 (c : SnapshotRespC) (nv : w64) (e : List w8) (hec : c.version = e) (he : e = [])
    (hn : snapshotRespSize c < 2 ^ 63 →
      sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob : Nat)) :
    snapshotRespSize c < 2 ^ 63 →
      sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob + EtcdPb.lenSize c.version : Nat) := by
  intro hb; subst hec; exact snapshotResp_str0 nv c.version _ he (hn hb)

/-- The size after the scalars and the unknown fields. -/
theorem snapshotResp_end (c : SnapshotRespC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : snapshotRespSize c < 2 ^ 63 →
      sint.Z nv = (snapshotRespPre c + varSize c.remainingBytes + EtcdPb.lenSize c.blob + EtcdPb.lenSize c.version : Nat)) :
    snapshotRespSize c < 2 ^ 63 → sint.Z (nv + L) = snapshotRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := snapshotRespSize_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem SnapshotResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    SnapshotResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := snapshotRespRoC_cells l c $$ Hro
  iunfold snapshotRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold snapshotRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %bl, #HH, #HI, #HT, #HB, #HE, #Hh⟩
  ihave %Hyl := ownSlice_len _ _ _ $$ HB
  ihave ⟨Hpf, #Hsf⟩ := snapshotRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.SnapshotResponse l c.uf (snapshotRespSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.SnapshotResponse l c.uf γ sc o (snapshotRespSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨_ | h, x, y, e, u⟩
  all_goals simp only [optHdr] at Huf Hul Hyl ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := snapshotRespSubFresh_hdr ph _ _ _ _ _ fr $$ Hsf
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
        "%Hn0" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv = (snapshotRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact snapshotResp_pre0 rc (by subst hrc; rfl)
        | exact snapshotResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (snapshotResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `RemainingBytes`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv1 = (snapshotRespPre rc + varSize rc.remainingBytes : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Blob`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv2 = (snapshotRespPre rc + varSize rc.remainingBytes + EtcdPb.lenSize rc.blob : Nat)⌝)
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
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv3 = (snapshotRespPre rc + varSize rc.remainingBytes + EtcdPb.lenSize rc.blob + EtcdPb.lenSize rc.version : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : snapshotRespSize rc < 2 ^ 63 → sint.Z M = snapshotRespSize rc := by
      rw [hM]; exact snapshotResp_end rc _ us.len hul' Hnv3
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
    imod pbCacheSt_store_set etcdserverpb.SnapshotResponse l _ γ sc' o' _ _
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
        unfold snapshotRespFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold snapshotRespSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [snapshotRespSize, EtcdPb.optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem snapshotRespOwnPre_split (sc : w32) (ph : Loc) (c : SnapshotRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (snapshotRespSize c)⌝ ∗ snapshotRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (snapshotRespSize c)⌝ ∗
        (if cached then snapshotRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem SnapshotResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    SnapshotResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := snapshotRespOwnPre_split sc ph c cached $$ Hpre
  iunfold snapshotRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%db, HBs⟩, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hid, her, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hyl := ownSlice_len _ _ _ $$ HBs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, IDv, BL, ERv, us, S⟩
  simp only at hph hid her hsc Hul ⊢
  subst PH IDv ERv S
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
    · unfold snapshotRespOwnP
      iexists (etcdserverpb.SnapshotResponse.mk st ph c.remainingBytes BL c.version us _)
      isplitl [state Header RemainingBytes Blob Version unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
      isplitl [HBs]
      · iexists db; iexact HBs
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
  all_goals rcases c with ⟨_ | h, x, y, e, u⟩
  all_goals simp only [optHdr] at Huf Hul Hyl ⊢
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
            · simp only [↓reduceIte]; iapply snapshotRespSubFresh_hdr' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv = (snapshotRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact snapshotResp_pre0 rc (by subst hrc; rfl)
        | exact snapshotResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (snapshotResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `RemainingBytes`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "RemainingBytes" ∷ l.[etcdserverpb.SnapshotResponse, go!"RemainingBytes"] ↦ x ∗
        "%Hnv1" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv1 = (snapshotRespPre rc + varSize rc.remainingBytes : Nat)⌝)
      with [n m RemainingBytes] as ⟨%nv1, n, m, RemainingBytes, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact snapshotResp_idX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact snapshotResp_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Blob`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Blob" ∷ l.[etcdserverpb.SnapshotResponse, go!"Blob"] ↦ BL ∗
        "%Hnv2" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv2 = (snapshotRespPre rc + varSize rc.remainingBytes + EtcdPb.lenSize rc.blob : Nat)⌝)
      with [n m Blob] as ⟨%nv2, n, m, Blob, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (exact snapshotResp_blobX rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
             | exact snapshotResp_blob0 rc nv1 _ (by subst hrc; exact Hyl) (by assumption) Hnv1)
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Version" ∷ l.[etcdserverpb.SnapshotResponse, go!"Version"] ↦ e ∗
        "%Hnv3" ∷ ⌜snapshotRespSize rc < 2 ^ 63 → sint.Z nv3 = (snapshotRespPre rc + varSize rc.remainingBytes + EtcdPb.lenSize rc.blob + EtcdPb.lenSize rc.version : Nat)⌝)
      with [n m Version] as ⟨%nv3, n, m, Version, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact snapshotResp_errX rc nv2 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv2)
             | exact snapshotResp_err0 rc nv2 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : snapshotRespSize rc < 2 ^ 63 → sint.Z M = snapshotRespSize rc := by
      rw [hM]; exact snapshotResp_end rc _ us.len hul' Hnv3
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
    isplitl [state Header RemainingBytes Blob Version unknownFields sizeCache HUs HBs]
    · unfold snapshotRespOwnP
      iexists (etcdserverpb.SnapshotResponse.mk st _ _ _ _ us _)
      isplitl [state Header RemainingBytes Blob Version unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      simp only [optHdr]
      try iframe #
      try (isplitr
           · itrivial)
      isplitl [HBs]
      · iexists db; iexact HBs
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
        | (unfold snapshotRespSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [snapshotRespSize, EtcdPb.optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

end proof

end EtcdGrove
end Perennial
