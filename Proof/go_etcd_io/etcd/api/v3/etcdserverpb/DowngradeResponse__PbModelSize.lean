/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DowngradeResponse__PbModelSize.lean`: as
`CompactionResponse`'s, the `Header`'s size by its own `PbModelSize(cached)` (under its witness, the parent's,
when cached); then the string's part (`Version`: tag, length and bytes if non-empty) joined (`wp_join`) into
the running sum claimed under the size bound (`LeaseGrantResponse`'s proof without its two `int64`s); the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelSize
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
variable [models_lab.pbcodec.Assumptions]

instance downgradeResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem downgradeRespFresh_split (l : Loc) (c : DowngradeRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.DowngradeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then downgradeRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.DowngradeResponse l c.uf (downgradeRespSize c) else True) ∗
      (if fr then downgradeRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold downgradeRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem downgradeRespSubFresh_hdr (ph : Loc) (h : HdrC) (e u : List w8) (fr : Bool) :
    (if fr then downgradeRespSubFresh (GF := GF) ph ⟨some h, e, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold downgradeRespSubFresh; iintro H; iexact H

theorem downgradeRespSubFresh_hdr' (ph : Loc) (h : HdrC) (e u : List w8) :
    downgradeRespSubFresh (GF := GF) ph ⟨some h, e, u⟩ ⊢ hdrFresh ph h := by
  unfold downgradeRespSubFresh; iintro H; iexact H

/-- The size before the scalars: `Header`'s part. -/
abbrev downgradeRespPre (c : DowngradeRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

theorem downgradeRespSize_eq (c : DowngradeRespC) :
    downgradeRespSize c = downgradeRespPre c + EtcdPb.lenSize c.version +
      c.uf.length := by
  simp only [downgradeRespSize, downgradeRespPre]

theorem downgradeResp_hdrBound (c : DowngradeRespC) (h : HdrC) (hh : c.header = some h)
    (hb : downgradeRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := downgradeRespSize_eq c
  simp only [downgradeRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem downgradeResp_pre0 (c : DowngradeRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (downgradeRespPre c : Nat) := by
  simp [downgradeRespPre, hh, EtcdPb.optLenSize]

theorem downgradeResp_preH (c : DowngradeRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : downgradeRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (downgradeRespPre c : Nat) := by
  have hs := downgradeRespSize_eq c
  simp only [downgradeRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

/-- A non-empty string's part (its tag, length and bytes). -/
theorem downgradeResp_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem downgradeResp_str0 (nv : w64) (e : List w8) (A : Nat) (he : e = []) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.lenSize e : Nat) := by
  rw [hn]; simp [EtcdPb.lenSize, he]

theorem downgradeResp_errX (c : DowngradeRespC) (nv : w64) (e : List w8) (hec : c.version = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63)
    (hn : downgradeRespSize c < 2 ^ 63 →
      sint.Z nv = (downgradeRespPre c : Nat)) :
    downgradeRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (downgradeRespPre c + EtcdPb.lenSize c.version : Nat) := by
  intro hb; subst hec; have hs := downgradeRespSize_eq c
  exact downgradeResp_strStep nv c.version _ he hl (hn hb) (by omega)

theorem downgradeResp_err0 (c : DowngradeRespC) (nv : w64) (e : List w8) (hec : c.version = e) (he : e = [])
    (hn : downgradeRespSize c < 2 ^ 63 →
      sint.Z nv = (downgradeRespPre c : Nat)) :
    downgradeRespSize c < 2 ^ 63 →
      sint.Z nv = (downgradeRespPre c + EtcdPb.lenSize c.version : Nat) := by
  intro hb; subst hec; exact downgradeResp_str0 nv c.version _ he (hn hb)

/-- The size after the scalars and the unknown fields. -/
theorem downgradeResp_end (c : DowngradeRespC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : downgradeRespSize c < 2 ^ 63 →
      sint.Z nv = (downgradeRespPre c + EtcdPb.lenSize c.version : Nat)) :
    downgradeRespSize c < 2 ^ 63 → sint.Z (nv + L) = downgradeRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := downgradeRespSize_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem DowngradeResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    DowngradeResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := downgradeRespRoC_cells l c $$ Hro
  iunfold downgradeRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold downgradeRespSubs at Hsubs
  icases Hsubs with ⟨%ph, #HH, #HE, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := downgradeRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.DowngradeResponse l c.uf (downgradeRespSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.DowngradeResponse l c.uf γ sc o (downgradeRespSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨_ | h, e, u⟩
  all_goals simp only [optHdr] at Huf Hul ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := downgradeRespSubFresh_hdr ph _ _ _ fr $$ Hsf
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
        "%Hn0" ∷ ⌜downgradeRespSize rc < 2 ^ 63 → sint.Z nv = (downgradeRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact downgradeResp_pre0 rc (by subst hrc; rfl)
        | exact downgradeResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (downgradeResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜downgradeRespSize rc < 2 ^ 63 → sint.Z nv3 = (downgradeRespPre rc + EtcdPb.lenSize rc.version : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : downgradeRespSize rc < 2 ^ 63 → sint.Z M = downgradeRespSize rc := by
      rw [hM]; exact downgradeResp_end rc _ us.len hul' Hnv3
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
    imod pbCacheSt_store_set etcdserverpb.DowngradeResponse l _ γ sc' o' _ _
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
        unfold downgradeRespFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold downgradeRespSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [downgradeRespSize, EtcdPb.optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem downgradeRespOwnPre_split (sc : w32) (ph : Loc) (c : DowngradeRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (downgradeRespSize c)⌝ ∗ downgradeRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (downgradeRespSize c)⌝ ∗
        (if cached then downgradeRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem DowngradeResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    DowngradeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := downgradeRespOwnPre_split sc ph c cached $$ Hpre
  iunfold downgradeRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
  obtain ⟨hph, her, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, ERv, us, S⟩
  simp only at hph her hsc Hul ⊢
  subst PH ERv S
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
    · unfold downgradeRespOwnP
      iexists (etcdserverpb.DowngradeResponse.mk st ph c.version us _)
      isplitl [state Header Version unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
  all_goals rcases c with ⟨_ | h, e, u⟩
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
            · simp only [↓reduceIte]; iapply downgradeRespSubFresh_hdr' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜downgradeRespSize rc < 2 ^ 63 → sint.Z nv = (downgradeRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact downgradeResp_pre0 rc (by subst hrc; rfl)
        | exact downgradeResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (downgradeResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Version" ∷ l.[etcdserverpb.DowngradeResponse, go!"Version"] ↦ e ∗
        "%Hnv3" ∷ ⌜downgradeRespSize rc < 2 ^ 63 → sint.Z nv3 = (downgradeRespPre rc + EtcdPb.lenSize rc.version : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact downgradeResp_errX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact downgradeResp_err0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : downgradeRespSize rc < 2 ^ 63 → sint.Z M = downgradeRespSize rc := by
      rw [hM]; exact downgradeResp_end rc _ us.len hul' Hnv3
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
    isplitl [state Header Version unknownFields sizeCache HUs]
    · unfold downgradeRespOwnP
      iexists (etcdserverpb.DowngradeResponse.mk st _ _ us _)
      isplitl [state Header Version unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
        | (unfold downgradeRespSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [downgradeRespSize, EtcdPb.optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

end proof

end EtcdGrove
end Perennial
