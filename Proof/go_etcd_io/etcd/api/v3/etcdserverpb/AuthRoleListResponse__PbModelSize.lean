/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleListResponse__PbModelSize.lean`: as
`LeaseTimeToLiveResponse`'s without its `int64`s, the `Header`'s size by its own `PbModelSize(cached)` (under
its witness, the parent's, when cached); then a range loop over `Roles` (`PbEncLoop.lean`'s `sizeStep`): each
role's tag, length and bytes (a Go string's length, as QuePaxa's `DecideRequest`'s), the running sum
`bytesRepSize` of the roles so far; the cache stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleListResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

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

instance authRoleListResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem authRoleListRespFresh_split (l : Loc) (c : AuthRoleListRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.AuthRoleListResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then authRoleListRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.AuthRoleListResponse l c.uf (authRoleListRespSize c) else True) ∗
      (if fr then authRoleListRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold authRoleListRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem authRoleListRespSubFresh_hdr (ph : Loc) (h : HdrC) (ks : List (List w8)) (u : List w8) (fr : Bool) :
    (if fr then authRoleListRespSubFresh (GF := GF) ph ⟨some h, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authRoleListRespSubFresh; iintro H; iexact H

theorem authRoleListRespSubFresh_hdr' (ph : Loc) (h : HdrC) (ks : List (List w8)) (u : List w8) :
    authRoleListRespSubFresh (GF := GF) ph ⟨some h, ks, u⟩ ⊢ hdrFresh ph h := by
  unfold authRoleListRespSubFresh; iintro H; iexact H

/-- The size before the roles: `Header`'s part. -/
abbrev authRoleListRespPre (c : AuthRoleListRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

theorem authRoleListRespSize_eq (c : AuthRoleListRespC) :
    authRoleListRespSize c = authRoleListRespPre c + bytesRepSize c.roles + c.uf.length := by
  simp only [authRoleListRespSize, authRoleListRespPre]

theorem authRoleListResp_hdrBound (c : AuthRoleListRespC) (h : HdrC) (hh : c.header = some h)
    (hb : authRoleListRespSize c < 2 ^ 63) : hdrSize h < 2 ^ 63 := by
  have hs := authRoleListRespSize_eq c
  simp only [authRoleListRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem authRoleListResp_pre0 (c : AuthRoleListRespC) (hh : c.header = none) :
    sint.Z (W64 0) = (authRoleListRespPre c : Nat) := by
  simp [authRoleListRespPre, hh, EtcdPb.optLenSize]

theorem authRoleListResp_preH (c : AuthRoleListRespC) (h : HdrC) (hh : c.header = some h) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : authRoleListRespSize c < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (authRoleListRespPre c : Nat) := by
  have hs := authRoleListRespSize_eq c
  simp only [authRoleListRespPre, hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp

/-- The size before the loop: `Header`'s part. -/
abbrev authRoleListRespP3 (c : AuthRoleListRespC) : Nat := authRoleListRespPre c

theorem authRoleListResp_bytesRepSize_take_le (ks : List (List w8)) (j : Nat) : bytesRepSize (ks.take j) ≤ bytesRepSize ks := by
  unfold bytesRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The loop's start: `Header`'s part, no role yet. -/
theorem authRoleListResp_loop0 (c : AuthRoleListRespC) (nv : w64)
    (hn : authRoleListRespSize c < 2 ^ 63 → sint.Z nv = (authRoleListRespPre c : Nat)) :
    authRoleListRespSize c < 2 ^ 63 → sint.Z nv = (authRoleListRespP3 c + bytesRepSize (c.roles.take 0) : Nat) := by
  intro hb; rw [hn hb]; simp [authRoleListRespP3, bytesRepSize]

/-- One role's part added to the running sum (a Go string's length). -/
theorem authRoleListResp_loopStep (c : AuthRoleListRespC) (j : Nat) (k : List w8) (hk : c.roles[j]? = some k)
    (nv : w64)
    (hn : authRoleListRespSize c < 2 ^ 63 → sint.Z nv = (authRoleListRespP3 c + bytesRepSize (c.roles.take j) : Nat)) :
    authRoleListRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (authRoleListRespP3 c + bytesRepSize (c.roles.take (j + 1)) : Nat) := by
  intro hb
  have hle := authRoleListResp_bytesRepSize_take_le c.roles (j + 1)
  rw [bytesRepSize_take_succ c.roles j k hk] at hle ⊢
  have hs := authRoleListRespSize_eq c
  have hP3 : authRoleListRespP3 c = authRoleListRespPre c := rfl
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  have hn' : sint.Z nv = ((authRoleListRespP3 c + bytesRepSize (c.roles.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv (W64 k.length) _ _ hn' hLz (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem authRoleListResp_loopEnd (c : AuthRoleListRespC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : authRoleListRespSize c < 2 ^ 63 → sint.Z nv = (authRoleListRespP3 c + bytesRepSize c.roles : Nat)) :
    authRoleListRespSize c < 2 ^ 63 → sint.Z (nv + L) = authRoleListRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := authRoleListRespSize_eq c
  have hP3 : authRoleListRespP3 c = authRoleListRespPre c := rfl
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthRoleListResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    AuthRoleListResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := authRoleListRespRoC_cells l c $$ Hro
  iunfold authRoleListRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold authRoleListRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ks, #HH, #HK, #HS, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := authRoleListRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.AuthRoleListResponse l c.uf (authRoleListRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.AuthRoleListResponse l c.uf γ sc o (authRoleListRespSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨_ | h, kl, u⟩
  all_goals simp only [optHdr] at Huf Hul Hsl ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := authRoleListRespSubFresh_hdr ph _ _ _ fr $$ Hsf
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
        "%Hn0" ∷ ⌜authRoleListRespSize rc < 2 ^ 63 → sint.Z nv = (authRoleListRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact authRoleListResp_pre0 rc (by subst hrc; rfl)
        | exact authRoleListResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (authRoleListResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Roles`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜authRoleListRespSize rc < 2 ^ 63 →
          sint.Z nv = (authRoleListRespP3 rc + bytesRepSize (rc.roles.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, authRoleListResp_loop0 rc nv0 Hn0⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ks.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) ks (sint.Z (W64 (j : Int))) kl DFrac.discard en h0) as HS'
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact authRoleListResp_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j ks.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.roles = kl := by subst hrc; rfl
      have Hn' : authRoleListRespSize rc < 2 ^ 63 → sint.Z nv = (authRoleListRespP3 rc + bytesRepSize rc.roles : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      have key0 := authRoleListResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : authRoleListRespSize rc < 2 ^ 63 → sint.Z M = authRoleListRespSize rc := by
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
        imod pbCacheSt_store_set etcdserverpb.AuthRoleListResponse l _ γ sc' o' _ _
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
            unfold authRoleListRespFresh
            isplitl [Hrf]
            · unfold pbFresh pbCacheInv
              iexists γ
              iframe Hinv
              iapply Hrf
              ipureintro; exact Hc.2
            iexists _
            iframe HH
            unfold authRoleListRespSubFresh
            simp only
            first
              | (iapply Hhfr
                 ipureintro
                 have := Hc.2
                 simp only [authRoleListRespSize, EtcdPb.optLenSize, Option.map] at this
                 first | exact ⟨Hc.1, by omega⟩ | omega)
              | itrivial


/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem authRoleListRespOwnPre_split (sc : w32) (ph : Loc) (c : AuthRoleListRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (authRoleListRespSize c)⌝ ∗ authRoleListRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (authRoleListRespSize c)⌝ ∗
        (if cached then authRoleListRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem AuthRoleListResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    AuthRoleListResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ks cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := authRoleListRespOwnPre_split sc ph c cached $$ Hpre
  iunfold authRoleListRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hks, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, KS, us, S⟩
  simp only at hph hks hsc Hul ⊢
  subst PH KS S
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
    · unfold authRoleListRespOwnP
      iexists (etcdserverpb.AuthRoleListResponse.mk st ph ks us _)
      isplitl [state Header Roles unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      iframe Hh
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
  all_goals rcases c with ⟨_ | h, kl, u⟩
  all_goals simp only [optHdr] at Huf Hul Hsl ⊢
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
            · simp only [↓reduceIte]; iapply authRoleListRespSubFresh_hdr' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: `Header`'s part
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜authRoleListRespSize rc < 2 ^ 63 → sint.Z nv = (authRoleListRespPre rc : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro hb
      first
        | exact authRoleListResp_pre0 rc (by subst hrc; rfl)
        | exact authRoleListResp_preH rc h (by subst hrc; rfl) k1
            (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (authRoleListResp_hdrBound rc h (by subst hrc; rfl) hb)) hb
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Roles`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ks ↦*{ds} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜authRoleListRespSize rc < 2 ^ 63 →
          sint.Z nv = (authRoleListRespP3 rc + bytesRepSize (rc.roles.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, authRoleListResp_loop0 rc nv0 Hn0⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ks.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) ks (sint.Z (W64 (j : Int))) kl ds en h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact authRoleListResp_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j ks.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.roles = kl := by subst hrc; rfl
      have Hn' : authRoleListRespSize rc < 2 ^ 63 → sint.Z nv = (authRoleListRespP3 rc + bytesRepSize rc.roles : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      have key0 := authRoleListResp_loopEnd rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : authRoleListRespSize rc < 2 ^ 63 → sint.Z M = authRoleListRespSize rc := by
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
        isplitl [state Header Roles unknownFields sizeCache HUs HS]
        · unfold authRoleListRespOwnP
          iexists (etcdserverpb.AuthRoleListResponse.mk st _ _ us _)
          isplitl [state Header Roles unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
          simp only [optHdr]
          try iframe #
          first
            | (isplitl [HS]
               · iexists ds; iexact HS
               iexists du; iexact HUs)
            | (isplitr
               · itrivial
               isplitl [HS]
               · iexists ds; iexact HS
               iexists du; iexact HUs)
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold authRoleListRespSubFresh
               simp only
               first
                 | (iapply Hhfr
                    ipureintro
                    simp only [authRoleListRespSize, EtcdPb.optLenSize, Option.map] at Hc
                    first | exact ⟨rfl, by omega⟩ | omega)
                 | itrivial)

end proof

end EtcdGrove
end Perennial
