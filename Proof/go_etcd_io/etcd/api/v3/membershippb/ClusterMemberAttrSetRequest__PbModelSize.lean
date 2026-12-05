/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelSize.lean`: as
`AuthRoleGrantPermissionRequest`'s, with the `uint64`'s part (`Member_ID`: tag and varint if non-zero, as
`RequestHeader`'s `ID`) joined (`wp_join`) into the running sum claimed under the size bound, and `MemberAttributes`'s size by its own
`PbModelSize(cached)` (under its witness, the parent's, when cached) after it, in field order; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance clusterMemberAttrSetReq_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem clusterMemberAttrSetReqFresh_split (l : Loc) (c : ClusterMemberAttrSetReqC) (ph : Loc) (fr : Bool) :
    (l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦□ ph : IProp GF) -∗
      (if fr then clusterMemberAttrSetReqFresh l c else True) -∗
      (if fr then pbFresh membershippb.ClusterMemberAttrSetRequest l c.uf (clusterMemberAttrSetReqSize c) else True) ∗
      (if fr then clusterMemberAttrSetReqSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold clusterMemberAttrSetReqFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem clusterMemberAttrSetReqSubFresh_attrs (ph : Loc) (h : AttrsC) (n : w64) (u : List w8) (fr : Bool) :
    (if fr then clusterMemberAttrSetReqSubFresh (GF := GF) ph ⟨n, some h, u⟩ else True) ⊢
      (if fr then attrsFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold clusterMemberAttrSetReqSubFresh; iintro H; iexact H

theorem clusterMemberAttrSetReqSubFresh_attrs' (ph : Loc) (h : AttrsC) (n : w64) (u : List w8) :
    clusterMemberAttrSetReqSubFresh (GF := GF) ph ⟨n, some h, u⟩ ⊢ attrsFresh ph h := by
  unfold clusterMemberAttrSetReqSubFresh; iintro H; iexact H

theorem clusterMemberAttrSetReqSize_eq (c : ClusterMemberAttrSetReqC) :
    clusterMemberAttrSetReqSize c = 0 + varSize c.memberID + EtcdPb.optLenSize (c.memberAttributes.map attrsSize) + c.uf.length := by
  simp only [clusterMemberAttrSetReqSize]; omega

theorem clusterMemberAttrSetReq_attrsBound (c : ClusterMemberAttrSetReqC) (h : AttrsC) (hh : c.memberAttributes = some h)
    (hb : clusterMemberAttrSetReqSize c < 2 ^ 63) : attrsSize h < 2 ^ 63 := by
  have hs := clusterMemberAttrSetReqSize_eq c
  simp only [hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

/-- A non-zero `uint64`'s part (its tag and varint). -/
theorem clusterMemberAttrSetReq_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem clusterMemberAttrSetReq_idX (c : ClusterMemberAttrSetReqC) (nv : w64) (t : w64) (hec : c.memberID = t)
    (ht : ¬ t = 0) (hn : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)) :
    clusterMemberAttrSetReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat t) : Int)) = (0 + varSize c.memberID : Nat) := by
  intro hb; subst hec
  have hs := clusterMemberAttrSetReqSize_eq c
  exact clusterMemberAttrSetReq_stepVar nv c.memberID ht 0 (hn hb) (by omega)

theorem clusterMemberAttrSetReq_id0 (c : ClusterMemberAttrSetReqC) (nv : w64) (t : w64) (hec : c.memberID = t)
    (ht : t = 0) (hn : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)) :
    clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.memberID : Nat) := by
  intro hb; subst hec; rw [hn hb, ht]
  unfold varSize; rw [if_pos rfl]

theorem clusterMemberAttrSetReq_optsNone (c : ClusterMemberAttrSetReqC) (hh : c.memberAttributes = none) (nv : w64)
    (hn : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.memberID : Nat)) :
    clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.memberID + EtcdPb.optLenSize (c.memberAttributes.map attrsSize) : Nat) := by
  intro hb; rw [hn hb, hh]; simp [EtcdPb.optLenSize]

theorem clusterMemberAttrSetReq_optsSome (c : ClusterMemberAttrSetReqC) (h : AttrsC) (hh : c.memberAttributes = some h) (nv k1 : w64)
    (hk1 : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z k1 = attrsSize h)
    (hn : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.memberID : Nat)) :
    clusterMemberAttrSetReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (0 + varSize c.memberID + EtcdPb.optLenSize (c.memberAttributes.map attrsSize) : Nat) := by
  intro hb
  have hs := clusterMemberAttrSetReqSize_eq c
  simp only [hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep nv k1 _ (attrsSize h) (hn hb) (hk1 hb) (by omega)]
  push_cast; omega

/-- The size after the strings and the sub-message, and the unknown fields. -/
theorem clusterMemberAttrSetReq_end (c : ClusterMemberAttrSetReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.memberID + EtcdPb.optLenSize (c.memberAttributes.map attrsSize) : Nat)) :
    clusterMemberAttrSetReqSize c < 2 ^ 63 → sint.Z (nv + L) = clusterMemberAttrSetReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := clusterMemberAttrSetReqSize_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem ClusterMemberAttrSetRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_AttrsSize : Attributes.PbModelSize.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := clusterMemberAttrSetReqRoC_cells l c $$ Hro
  iunfold clusterMemberAttrSetReqRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold clusterMemberAttrSetReqSubs at Hsubs
  icases Hsubs with ⟨%ph, #HN, #HH, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := clusterMemberAttrSetReqFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt membershippb.ClusterMemberAttrSetRequest l c.uf (clusterMemberAttrSetReqSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt membershippb.ClusterMemberAttrSetRequest l c.uf γ sc o (clusterMemberAttrSetReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨nm, _ | h, u⟩
  all_goals simp only [optAttributes] at Huf Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Member_ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.memberID : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
  -- `MemberAttributes`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold attrsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := clusterMemberAttrSetReqSubFresh_attrs ph _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_AttrsSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z M = clusterMemberAttrSetReqSize rc := by
      rw [hM]
      first
        | exact clusterMemberAttrSetReq_end rc _ us.len hul' (clusterMemberAttrSetReq_optsNone rc (by subst hrc; rfl) nv1 Hnv1)
        | exact clusterMemberAttrSetReq_end rc _ us.len hul' (clusterMemberAttrSetReq_optsSome rc h (by subst hrc; rfl) nv1 k1
            (fun hb => Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (clusterMemberAttrSetReq_attrsBound rc h (by subst hrc; rfl) hb)) Hnv1)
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
    imod pbCacheSt_store_set membershippb.ClusterMemberAttrSetRequest l _ γ sc' o' _ _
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
        unfold clusterMemberAttrSetReqFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold clusterMemberAttrSetReqSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [clusterMemberAttrSetReqSize, EtcdPb.optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem clusterMemberAttrSetReqOwnPre_split (sc : w32) (ph : Loc) (c : ClusterMemberAttrSetReqC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (clusterMemberAttrSetReqSize c)⌝ ∗ clusterMemberAttrSetReqSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (clusterMemberAttrSetReqSize c)⌝ ∗
        (if cached then clusterMemberAttrSetReqSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem ClusterMemberAttrSetRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_AttrsSize : Attributes.PbModelSize.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := clusterMemberAttrSetReqOwnPre_split sc ph c cached $$ Hpre
  iunfold clusterMemberAttrSetReqOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
  obtain ⟨hnm, hph, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, NMv, PH, us, S⟩
  simp only at hnm hph hsc Hul ⊢
  subst NMv PH S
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
    · unfold clusterMemberAttrSetReqOwnP
      iexists (membershippb.ClusterMemberAttrSetRequest.mk st c.memberID ph us _)
      isplitl [state Member_ID MemberAttributes unknownFields sizeCache]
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
  all_goals rcases c with ⟨nm, _ | h, u⟩
  all_goals simp only [optAttributes] at Huf Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Member_ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Member_ID" ∷ l.[membershippb.ClusterMemberAttrSetRequest, go!"Member_ID"] ↦ nm ∗
        "%Hnv1" ∷ ⌜clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.memberID : Nat)⌝)
      with [n m Member_ID] as ⟨%nv1, n, m, Member_ID, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact clusterMemberAttrSetReq_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
  -- `MemberAttributes`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold attrsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_AttrsSize ph h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_AttrsSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply clusterMemberAttrSetReqSubFresh_attrs' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : clusterMemberAttrSetReqSize rc < 2 ^ 63 → sint.Z M = clusterMemberAttrSetReqSize rc := by
      rw [hM]
      first
        | exact clusterMemberAttrSetReq_end rc _ us.len hul' (clusterMemberAttrSetReq_optsNone rc (by subst hrc; rfl) nv1 Hnv1)
        | exact clusterMemberAttrSetReq_end rc _ us.len hul' (clusterMemberAttrSetReq_optsSome rc h (by subst hrc; rfl) nv1 k1
            (fun hb => Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (clusterMemberAttrSetReq_attrsBound rc h (by subst hrc; rfl) hb)) Hnv1)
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
    isplitl [state Member_ID MemberAttributes unknownFields sizeCache HUs]
    · unfold clusterMemberAttrSetReqOwnP
      iexists (membershippb.ClusterMemberAttrSetRequest.mk st _ _ us _)
      isplitl [state Member_ID MemberAttributes unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      simp only [optAttributes]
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
        | (unfold clusterMemberAttrSetReqSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [clusterMemberAttrSetReqSize, EtcdPb.optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

end proof

end EtcdGrove
end Perennial
