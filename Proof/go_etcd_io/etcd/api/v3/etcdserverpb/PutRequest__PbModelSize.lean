/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutRequest__PbModelSize.lean`: cached, the size
cache is loaded (from `pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0,
returned less one; otherwise each non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`,
a `bytes` field's length too), then the unknown fields' length: `putReqSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeStep
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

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

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem PutRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    PutRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := putReqRoC_cells l c $$ Hro
  iunfold putReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold putReqCells at Hc
  icases Hc with ⟨%ks, %vs, #Hf, #Hk, #Hv⟩
  iunfold putReqFields at Hf
  icases Hf with ⟨#HK, #HV, #HL, #HP, #HI, #HJ⟩
  iunfold putReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.PutRequest l c.uf (putReqSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hvl := ownSlice_len _ _ _ $$ Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.PutRequest l c.uf γ sc o (putReqSize c) fr $$ Ho Hset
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
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝) at next with [n] as ⟨%nv1, n, %Hn1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.key ks.len _ Hkl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.key ks.len _ Hkl (by assumption) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value : Nat) : Int)⌝) at next with [n] as ⟨%nv2, n, %Hn2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.value vs.len _ Hvl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.value vs.len _ Hvl (by assumption) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease : Nat) : Int)⌝) at next with [n] as ⟨%nv3, n, %Hn3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.lease _ (by assumption) (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.lease _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv4, n, %Hn4⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.prevKv := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) false _ rfl Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv5, n, %Hn5⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreValue := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) false _ rfl Hn4)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) + (if c.ignoreLease then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv6, n, %Hn6⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreLease := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) false _ rfl Hn5)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : EtcdPb.putReqSize c < 2 ^ 63 → sint.Z M = EtcdPb.putReqSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn6
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.PutRequest l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      intro _ hsz
      exact key hsz
    · iintro %Hc
      unfold putReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem PutRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    PutRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold putReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold putReqOwnV at Hv
  icases Hv with ⟨⟨%dk, Hk⟩, ⟨%dv, Hvv⟩, ⟨%du, HUs⟩, %Hvals⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hL, hP, hI, hJ, Huf⟩ := Hvals
  rcases sv with ⟨st, ks, vs, L, P, I, J, us, S⟩
  simp only at hL hP hI hJ Huf Hsc Hkl Hvl Hul hcached ⊢
  subst L P I J S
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
  · have hsc := hcached rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold putReqOwnAt putReqOwnV
      iexists (etcdserverpb.PutRequest.mk st ks vs _ _ _ _ us _)
      isplitl [state Key Value Lease PrevKv IgnoreValue IgnoreLease unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [Hk]
        · iexists dk; iexact Hk
        isplitl [Hvv]
        · iexists dv; iexact Hvv
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝ ∗
          "Key" ∷ l.[etcdserverpb.PutRequest, go!"Key"] ↦ ks) at next with [n Key] as ⟨%nv1, n, %Hn1, Key⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.key ks.len _ Hkl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.key ks.len _ Hkl (by assumption) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value : Nat) : Int)⌝ ∗
          "Value" ∷ l.[etcdserverpb.PutRequest, go!"Value"] ↦ vs) at next with [n Value] as ⟨%nv2, n, %Hn2, Value⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.value vs.len _ Hvl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.value vs.len _ Hvl (by assumption) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease : Nat) : Int)⌝ ∗
          "Lease" ∷ l.[etcdserverpb.PutRequest, go!"Lease"] ↦ c.lease) at next with [n Lease] as ⟨%nv3, n, %Hn3, Lease⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.lease _ (by assumption) (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.lease _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) : Nat) : Int)⌝ ∗
          "PrevKv" ∷ l.[etcdserverpb.PutRequest, go!"PrevKv"] ↦ c.prevKv) at next with [n PrevKv] as ⟨%nv4, n, %Hn4, PrevKv⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.prevKv := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) false _ rfl Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) : Nat) : Int)⌝ ∗
          "IgnoreValue" ∷ l.[etcdserverpb.PutRequest, go!"IgnoreValue"] ↦ c.ignoreValue) at next with [n IgnoreValue] as ⟨%nv5, n, %Hn5, IgnoreValue⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreValue := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) false _ rfl Hn4)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) + (if c.ignoreLease then 2 else 0) : Nat) : Int)⌝ ∗
          "IgnoreLease" ∷ l.[etcdserverpb.PutRequest, go!"IgnoreLease"] ↦ c.ignoreLease) at next with [n IgnoreLease] as ⟨%nv6, n, %Hn6, IgnoreLease⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreLease := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) false _ rfl Hn5)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : EtcdPb.putReqSize c < 2 ^ 63 → sint.Z M = EtcdPb.putReqSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn6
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
    isplitl
    · unfold putReqOwnAt putReqOwnV
      iexists (etcdserverpb.PutRequest.mk st ks vs _ _ _ _ us _)
      isplitl [state Key Value Lease PrevKv IgnoreValue IgnoreLease unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [Hk]
        · iexists dk; iexact Hk
        isplitl [Hvv]
        · iexists dv; iexact Hvv
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

set_option maxHeartbeats 40000000 in
/-- `PutRequest.PbModelSize.specShared`: `wp_proof`'s uncached walk, the store into protobuf's invariant. -/
theorem PutRequest.PbModelSize.wp_proofShared
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    PutRequest.PbModelSize.specShared (GF := GF) (hG := hG) := by
  intro l c γ
  wp_start as ⟨%Hl, #Hc, #⟨%us, #HU, #HUs⟩, #Hinv⟩
  ihave #Hcells : pbCells etcdserverpb.PutRequest l c.uf (putReqSize c) $$ []
  · rw [pbCells_putReq]
    iexists c
    iframe Hc
    ipureintro; exact ⟨rfl, rfl⟩
  iunfold pbCacheInv at Hinv
  iunfold putReqCells at Hc
  icases Hc with ⟨%ks, %vs, #Hf, #Hk, #Hv⟩
  iunfold putReqFields at Hf
  icases Hf with ⟨#HK, #HV, #HL, #HP, #HI, #HJ⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hvl := ownSlice_len _ _ _ $$ Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝) at next with [n] as ⟨%nv1, n, %Hn1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.key ks.len _ Hkl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.key ks.len _ Hkl (by assumption) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value : Nat) : Int)⌝) at next with [n] as ⟨%nv2, n, %Hn2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.value vs.len _ Hvl (by assumption) (by unfold EtcdPb.putReqSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.value vs.len _ Hvl (by assumption) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease : Nat) : Int)⌝) at next with [n] as ⟨%nv3, n, %Hn3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.lease _ (by assumption) (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.lease _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv4, n, %Hn4⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.prevKv := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease) false _ rfl Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv5, n, %Hn5⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreValue := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0)) false _ rfl Hn4)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.putReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0) + (if c.ignoreLease then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv6, n, %Hn6⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.ignoreLease := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) true _ rfl (by simp only [EtcdPb.putReqSize, EtcdPb.varSize, ← hgb]; omega) Hn5)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease + (if c.prevKv then 2 else 0) + (if c.ignoreValue then 2 else 0)) false _ rfl Hn5)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : EtcdPb.putReqSize c < 2 ^ 63 → sint.Z M = EtcdPb.putReqSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by simp only [EtcdPb.putReqSize, EtcdPb.varSize]; omega) Hn6
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.PutRequest l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, -⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    ipureintro
    exact key


end proof

end EtcdGrove
end Perennial
