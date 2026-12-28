/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/KeyValue__PbModelSize.lean`: as
`PutRequest`'s frozen one (`PutRequest__PbModelSize.lean`), over two `bytes` and four varint fields.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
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
variable [package_sem : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem mvccpb.KeyValue.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := kvRoC_cells l c $$ Hro
  iunfold kvRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold kvCells at Hc
  icases Hc with ⟨%ks, %vs, #Hf, #Hk, #Hv⟩
  iunfold kvFields at Hf
  icases Hf with ⟨#H1, #H2, #H3, #H4, #H5, #H6⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hk
  ihave %Hvl := ownSlice_len _ _ _ $$ Hv
  iunfold kvFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt mvccpb.KeyValue l c.uf (kvSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt mvccpb.KeyValue l c.uf γ sc o (kvSize c) fr $$ Ho Hset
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of the
  -- fields so far
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝) at next with [n] as ⟨%nv1, n, %Hn1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.key ks.len _ Hkl (by assumption) (by unfold EtcdPb.kvSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.key ks.len _ Hkl (by assumption) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision : Nat) : Int)⌝) at next with [n] as ⟨%nv2, n, %Hn2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.createRevision _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.createRevision _ (by first | rfl | assumption | simp_all) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision : Nat) : Int)⌝) at next with [n] as ⟨%nv3, n, %Hn3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.modRevision _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.modRevision _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version : Nat) : Int)⌝) at next with [n] as ⟨%nv4, n, %Hn4⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.version _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.version _ (by first | rfl | assumption | simp_all) Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version + EtcdPb.lenSize c.value : Nat) : Int)⌝) at next with [n] as ⟨%nv5, n, %Hn5⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.value vs.len _ Hvl (by assumption) (by unfold EtcdPb.kvSize; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.value vs.len _ Hvl (by assumption) Hn4)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease : Nat) : Int)⌝) at next with [n] as ⟨%nv6, n, %Hn6⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.lease _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn5)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.lease _ (by first | rfl | assumption | simp_all) Hn5)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : kvSize c < 2 ^ 63 → sint.Z M = kvSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by unfold EtcdPb.kvSize; omega) Hn6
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
    imod pbCacheSt_store_set mvccpb.KeyValue l _ γ sc' o' _ _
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
      unfold kvFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem mvccpb.KeyValue.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    mvccpb.KeyValue.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l q c sc cached hcached
  wp_start as Hown
  iunfold kvOwnAt at Hown
  icases Hown with ⟨Hl, HB1, HB5, HUs, %Huf⟩
  rcases q with ⟨st, ks, vs, us, dk, dv, du⟩
  simp only
  ihave %Hkl := ownSlice_len _ _ _ $$ HB1
  ihave %Hvl := ownSlice_len _ _ _ $$ HB5
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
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
    · unfold kvOwnAt
      isplitl [state Key CreateRevision ModRevision Version Value Lease unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iframe HB1 HB5 HUs
      ipureintro; exact Huf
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
  -- the size, field by field, as in the frozen proof (each field's points-to through its join)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "Key" ∷ l.[mvccpb.KeyValue, go!"Key"] ↦ ks ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝) at next with [n Key] as ⟨%nv1, n, Key, %Hn1⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.key ks.len _ Hkl (by assumption) (by unfold EtcdPb.kvSize; omega) Hn0)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.key ks.len _ Hkl (by assumption) Hn0)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "CreateRevision" ∷ l.[mvccpb.KeyValue, go!"CreateRevision"] ↦ c.createRevision ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision : Nat) : Int)⌝) at next with [n CreateRevision] as ⟨%nv2, n, CreateRevision, %Hn2⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.createRevision _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn1)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.createRevision _ (by first | rfl | assumption | simp_all) Hn1)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "ModRevision" ∷ l.[mvccpb.KeyValue, go!"ModRevision"] ↦ c.modRevision ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision : Nat) : Int)⌝) at next with [n ModRevision] as ⟨%nv3, n, ModRevision, %Hn3⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.modRevision _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn2)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.modRevision _ (by first | rfl | assumption | simp_all) Hn2)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "Version" ∷ l.[mvccpb.KeyValue, go!"Version"] ↦ c.version ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version : Nat) : Int)⌝) at next with [n Version] as ⟨%nv4, n, Version, %Hn4⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.version _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn3)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.version _ (by first | rfl | assumption | simp_all) Hn3)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "Value" ∷ l.[mvccpb.KeyValue, go!"Value"] ↦ vs ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version + EtcdPb.lenSize c.value : Nat) : Int)⌝) at next with [n Value] as ⟨%nv5, n, Value, %Hn5⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_lenX _ _ c.value vs.len _ Hvl (by assumption) (by unfold EtcdPb.kvSize; omega) Hn4)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_len0 _ _ c.value vs.len _ Hvl (by assumption) Hn4)
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "Lease" ∷ l.[mvccpb.KeyValue, go!"Lease"] ↦ c.lease ∗
        "%Hn" ∷ ⌜EtcdPb.kvSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.varSize c.createRevision + EtcdPb.varSize c.modRevision + EtcdPb.varSize c.version + EtcdPb.lenSize c.value + EtcdPb.varSize c.lease : Nat) : Int)⌝) at next with [n Lease] as ⟨%nv6, n, Lease, %Hn6⟩
    · wp_if_destruct
      all_goals first
        | (try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_varX _ _ c.lease _ (by assumption) (by unfold EtcdPb.kvSize; omega) Hn5)
        | (try wp_auto
           first | wp_join_done | skip
           iexists _
           iframe
           ipureintro
           exact pbSz_var0 _ _ c.lease _ (by first | rfl | assumption | simp_all) Hn5)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : kvSize c < 2 ^ 63 → sint.Z M = kvSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by unfold EtcdPb.kvSize; omega) Hn6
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
    · unfold kvOwnAt
      isplitl [state Key CreateRevision ModRevision Version Value Lease unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iframe HB1 HB5 HUs
      ipureintro; exact Huf
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
