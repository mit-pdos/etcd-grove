/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/Event__PbModelSize.lean` (#37 S4.3 batch G; `PutResponse`'s, the enum `Type` added): as `PutRequest`'s
(`PutRequest__PbModelSize.lean`), each present sub-message's size by its own `PbModelSize(cached)` (under
its witness, the parent's, when cached), the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

instance ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem eventFresh_split (l : Loc) (c : EventC) (pk pp : Loc) (fr : Bool) :
    (l.[mvccpb.Event, go!"Kv"] ↦□ pk : IProp GF) -∗
      l.[mvccpb.Event, go!"PrevKv"] ↦□ pp -∗
      (if fr then eventFresh l c else True) -∗
      (if fr then pbFresh mvccpb.Event l c.uf (eventSize c) else True) ∗
      (if fr then eventSubFresh pk pp c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold eventFresh
    iintro #HH #HP ⟨#Hpf, %pk', %pp', #HH', #HP', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    iframe Hpf Hsf

theorem eventSubFresh_hdr (pk pp : Loc) (t : w32) (h : KvC) (ok : Option KvC) (u : List w8) (fr : Bool) :
    (if fr then eventSubFresh (GF := GF) pk pp ⟨t, some h, ok, u⟩ else True) ⊢
      (if fr then kvFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold eventSubFresh; iintro ⟨H, -⟩; iexact H

theorem eventSubFresh_kv (pk pp : Loc) (t : w32) (oh : Option KvC) (k : KvC) (u : List w8) (fr : Bool) :
    (if fr then eventSubFresh (GF := GF) pk pp ⟨t, oh, some k, u⟩ else True) ⊢
      (if fr then kvFresh pp k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold eventSubFresh; iintro ⟨-, H⟩; iexact H

theorem eventSubFresh_hdr' (pk pp : Loc) (t : w32) (h : KvC) (ok : Option KvC) (u : List w8) :
    eventSubFresh (GF := GF) pk pp ⟨t, some h, ok, u⟩ ⊢ kvFresh pk h := by
  unfold eventSubFresh; iintro ⟨H, -⟩; iexact H

theorem eventSubFresh_kv' (pk pp : Loc) (t : w32) (oh : Option KvC) (k : KvC) (u : List w8) :
    eventSubFresh (GF := GF) pk pp ⟨t, oh, some k, u⟩ ⊢ kvFresh pp k := by
  unfold eventSubFresh; iintro ⟨-, H⟩; iexact H

/-- A non-zero type's part: its tag and varint, added to the running sum `nv`. -/
theorem event_typeX (nv : w64) (t : w32) (ht : ¬ t = 0) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + varSize (W64 (sint.Z t)) < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 (sint.Z t))) : Int)) =
      (A + varSize (W64 (sint.Z t)) : Nat) := by
  have hx : ¬ W64 (sint.Z t) = 0 := fun h => ht ((rangeReq_sext_eq_zero t).1 h)
  have hv : varSize (W64 (sint.Z t)) = 1 + varintSize (uint.nat (W64 (sint.Z t))) := by
    unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

/-- A zero type adds nothing. -/
theorem event_type0 (nv : w64) (t : w32) (ht : t = 0) (A : Nat) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize (W64 (sint.Z t)) : Nat) := by
  have : W64 (sint.Z t) = 0 := (rangeReq_sext_eq_zero t).2 ht
  rw [this]
  simpa [varSize] using hn

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem mvccpb.Event.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := eventRoC_cells l c $$ Hro
  iunfold eventRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold eventSubs at Hsubs
  icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #Hh, #Hk⟩
  ihave ⟨Hpf, #Hsf⟩ := eventFresh_split l c pk pp fr $$ HH HP Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt mvccpb.Event l c.uf (eventSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt mvccpb.Event l c.uf γ sc o (eventSize c) fr $$ Ho Hset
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
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨t, oh, ok, u⟩
  all_goals try simp only at Huf Hul ⊢
  all_goals try wp_auto
  -- `Type`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn0" ∷ ⌜sint.Z nv0 = (0 + varSize (W64 (sint.Z t)) : Nat)⌝)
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
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
  all_goals rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optKv, optKv] at Huf Hul ⊢
  -- `Kv`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold kvRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := eventSubFresh_hdr pk _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pk _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `PrevKv`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold kvRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave Hkf := eventSubFresh_kv _ pp _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_KvSize pp _ _ fr) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, Hkfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `eventSize`, from the sub-messages' sizes, when it fits an `int`
    have key : eventSize rc < 2 ^ 63 → sint.Z M = eventSize rc := by
      intro hsz
      subst hM hrc
      try have hfr' := hcf rfl hsz
      have hV := event_varSize_le t
      have e0 : uint.nat nv0 = varSize (W64 (sint.Z t)) := by (clear_props_except [Hn0, hul, Hif, hV]; word)
      rw [models_lab.pbcodec.w64OfNat nv0 _ e0]
      try clear Hif
      simp only [eventSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = kvSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr hfr') (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      try (have e2 : uint.nat k2 = kvSize k := by
             have := Hk2 (by first | exact Or.inl rfl | exact Or.inr hfr') (by omega)
             word
           rw [e2, models_lab.pbcodec.w64OfNat k2 _ e2])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (kvSize h) = A at hsz ⊢
      try generalize varintSize (kvSize k) = B at hsz ⊢
      try generalize kvSize h = SH at hsz ⊢
      try generalize kvSize k = SK at hsz ⊢
      generalize varSize (W64 (sint.Z t)) = V at hsz hV ⊢
      try rw [show (0 : w64) = W64 0 from rfl]
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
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
    imod pbCacheSt_store_set mvccpb.Event l _ γ sc' o' _ _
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
        unfold eventFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _, _
        iframe HH HP
        unfold eventSubFresh
        simp only
        first
          | (isplitl [Hhfr]
             · iapply Hhfr
               ipureintro
               have := Hc.2
               simp only [eventSize, optLenSize, Option.map] at this
               first | exact ⟨Hc.1, by omega⟩ | omega
             · (first
               | (iapply Hkfr
                  ipureintro
                  have := Hc.2
                  simp only [eventSize, optLenSize, Option.map] at this
                  first | exact ⟨Hc.1, by omega⟩ | omega)
               | itrivial))
          | (isplitr
             · itrivial
             · (first
               | (iapply Hkfr
                  ipureintro
                  have := Hc.2
                  simp only [eventSize, optLenSize, Option.map] at this
                  first | exact ⟨Hc.1, by omega⟩ | omega)
               | itrivial))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem eventOwnPre_split (sc : w32) (pk pp : Loc) (c : EventC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (eventSize c)⌝ ∗ eventSubFresh (GF := GF) pk pp c else True) ⊢
      ⌜cached = true → sc = cacheStore (eventSize c)⌝ ∗
        (if cached then eventSubFresh pk pp c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem mvccpb.Event.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc pk pp cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := eventOwnPre_split sc pk pp c cached $$ Hpre
  iunfold eventOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
  obtain ⟨hty, hph, hpk, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, TY, PH, PK, us, S⟩
  simp only at hty hph hpk hsc Hul ⊢
  subst TY PH PK S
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
    · unfold eventOwnP
      iexists (mvccpb.Event.mk st _ pk pp us _)
      isplitl [state Type' Kv PrevKv unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hk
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
  all_goals rcases c with ⟨t, oh, ok, u⟩
  all_goals try simp only at Huf Hul ⊢
  all_goals try wp_auto
  -- `Type`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗ "Type'" ∷ l.[mvccpb.Event, go!"Type"] ↦ t ∗
        "%Hn0" ∷ ⌜sint.Z nv0 = (0 + varSize (W64 (sint.Z t)) : Nat)⌝)
      with [n m Type'] as ⟨%nv0, n, m, Type', %Hn0⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact event_typeX _ t _g 0 (by first | rfl | assumption) (by have := event_varSize_le t; omega))
             | exact event_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
  all_goals rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optKv, optKv] at Huf Hul ⊢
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
       first
         | (wp_apply (wp_KvSize pk h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_KvSize pk h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply eventSubFresh_hdr'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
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
       first
         | (wp_apply (wp_KvSize pp k false false) $$ [$Hpkg $Hk] as %k2 ⟨%Hk2, Hkfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_KvSize pp k true true) $$ [$Hpkg $Hk] as %k2 ⟨%Hk2, Hkfr⟩
            · simp only [↓reduceIte]; iapply eventSubFresh_kv'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : eventSize rc < 2 ^ 63 → sint.Z M = eventSize rc := by
      intro hsz
      subst hM hrc
      have hV := event_varSize_le t
      have e0 : uint.nat nv0 = varSize (W64 (sint.Z t)) := by (clear_props_except [Hn0, hul, Hif, hV]; word)
      rw [models_lab.pbcodec.w64OfNat nv0 _ e0]
      try clear Hif
      simp only [eventSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = kvSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      try (have e2 : uint.nat k2 = kvSize k := by
             have := Hk2 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
             word
           rw [e2, models_lab.pbcodec.w64OfNat k2 _ e2])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (kvSize h) = A at hsz ⊢
      try generalize varintSize (kvSize k) = B at hsz ⊢
      try generalize kvSize h = SH at hsz ⊢
      try generalize kvSize k = SK at hsz ⊢
      generalize varSize (W64 (sint.Z t)) = V at hsz hV ⊢
      try rw [show (0 : w64) = W64 0 from rfl]
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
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
    isplitl [state Type' Kv PrevKv unknownFields sizeCache HUs]
    · unfold eventOwnP
      iexists (mvccpb.Event.mk st _ _ _ us _)
      isplitl [state Type' Kv PrevKv unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      simp only [optKv, optKv]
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
        | (unfold eventSubFresh
           simp only
           first
             | (isplitl [Hhfr]
                · iapply Hhfr
                  ipureintro
                  simp only [eventSize, optLenSize, Option.map] at Hc
                  first | exact ⟨rfl, by omega⟩ | omega
                · (first
                  | (iapply Hkfr
                     ipureintro
                     simp only [eventSize, optLenSize, Option.map] at Hc
                     first | exact ⟨rfl, by omega⟩ | omega)
                  | itrivial))
             | (isplitr
                · itrivial
                · (first
                  | (iapply Hkfr
                     ipureintro
                     simp only [eventSize, optLenSize, Option.map] at Hc
                     first | exact ⟨rfl, by omega⟩ | omega)
                  | itrivial)))

end proof

end EtcdGrove
end Perennial
