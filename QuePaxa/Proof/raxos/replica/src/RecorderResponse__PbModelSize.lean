/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelSize.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s, `S` in place of the enum, the flag `ClientBatchesNotFound` added as `PutRequest`'s flags): as `PutRequest`'s
(`PutRequest__PbModelSize.lean`), each present sub-message's size by its own `PbModelSize(cached)` (under
its witness, the parent's, when cached), the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly

@[expose] public section

-- Build speed: the unused-variables linter cost 0.9s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem qpRrFresh_split (l : Loc) (c : QpRrC) (pk pp : Loc) (fr : Bool) :
    (l.[raxos.replica.src.RecorderResponse, go!"F"] ↦□ pk : IProp GF) -∗
      l.[raxos.replica.src.RecorderResponse, go!"M"] ↦□ pp -∗
      (if fr then qpRrFresh l c else True) -∗
      (if fr then pbFresh raxos.replica.src.RecorderResponse l c.uf (qpRrSize c) else True) ∗
      (if fr then qpRrSubFresh pk pp c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold qpRrFresh
    iintro #HH #HP ⟨#Hpf, %pk', %pp', #HH', #HP', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    iframe Hpf Hsf

theorem qpRrSubFresh_hdr (pk pp : Loc) (t : w64) (h : QpRrPropC) (ok : Option QpRrPropC) (b : Bool) (u : List w8) (fr : Bool) :
    (if fr then qpRrSubFresh (GF := GF) pk pp ⟨t, some h, ok, b, u⟩ else True) ⊢
      (if fr then qpRrPropFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpRrSubFresh; iintro ⟨H, -⟩; iexact H

theorem qpRrSubFresh_kv (pk pp : Loc) (t : w64) (oh : Option QpRrPropC) (k : QpRrPropC) (b : Bool) (u : List w8) (fr : Bool) :
    (if fr then qpRrSubFresh (GF := GF) pk pp ⟨t, oh, some k, b, u⟩ else True) ⊢
      (if fr then qpRrPropFresh pp k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpRrSubFresh; iintro ⟨-, H⟩; iexact H

theorem qpRrSubFresh_hdr' (pk pp : Loc) (t : w64) (h : QpRrPropC) (ok : Option QpRrPropC) (b : Bool) (u : List w8) :
    qpRrSubFresh (GF := GF) pk pp ⟨t, some h, ok, b, u⟩ ⊢ qpRrPropFresh pk h := by
  unfold qpRrSubFresh; iintro ⟨H, -⟩; iexact H

theorem qpRrSubFresh_kv' (pk pp : Loc) (t : w64) (oh : Option QpRrPropC) (k : QpRrPropC) (b : Bool) (u : List w8) :
    qpRrSubFresh (GF := GF) pk pp ⟨t, oh, some k, b, u⟩ ⊢ qpRrPropFresh pp k := by
  unfold qpRrSubFresh; iintro ⟨-, H⟩; iexact H

/-- A non-zero `S`'s part: its tag and varint, added to the running sum `nv`. -/
theorem qpRr_typeX (nv : w64) (t : w64) (ht : ¬ t = 0) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + varSize t < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat t) : Int)) = (A + varSize t : Nat) := by
  have hv : varSize t = 1 + varintSize (uint.nat t) := by
    unfold varSize; rw [if_neg ht]
  rw [hv] at hb ⊢
  word

/-- A zero `S` adds nothing. -/
theorem qpRr_type0 (nv : w64) (t : w64) (ht : t = 0) (A : Nat) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize t : Nat) := by
  subst ht
  simpa [varSize] using hn

theorem qpRr_varSize_le (t : w64) : varSize t ≤ 11 := by
  unfold varSize
  split
  · omega
  · have := rangeReq_varintSize_lt_two_pow_64 (uint.nat t) (by simp only [uint.nat]; have := t.isLt; omega)
    omega

theorem qpRr_hb1 : varintSize (uint.nat (W64 1)) = 1 := by
  simp [uint.nat, varintSize, Wire.varintEnc_lt128]

theorem qpRr_hv1 : varintSize 1 = 1 := by
  simp [varintSize, Wire.varintEnc_lt128]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpRrRoC_cells l c $$ Hro
  iunfold qpRrRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold qpRrSubs at Hsubs
  icases Hsubs with ⟨%pk, %pp, #HT, #HH, #HP, #HB, #Hh, #Hk⟩
  ihave ⟨Hpf, #Hsf⟩ := qpRrFresh_split l c pk pp fr $$ HH HP Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.RecorderResponse l c.uf (qpRrSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.RecorderResponse l c.uf γ sc o (qpRrSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨t, oh, ok, b, u⟩
  all_goals try simp only at Huf Hul ⊢
  all_goals try wp_auto
  -- `S`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn0" ∷ ⌜sint.Z nv0 = (0 + varSize t : Nat)⌝)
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
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
  all_goals rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optQpRrProp, optQpRrProp] at Huf Hul ⊢
  -- `F`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpRrPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := qpRrSubFresh_hdr pk _ _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `M`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold qpRrPropRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       ihave Hkf := qpRrSubFresh_kv _ pp _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pp _ _ fr) $$ [$Hpkg $Hk $Hkf] as %k2 ⟨%Hk2, Hkfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `ClientBatchesNotFound`
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint))
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `qpRrSize`, from the sub-messages' sizes, when it fits an `int`
    have key : qpRrSize rc < 2 ^ 63 → sint.Z M = qpRrSize rc := by
      intro hsz
      subst hM hrc
      have hV := qpRr_varSize_le t
      have e0 : uint.nat nv0 = varSize t := by (clear_props_except [Hn0, hul, Hif, hV]; word)
      rw [models_lab.pbcodec.w64OfNat nv0 _ e0]
      try clear Hif
      simp only [qpRrSize, optLenSize, Option.map, qpRrBoolSize, ↓reduceIte, Bool.false_eq_true] at hsz ⊢
      try simp only [qpRr_hb1, qpRr_hv1] at hsz ⊢
      try (have e1 : uint.nat k1 = qpRrPropSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      try (have e2 : uint.nat k2 = qpRrPropSize k := by
             have := Hk2 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) (by omega)
             word
           rw [e2, models_lab.pbcodec.w64OfNat k2 _ e2])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (qpRrPropSize h) = A at hsz ⊢
      try generalize varintSize (qpRrPropSize k) = B at hsz ⊢
      try generalize qpRrPropSize h = SH at hsz ⊢
      try generalize qpRrPropSize k = SK at hsz ⊢
      generalize varSize t = V at hsz hV ⊢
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
    imod pbCacheSt_store_set raxos.replica.src.RecorderResponse l _ γ sc' o' _ _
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
        unfold qpRrFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _, _
        iframe HH HP
        unfold qpRrSubFresh
        simp only
        first
          | (isplitl [Hhfr]
             · iapply Hhfr
               ipureintro
               have := Hc.2
               simp only [qpRrSize, optLenSize, Option.map] at this
               first | exact ⟨Hc.1, by omega⟩ | omega
             · (first
               | (iapply Hkfr
                  ipureintro
                  have := Hc.2
                  simp only [qpRrSize, optLenSize, Option.map] at this
                  first | exact ⟨Hc.1, by omega⟩ | omega)
               | itrivial))
          | (isplitr
             · itrivial
             · (first
               | (iapply Hkfr
                  ipureintro
                  have := Hc.2
                  simp only [qpRrSize, optLenSize, Option.map] at this
                  first | exact ⟨Hc.1, by omega⟩ | omega)
               | itrivial))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem qpRrOwnPre_split (sc : w32) (pk pp : Loc) (c : QpRrC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (qpRrSize c)⌝ ∗ qpRrSubFresh (GF := GF) pk pp c else True) ⊢
      ⌜cached = true → sc = cacheStore (qpRrSize c)⌝ ∗
        (if cached then qpRrSubFresh pk pp c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxRecorderResponse_Proposal.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc pk pp cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := qpRrOwnPre_split sc pk pp c cached $$ Hpre
  iunfold qpRrOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hk, ⟨%du, HUs⟩⟩
  obtain ⟨hty, hph, hpk, hnf, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, SC, us, TY, PH, PK, NF⟩
  simp only at hty hph hpk hnf hsc Hul ⊢
  subst TY PH PK NF SC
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
    · unfold qpRrOwnP
      iexists (raxos.replica.src.RecorderResponse.mk st _ us _ pk pp _)
      isplitl [state sizeCache unknownFields S F M ClientBatchesNotFound]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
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
  all_goals rcases c with ⟨t, oh, ok, b, u⟩
  all_goals try simp only at Huf Hul ⊢
  all_goals try wp_auto
  -- `S`
  all_goals
    wp_join iprop(∃ nv0 : w64, "n" ∷ n_ptr ↦ nv0 ∗ "m" ∷ m_ptr ↦ l ∗ "S" ∷ l.[raxos.replica.src.RecorderResponse, go!"S"] ↦ t ∗
        "%Hn0" ∷ ⌜sint.Z nv0 = (0 + varSize t : Nat)⌝)
      with [n m S] as ⟨%nv0, n, m, S, %Hn0⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ t = 0 := (by assumption); exact qpRr_typeX _ t _g 0 (by first | rfl | assumption) (by have := qpRr_varSize_le t; omega))
             | exact qpRr_type0 _ _ (by first | rfl | assumption) 0 (by first | rfl | assumption))
  all_goals rcases oh with _ | h <;> rcases ok with _ | k
  all_goals simp only [optQpRrProp, optQpRrProp] at Huf Hul ⊢
  -- `F`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpRrPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_PropSize pk h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_PropSize pk h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply qpRrSubFresh_hdr'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `M`
  all_goals first
    | (icases Hk with %Hpk
       subst Hpk
       try wp_auto)
    | (ihave %Hpkn : ⌜pp ≠ null⌝ $$ [Hk]
       · iunfold qpRrPropRoC at Hk; icases Hk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hpkn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_PropSize pp k false false) $$ [$Hpkg $Hk] as %k2 ⟨%Hk2, Hkfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_PropSize pp k true true) $$ [$Hpkg $Hk] as %k2 ⟨%Hk2, Hkfr⟩
            · simp only [↓reduceIte]; iapply qpRrSubFresh_kv'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `ClientBatchesNotFound`
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint))
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : qpRrSize rc < 2 ^ 63 → sint.Z M = qpRrSize rc := by
      intro hsz
      subst hM hrc
      have hV := qpRr_varSize_le t
      have e0 : uint.nat nv0 = varSize t := by (clear_props_except [Hn0, hul, Hif, hV]; word)
      rw [models_lab.pbcodec.w64OfNat nv0 _ e0]
      try clear Hif
      simp only [qpRrSize, optLenSize, Option.map, qpRrBoolSize, ↓reduceIte, Bool.false_eq_true] at hsz ⊢
      try simp only [qpRr_hb1, qpRr_hv1] at hsz ⊢
      try (have e1 : uint.nat k1 = qpRrPropSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      try (have e2 : uint.nat k2 = qpRrPropSize k := by
             have := Hk2 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
             word
           rw [e2, models_lab.pbcodec.w64OfNat k2 _ e2])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (qpRrPropSize h) = A at hsz ⊢
      try generalize varintSize (qpRrPropSize k) = B at hsz ⊢
      try generalize qpRrPropSize h = SH at hsz ⊢
      try generalize qpRrPropSize k = SK at hsz ⊢
      generalize varSize t = V at hsz hV ⊢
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
    isplitl [state sizeCache unknownFields S F M ClientBatchesNotFound HUs]
    · unfold qpRrOwnP
      iexists (raxos.replica.src.RecorderResponse.mk st _ us _ _ _ _)
      isplitl [state sizeCache unknownFields S F M ClientBatchesNotFound]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      simp only [optQpRrProp, optQpRrProp]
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
        | (unfold qpRrSubFresh
           simp only
           first
             | (isplitl [Hhfr]
                · iapply Hhfr
                  ipureintro
                  simp only [qpRrSize, optLenSize, Option.map] at Hc
                  first | exact ⟨rfl, by omega⟩ | omega
                · (first
                  | (iapply Hkfr
                     ipureintro
                     simp only [qpRrSize, optLenSize, Option.map] at Hc
                     first | exact ⟨rfl, by omega⟩ | omega)
                  | itrivial))
             | (isplitr
                · itrivial
                · (first
                  | (iapply Hkfr
                     ipureintro
                     simp only [qpRrSize, optLenSize, Option.map] at Hc
                     first | exact ⟨rfl, by omega⟩ | omega)
                  | itrivial)))

end proof

end EtcdGrove
end Perennial
