/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
then the unknown fields' length: `alarmReqSize`; the cache is stored. Each field's `if` is joined (`wp_join`,
as `raftpb.Message`'s) into the running sum claimed under the size bound, so the code after it is proved
once (as `RangeRequest`'s, whose 13 fields would make 2^13 paths); each join case closes its sum by a step lemma guarded by a cheap
check of the branch (an unguarded mismatched lemma sends the unifier into `w64` arithmetic).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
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

/-! ## The running sum's steps -/

theorem alarmReq_stepZ (nv : w64) (A : Nat) (hn : sint.Z nv = A) (P : Nat) (hp : P = 0) :
    sint.Z nv = (A + P : Nat) := by
  subst hp; simpa using hn

theorem alarmReq_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem alarmReq_stepBool (nv : w64) (b : Bool) (hb1 : b = true) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + alarmReqBoolSize b < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = (A + alarmReqBoolSize b : Nat) := by
  subst hb1
  have h1 : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  simp only [alarmReqBoolSize, ↓reduceIte] at hb ⊢
  rw [h1]
  word

theorem alarmReq_stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize d < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize d : Nat) := by
  have hls : EtcdPb.lenSize d = 1 + varintSize d.length + d.length := by unfold EtcdPb.lenSize; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem alarmReq_sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AlarmRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AlarmRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := alarmReqRoC_cells l c $$ Hro
  iunfold alarmReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold alarmReqCells at Hc
  icases Hc with #Hf
  iunfold alarmReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold alarmReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.AlarmRequest l c.uf (alarmReqSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.AlarmRequest l c.uf γ sc o (alarmReqSize c) fr $$ Ho Hset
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
  -- the size, field by field
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨f1, f2, f3, u⟩
  all_goals simp only at Huf  Hul ⊢
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : alarmReqSize rc = varSize (W64 (sint.Z f1)) + varSize f2 + varSize (W64 (sint.Z f3)) + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Action`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
  -- `MemberID`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + varSize f2 : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Alarm`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + varSize f2 + varSize (W64 (sint.Z f3)) : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : alarmReqSize rc < 2 ^ 63 → sint.Z M = alarmReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        alarmReq_sizeAdd nv3 _ _ (Hnv3 hb) (by rw [hS] at hb; omega), hS]
      try (push_cast; omega)
    subst hrc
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
    imod pbCacheSt_store_set etcdserverpb.AlarmRequest l _ γ sc' o' _ _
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
      unfold alarmReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem AlarmRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AlarmRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold alarmReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold alarmReqOwnV at Hv
  icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, u⟩
  rcases sv with ⟨st, X1, X2, X3, us, S⟩
  simp only at hX1 hX2 hX3 Huf Hsc  Hul hcached hrc ⊢
  subst X1 X2 X3 S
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
    · unfold alarmReqOwnAt alarmReqOwnV
      iexists (etcdserverpb.AlarmRequest.mk st _ _ _ us _)
      isplitl [state Action MemberID Alarm unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
  -- the size, field by field
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : alarmReqSize rc = varSize (W64 (sint.Z f1)) + varSize f2 + varSize (W64 (sint.Z f3)) + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Action`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Action" ∷ l.[etcdserverpb.AlarmRequest, go!"Action"] ↦ f1 ∗
        "%Hnv1" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m Action] as ⟨%nv1, n, m, Action, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((alarmReq_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
  -- `MemberID`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "MemberID" ∷ l.[etcdserverpb.AlarmRequest, go!"MemberID"] ↦ f2 ∗
        "%Hnv2" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + varSize f2 : Nat)⌝)
      with [n m MemberID] as ⟨%nv2, n, m, MemberID, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv1 f2 (by assumption) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Alarm`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Alarm" ∷ l.[etcdserverpb.AlarmRequest, go!"Alarm"] ↦ f3 ∗
        "%Hnv3" ∷ ⌜alarmReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + varSize f2 + varSize (W64 (sint.Z f3)) : Nat)⌝)
      with [n m Alarm] as ⟨%nv3, n, m, Alarm, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepVar nv2 (W64 (sint.Z f3)) (fun h => (show ¬ f3 = 0 by assumption) ((alarmReq_sext_eq_zero f3).1 h)) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact alarmReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, alarmReq_sext_eq_zero]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : alarmReqSize rc < 2 ^ 63 → sint.Z M = alarmReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        alarmReq_sizeAdd nv3 _ _ (Hnv3 hb) (by rw [hS] at hb; omega), hS]
      try (push_cast; omega)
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
    isplitl
    · unfold alarmReqOwnAt alarmReqOwnV
      iexists (etcdserverpb.AlarmRequest.mk st _ _ _ us _)
      isplitl [state Action MemberID Alarm unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
