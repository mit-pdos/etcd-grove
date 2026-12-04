/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Permission__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
then the unknown fields' length: `permSize`; the cache is stored. Each field's `if` is joined (`wp_join`,
as `raftpb.Message`'s) into the running sum claimed under the size bound, so the code after it is proved
once (as `RangeRequest`'s, whose 13 fields would make 2^13 paths); each join case closes its sum by a step lemma guarded by a cheap
check of the branch (an unguarded mismatched lemma sends the unifier into `w64` arithmetic).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-! ## The running sum's steps -/

theorem perm_stepZ (nv : w64) (A : Nat) (hn : sint.Z nv = A) (P : Nat) (hp : P = 0) :
    sint.Z nv = (A + P : Nat) := by
  subst hp; simpa using hn

theorem perm_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem perm_stepBool (nv : w64) (b : Bool) (hb1 : b = true) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + permBoolSize b < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = (A + permBoolSize b : Nat) := by
  subst hb1
  have h1 : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  simp only [permBoolSize, ↓reduceIte] at hb ⊢
  rw [h1]
  word

theorem perm_stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize d < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize d : Nat) := by
  have hls : EtcdPb.lenSize d = 1 + varintSize d.length + d.length := by unfold EtcdPb.lenSize; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem perm_sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Permission.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Permission.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := permRoC_cells l c $$ Hro
  iunfold permRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold permCells at Hc
  icases Hc with ⟨%s2, %s3, #Hf, #HB2, #HB3⟩
  iunfold permFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold permFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt authpb.Permission l c.uf (permSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt authpb.Permission l c.uf γ sc o (permSize c) fr $$ Ho Hset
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
  all_goals simp only at Huf HBl2 HBl3 Hul ⊢
  all_goals (try wp_auto)
  all_goals
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hbl3 : uint.nat s3.len = f3.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : permSize rc = varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 + EtcdPb.lenSize f3 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `PermType`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))))
  -- `Key`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 + EtcdPb.lenSize f3 : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : permSize rc < 2 ^ 63 → sint.Z M = permSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        perm_sizeAdd nv3 _ _ (Hnv3 hb) (by rw [hS] at hb; omega), hS]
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
    imod pbCacheSt_store_set authpb.Permission l _ γ sc' o' _ _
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
      unfold permFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem Permission.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Permission.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold permOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold permOwnV at Hv
  icases Hv with ⟨⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, u⟩
  rcases sv with ⟨st, X1, s2, s3, us, S⟩
  simp only at hX1 Huf Hsc HBl2 HBl3 Hul hcached hrc ⊢
  subst X1 S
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
    · unfold permOwnAt permOwnV
      iexists (authpb.Permission.mk st _ s2 s3 us _)
      isplitl [state PermType Key RangeEnd unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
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
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hbl3 : uint.nat s3.len = f3.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : permSize rc = varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 + EtcdPb.lenSize f3 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `PermType`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "PermType" ∷ l.[authpb.Permission, go!"PermType"] ↦ f1 ∗
        "%Hnv1" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m PermType] as ⟨%nv1, n, m, PermType, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((perm_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, perm_sext_eq_zero]))))
  -- `Key`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Key" ∷ l.[authpb.Permission, go!"Key"] ↦ s2 ∗
        "%Hnv2" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m Key] as ⟨%nv2, n, m, Key, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "RangeEnd" ∷ l.[authpb.Permission, go!"RangeEnd"] ↦ s3 ∗
        "%Hnv3" ∷ ⌜permSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + EtcdPb.lenSize f2 + EtcdPb.lenSize f3 : Nat)⌝)
      with [n m RangeEnd] as ⟨%nv3, n, m, RangeEnd, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact perm_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : permSize rc < 2 ^ 63 → sint.Z M = permSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        perm_sizeAdd nv3 _ _ (Hnv3 hb) (by rw [hS] at hb; omega), hS]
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
    · unfold permOwnAt permOwnV
      iexists (authpb.Permission.mk st _ s2 s3 us _)
      isplitl [state PermType Key RangeEnd unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
