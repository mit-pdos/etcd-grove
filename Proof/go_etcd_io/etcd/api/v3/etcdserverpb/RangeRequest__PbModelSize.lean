/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
then the unknown fields' length: `rangeReqSize`; the cache is stored. Each field's `if` is joined (`wp_join`,
as `raftpb.Message`'s) into the running sum claimed under the size bound, so the code after it is proved
once (13 fields: 2^13 paths otherwise); each join case closes its sum by a step lemma guarded by a cheap
check of the branch (an unguarded mismatched lemma sends the unifier into `w64` arithmetic).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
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

theorem rangeReq_stepZ (nv : w64) (A : Nat) (hn : sint.Z nv = A) (P : Nat) (hp : P = 0) :
    sint.Z nv = (A + P : Nat) := by
  subst hp; simpa using hn

theorem rangeReq_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem rangeReq_stepBool (nv : w64) (b : Bool) (hb1 : b = true) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + rangeReqBoolSize b < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = (A + rangeReqBoolSize b : Nat) := by
  subst hb1
  have h1 : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  simp only [rangeReqBoolSize, ↓reduceIte] at hb ⊢
  rw [h1]
  word

theorem rangeReq_stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize d < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize d : Nat) := by
  have hls : EtcdPb.lenSize d = 1 + varintSize d.length + d.length := by unfold EtcdPb.lenSize; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem rangeReq_sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    RangeRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := rangeReqRoC_cells l c $$ Hro
  iunfold rangeReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold rangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
  iunfold rangeReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8, #HF9, #HF10, #HF11, #HF12, #HF13⟩
  iunfold rangeReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.RangeRequest l c.uf (rangeReqSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.RangeRequest l c.uf γ sc o (rangeReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  all_goals simp only at Huf HBl1 HBl2 Hul ⊢
  all_goals (try wp_auto)
  all_goals
    have hbl1 : uint.nat s1.len = f1.length := models_lab.pbcodec.uintOfSint _ _ HBl1
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : rangeReqSize rc = EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 + varSize f13 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Key`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize f1 : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `Limit`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Revision`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hnv4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `SortOrder`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv5 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
  -- `SortTarget`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv6" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv6 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) : Nat)⌝)
      with [n m] as ⟨%nv6, n, m, %Hnv6⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
  -- `Serializable`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv7" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv7 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 : Nat)⌝)
      with [n m] as ⟨%nv7, n, m, %Hnv7⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `KeysOnly`
  all_goals
    wp_join iprop(∃ nv8 : w64, "n" ∷ n_ptr ↦ nv8 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv8" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv8 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 : Nat)⌝)
      with [n m] as ⟨%nv8, n, m, %Hnv8⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `CountOnly`
  all_goals
    wp_join iprop(∃ nv9 : w64, "n" ∷ n_ptr ↦ nv9 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv9" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv9 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 : Nat)⌝)
      with [n m] as ⟨%nv9, n, m, %Hnv9⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `MinModRevision`
  all_goals
    wp_join iprop(∃ nv10 : w64, "n" ∷ n_ptr ↦ nv10 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv10" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv10 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 : Nat)⌝)
      with [n m] as ⟨%nv10, n, m, %Hnv10⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MaxModRevision`
  all_goals
    wp_join iprop(∃ nv11 : w64, "n" ∷ n_ptr ↦ nv11 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv11" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv11 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 : Nat)⌝)
      with [n m] as ⟨%nv11, n, m, %Hnv11⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MinCreateRevision`
  all_goals
    wp_join iprop(∃ nv12 : w64, "n" ∷ n_ptr ↦ nv12 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv12" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv12 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 : Nat)⌝)
      with [n m] as ⟨%nv12, n, m, %Hnv12⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MaxCreateRevision`
  all_goals
    wp_join iprop(∃ nv13 : w64, "n" ∷ n_ptr ↦ nv13 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv13" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv13 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 + varSize f13 : Nat)⌝)
      with [n m] as ⟨%nv13, n, m, %Hnv13⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : rangeReqSize rc < 2 ^ 63 → sint.Z M = rangeReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        rangeReq_sizeAdd nv13 _ _ (Hnv13 hb) (by rw [hS] at hb; omega), hS]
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
    imod pbCacheSt_store_set etcdserverpb.RangeRequest l _ γ sc' o' _ _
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
      unfold rangeReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem RangeRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    RangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold rangeReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold rangeReqOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX3, hX4, hX5, hX6, hX7, hX8, hX9, hX10, hX11, hX12, hX13, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  rcases sv with ⟨st, s1, s2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, us, S⟩
  simp only at hX3 hX4 hX5 hX6 hX7 hX8 hX9 hX10 hX11 hX12 hX13 Huf Hsc HBl1 HBl2 Hul hcached hrc ⊢
  subst X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 S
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
    · unfold rangeReqOwnAt rangeReqOwnV
      iexists (etcdserverpb.RangeRequest.mk st s1 s2 _ _ _ _ _ _ _ _ _ _ _ us _)
      isplitl [state Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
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
    have hbl1 : uint.nat s1.len = f1.length := models_lab.pbcodec.uintOfSint _ _ HBl1
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : rangeReqSize rc = EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 + varSize f13 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Key`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Key" ∷ l.[etcdserverpb.RangeRequest, go!"Key"] ↦ s1 ∗
        "%Hnv1" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize f1 : Nat)⌝)
      with [n m Key] as ⟨%nv1, n, m, Key, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "RangeEnd" ∷ l.[etcdserverpb.RangeRequest, go!"RangeEnd"] ↦ s2 ∗
        "%Hnv2" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m RangeEnd] as ⟨%nv2, n, m, RangeEnd, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `Limit`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Limit" ∷ l.[etcdserverpb.RangeRequest, go!"Limit"] ↦ f3 ∗
        "%Hnv3" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 : Nat)⌝)
      with [n m Limit] as ⟨%nv3, n, m, Limit, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Revision`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "Revision" ∷ l.[etcdserverpb.RangeRequest, go!"Revision"] ↦ f4 ∗
        "%Hnv4" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 : Nat)⌝)
      with [n m Revision] as ⟨%nv4, n, m, Revision, %Hnv4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv3 f4 (by assumption) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `SortOrder`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "SortOrder" ∷ l.[etcdserverpb.RangeRequest, go!"SortOrder"] ↦ f5 ∗
        "%Hnv5" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv5 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) : Nat)⌝)
      with [n m SortOrder] as ⟨%nv5, n, m, SortOrder, %Hnv5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv4 (W64 (sint.Z f5)) (fun h => (show ¬ f5 = 0 by assumption) ((rangeReq_sext_eq_zero f5).1 h)) _ (Hnv4 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv4 _ (Hnv4 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
  -- `SortTarget`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "SortTarget" ∷ l.[etcdserverpb.RangeRequest, go!"SortTarget"] ↦ f6 ∗
        "%Hnv6" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv6 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) : Nat)⌝)
      with [n m SortTarget] as ⟨%nv6, n, m, SortTarget, %Hnv6⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv5 (W64 (sint.Z f6)) (fun h => (show ¬ f6 = 0 by assumption) ((rangeReq_sext_eq_zero f6).1 h)) _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, rangeReq_sext_eq_zero]))))
  -- `Serializable`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "Serializable" ∷ l.[etcdserverpb.RangeRequest, go!"Serializable"] ↦ f7 ∗
        "%Hnv7" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv7 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 : Nat)⌝)
      with [n m Serializable] as ⟨%nv7, n, m, Serializable, %Hnv7⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv6 _ rfl _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `KeysOnly`
  all_goals
    wp_join iprop(∃ nv8 : w64, "n" ∷ n_ptr ↦ nv8 ∗ "m" ∷ m_ptr ↦ l ∗
        "KeysOnly" ∷ l.[etcdserverpb.RangeRequest, go!"KeysOnly"] ↦ f8 ∗
        "%Hnv8" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv8 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 : Nat)⌝)
      with [n m KeysOnly] as ⟨%nv8, n, m, KeysOnly, %Hnv8⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `CountOnly`
  all_goals
    wp_join iprop(∃ nv9 : w64, "n" ∷ n_ptr ↦ nv9 ∗ "m" ∷ m_ptr ↦ l ∗
        "CountOnly" ∷ l.[etcdserverpb.RangeRequest, go!"CountOnly"] ↦ f9 ∗
        "%Hnv9" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv9 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 : Nat)⌝)
      with [n m CountOnly] as ⟨%nv9, n, m, CountOnly, %Hnv9⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepBool nv8 _ rfl _ (Hnv8 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv8 _ (Hnv8 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `MinModRevision`
  all_goals
    wp_join iprop(∃ nv10 : w64, "n" ∷ n_ptr ↦ nv10 ∗ "m" ∷ m_ptr ↦ l ∗
        "MinModRevision" ∷ l.[etcdserverpb.RangeRequest, go!"MinModRevision"] ↦ f10 ∗
        "%Hnv10" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv10 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 : Nat)⌝)
      with [n m MinModRevision] as ⟨%nv10, n, m, MinModRevision, %Hnv10⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv9 f10 (by assumption) _ (Hnv9 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv9 _ (Hnv9 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MaxModRevision`
  all_goals
    wp_join iprop(∃ nv11 : w64, "n" ∷ n_ptr ↦ nv11 ∗ "m" ∷ m_ptr ↦ l ∗
        "MaxModRevision" ∷ l.[etcdserverpb.RangeRequest, go!"MaxModRevision"] ↦ f11 ∗
        "%Hnv11" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv11 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 : Nat)⌝)
      with [n m MaxModRevision] as ⟨%nv11, n, m, MaxModRevision, %Hnv11⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv10 f11 (by assumption) _ (Hnv10 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv10 _ (Hnv10 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MinCreateRevision`
  all_goals
    wp_join iprop(∃ nv12 : w64, "n" ∷ n_ptr ↦ nv12 ∗ "m" ∷ m_ptr ↦ l ∗
        "MinCreateRevision" ∷ l.[etcdserverpb.RangeRequest, go!"MinCreateRevision"] ↦ f12 ∗
        "%Hnv12" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv12 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 : Nat)⌝)
      with [n m MinCreateRevision] as ⟨%nv12, n, m, MinCreateRevision, %Hnv12⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv11 f12 (by assumption) _ (Hnv11 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv11 _ (Hnv11 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `MaxCreateRevision`
  all_goals
    wp_join iprop(∃ nv13 : w64, "n" ∷ n_ptr ↦ nv13 ∗ "m" ∷ m_ptr ↦ l ∗
        "MaxCreateRevision" ∷ l.[etcdserverpb.RangeRequest, go!"MaxCreateRevision"] ↦ f13 ∗
        "%Hnv13" ∷ ⌜rangeReqSize rc < 2 ^ 63 → sint.Z nv13 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + varSize f4 + varSize (W64 (sint.Z f5)) + varSize (W64 (sint.Z f6)) + rangeReqBoolSize f7 + rangeReqBoolSize f8 + rangeReqBoolSize f9 + varSize f10 + varSize f11 + varSize f12 + varSize f13 : Nat)⌝)
      with [n m MaxCreateRevision] as ⟨%nv13, n, m, MaxCreateRevision, %Hnv13⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepVar nv12 f13 (by assumption) _ (Hnv12 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact rangeReq_stepZ nv12 _ (Hnv12 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : rangeReqSize rc < 2 ^ 63 → sint.Z M = rangeReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        rangeReq_sizeAdd nv13 _ _ (Hnv13 hb) (by rw [hS] at hb; omega), hS]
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
    · unfold rangeReqOwnAt rangeReqOwnV
      iexists (etcdserverpb.RangeRequest.mk st s1 s2 _ _ _ _ _ _ _ _ _ _ _ us _)
      isplitl [state Key RangeEnd Limit Revision SortOrder SortTarget Serializable KeysOnly CountOnly MinModRevision MaxModRevision MinCreateRevision MaxCreateRevision unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
