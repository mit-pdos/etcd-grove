/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchCreateRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too; the
packed `filters`, if non-empty, its elements' varints summed by a loop, `wcrPack`'s length, then its record),
then the unknown fields' length: `watchCreateReqSize`; the cache is stored. Each field's `if` is joined (`wp_join`,
as `raftpb.Message`'s) into the running sum claimed under the size bound, so the code after it is proved
once (8 fields: 2^8 paths otherwise); each join case closes its sum by a step lemma guarded by a cheap
check of the branch (an unguarded mismatched lemma sends the unifier into `w64` arithmetic).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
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

/-! ## The running sum's steps -/

theorem watchCreateReq_stepZ (nv : w64) (A : Nat) (hn : sint.Z nv = A) (P : Nat) (hp : P = 0) :
    sint.Z nv = (A + P : Nat) := by
  subst hp; simpa using hn

theorem watchCreateReq_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem watchCreateReq_stepBool (nv : w64) (b : Bool) (hb1 : b = true) (A : Nat) (hn : sint.Z nv = A)
    (hb : A + rangeReqBoolSize b < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = (A + rangeReqBoolSize b : Nat) := by
  subst hb1
  have h1 : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  simp only [rangeReqBoolSize, ↓reduceIte] at hb ⊢
  rw [h1]
  word

theorem watchCreateReq_stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize d < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize d : Nat) := by
  have hls : EtcdPb.lenSize d = 1 + varintSize d.length + d.length := by unfold EtcdPb.lenSize; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem watchCreateReq_sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

/-- The packed payload's length, element by element. -/
theorem wcrPack_take_succ (fs : List w32) (j : Nat) (x : w32) (hx : fs[j]? = some x) :
    (wcrPack (fs.take (j + 1))).length =
      (wcrPack (fs.take j)).length + varintSize (uint.nat (W64 (sint.Z x))) := by
  rw [List.take_succ, hx]
  simp [wcrPack_append, wcrPack_singleton, wcrEnumEnc, varintSize]

theorem wcrPack_take_le (fs : List w32) (j : Nat) : (wcrPack (fs.take j)).length ≤ (wcrPack fs).length := by
  conv => rhs; rw [← List.take_append_drop j fs]
  rw [wcrPack_append, List.length_append]; omega

theorem watchCreateReq_pack_le (c : WatchCreateReqC) : (wcrPack c.filters).length ≤ watchCreateReqSize c :=
  watchCreateReqSize_pack_le c

/-- One element's varint added to the payload's running length. -/
theorem watchCreateReq_packStep (fs : List w32) (j : Nat) (x : w32) (hx : fs[j]? = some x) (cv : w64)
    (hc : sint.Z cv = ((wcrPack (fs.take j)).length : Nat)) (hb : (wcrPack fs).length < 2 ^ 63) :
    sint.Z (cv + W64 (varintSize (uint.nat (W64 (sint.Z x))) : Int)) = ((wcrPack (fs.take (j + 1))).length : Nat) := by
  have hle := wcrPack_take_le fs (j + 1)
  rw [wcrPack_take_succ fs j x hx] at hle ⊢
  rw [watchCreateReq_sizeAdd cv _ _ hc (by omega)]
  push_cast; rfl

/-- The sum up to `filters` is below the size's bound (a lemma, not a `by omega` inside `all_goals`). -/
theorem wcr_bound9 {S x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat} (hS : S = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9)
    (hb : S < 2 ^ 63) : 0 + x1 + x2 + x3 + x4 + x5 < 2 ^ 63 := by omega

/-- The packed record added to the running sum (the payload's length `cv`). -/
theorem watchCreateReq_packRec (nv cv : w64) (fs : List w32) (hc : sint.Z cv = ((wcrPack fs).length : Nat))
    (hf : fs ≠ []) (A : Nat) (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize (wcrPack fs) < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat cv) : Int) + cv) = (A + EtcdPb.lenSize (wcrPack fs) : Nat) := by
  have hd : wcrPack fs ≠ [] := by rw [Ne, wcrPack_nil]; exact hf
  have hls : EtcdPb.lenSize (wcrPack fs) = 1 + varintSize (wcrPack fs).length + (wcrPack fs).length := by
    unfold EtcdPb.lenSize; rw [if_neg hd]
  have hu : uint.nat cv = (wcrPack fs).length := by
    have : 0 ≤ sint.Z cv := by rw [hc]; omega
    word
  rw [hls] at hb ⊢
  rw [hu]
  have hL' : cv = W64 ((wcrPack fs).length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hu]; simp
  subst hL'
  word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchCreateRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := watchCreateReqRoC_cells l c $$ Hro
  iunfold watchCreateReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold watchCreateReqCells at Hc
  icases Hc with ⟨%s1, %s2, %s3, #Hf, #HB1, #HB2, #HB3⟩
  iunfold watchCreateReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8⟩
  iunfold watchCreateReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.WatchCreateRequest l c.uf (watchCreateReqSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.WatchCreateRequest l c.uf γ sc o (watchCreateReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, u⟩
  all_goals simp only at Huf HBl1 HBl2 HBl3 Hul ⊢
  all_goals (try wp_auto)
  all_goals
    have hbl1 : uint.nat s1.len = f1.length := models_lab.pbcodec.uintOfSint _ _ HBl1
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hbl3 : uint.nat s3.len = f5.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : watchCreateReqSize rc = EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 + rangeReqBoolSize f8 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Key`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize f1 : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `StartRevision`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `ProgressNotify`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hnv4⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `Filters`: the packed payload's length summed element by element, then its record's size
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv5 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
           | (isplitr
              · ipureintro; rfl
              iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
      | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at hbl3; word
         try wp_auto
         ihave HI : (∃ (j : Nat) (cv : w64) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "c" ∷ c_ptr ↦ cv ∗
             "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ ∗
             "%Hc" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z cv = ((wcrPack (f5.take j)).length : Nat)⌝ : IProp GF)
           $$ [i c e]
         · iexists 0, _, _
           iframe
           ipureintro
           have hz0 : (0 : Nat) ≤ f5.length := Nat.zero_le _
           have hz1 : watchCreateReqSize rc < 2 ^ 63 → sint.Z (W64 0) = ((wcrPack (f5.take 0)).length : Nat) := by
             intro _; simp [wcrPack]
           exact ⟨hz0, hz1⟩
         wp_for HI
         by_cases hj : j < f5.length
         · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
           obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
           simp only [decide_eq_true hc, ↓reduceIte]
           try simp only [_root_.decide_true, ↓reduceIte]
           wp_auto
           simp only [h0, hc, _root_.and_self, ↓reduceIte]
           obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
           wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 DFrac.discard x h0) as HB3'
           · isplitr
             · iexact HB3
             ipureintro; rw [hsj]; exact hx
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           wp_for_post
           iframe
           iexists (j + 1), _, x
           rw [hw]
           iframe
           ipureintro
           refine ⟨hj, ?_⟩
           intro hb
           have hpb : (wcrPack f5).length < 2 ^ 63 := by
             have h1 := watchCreateReq_pack_le rc
             have h2 : rc.filters = f5 := by rw [hrc]
             rw [h2] at h1
             exact Nat.lt_of_le_of_lt h1 hb
           exact watchCreateReq_packStep f5 j x hx cv (Hc hb) hpb
         · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
           have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
           have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
           simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
           have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
           try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
           have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
           subst hjl
           rw [List.take_length] at Hc
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb)))
    · first
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
           | (isplitr
              · ipureintro; rfl
              iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
      | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at hbl3; word
         try wp_auto
         ihave HI : (∃ (j : Nat) (cv : w64) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "c" ∷ c_ptr ↦ cv ∗
             "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ ∗
             "%Hc" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z cv = ((wcrPack (f5.take j)).length : Nat)⌝ : IProp GF)
           $$ [i c e]
         · iexists 0, _, _
           iframe
           ipureintro
           have hz0 : (0 : Nat) ≤ f5.length := Nat.zero_le _
           have hz1 : watchCreateReqSize rc < 2 ^ 63 → sint.Z (W64 0) = ((wcrPack (f5.take 0)).length : Nat) := by
             intro _; simp [wcrPack]
           exact ⟨hz0, hz1⟩
         wp_for HI
         by_cases hj : j < f5.length
         · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
           obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
           simp only [decide_eq_true hc, ↓reduceIte]
           try simp only [_root_.decide_true, ↓reduceIte]
           wp_auto
           simp only [h0, hc, _root_.and_self, ↓reduceIte]
           obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
           wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 DFrac.discard x h0) as HB3'
           · isplitr
             · iexact HB3
             ipureintro; rw [hsj]; exact hx
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           wp_for_post
           iframe
           iexists (j + 1), _, x
           rw [hw]
           iframe
           ipureintro
           refine ⟨hj, ?_⟩
           intro hb
           have hpb : (wcrPack f5).length < 2 ^ 63 := by
             have h1 := watchCreateReq_pack_le rc
             have h2 : rc.filters = f5 := by rw [hrc]
             rw [h2] at h1
             exact Nat.lt_of_le_of_lt h1 hb
           exact watchCreateReq_packStep f5 j x hx cv (Hc hb) hpb
         · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
           have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
           have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
           simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
           have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
           try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
           have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
           subst hjl
           rw [List.take_length] at Hc
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb)))
  -- `PrevKv`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv6" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv6 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 : Nat)⌝)
      with [n m] as ⟨%nv6, n, m, %Hnv6⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv7" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv7 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 : Nat)⌝)
      with [n m] as ⟨%nv7, n, m, %Hnv7⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Fragment`
  all_goals
    wp_join iprop(∃ nv8 : w64, "n" ∷ n_ptr ↦ nv8 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv8" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv8 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 + rangeReqBoolSize f8 : Nat)⌝)
      with [n m] as ⟨%nv8, n, m, %Hnv8⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : watchCreateReqSize rc < 2 ^ 63 → sint.Z M = watchCreateReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        watchCreateReq_sizeAdd nv8 _ _ (Hnv8 hb) (by rw [hS] at hb; omega), hS]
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
    imod pbCacheSt_store_set etcdserverpb.WatchCreateRequest l _ γ sc' o' _ _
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
      unfold watchCreateReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem WatchCreateRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    WatchCreateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold watchCreateReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold watchCreateReqOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%d3, HB3⟩, ⟨%du, HUs⟩, %Hvals⟩
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX3, hX4, hX6, hX7, hX8, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, f4, f5, f6, f7, f8, u⟩
  rcases sv with ⟨st, s1, s2, X3, X4, s3, X6, X7, X8, us, S⟩
  simp only at hX3 hX4 hX6 hX7 hX8 Huf Hsc HBl1 HBl2 HBl3 Hul hcached hrc ⊢
  subst X3 X4 X6 X7 X8 S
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
    · unfold watchCreateReqOwnAt watchCreateReqOwnV
      iexists (etcdserverpb.WatchCreateRequest.mk st s1 s2 _ _ s3 _ _ _ us _)
      isplitl [state Key RangeEnd StartRevision ProgressNotify Filters PrevKv WatchId Fragment unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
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
    have hbl3 : uint.nat s3.len = f5.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : watchCreateReqSize rc = EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 + rangeReqBoolSize f8 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Key`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Key" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Key"] ↦ s1 ∗
        "%Hnv1" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize f1 : Nat)⌝)
      with [n m Key] as ⟨%nv1, n, m, Key, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv0 s1.len f1 hbl1 (by intro h; subst h; simp at HBl1; word) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv0 _ (Hn0 hb) _ (by have h : f1 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "RangeEnd" ∷ l.[etcdserverpb.WatchCreateRequest, go!"RangeEnd"] ↦ s2 ∗
        "%Hnv2" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 : Nat)⌝)
      with [n m RangeEnd] as ⟨%nv2, n, m, RangeEnd, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBytes nv1 s2.len f2 hbl2 (by intro h; subst h; simp at HBl2; word) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv1 _ (Hnv1 hb) _ (by have h : f2 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `StartRevision`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "StartRevision" ∷ l.[etcdserverpb.WatchCreateRequest, go!"StartRevision"] ↦ f3 ∗
        "%Hnv3" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv3 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 : Nat)⌝)
      with [n m StartRevision] as ⟨%nv3, n, m, StartRevision, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv2 f3 (by assumption) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv2 _ (Hnv2 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `ProgressNotify`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "ProgressNotify" ∷ l.[etcdserverpb.WatchCreateRequest, go!"ProgressNotify"] ↦ f4 ∗
        "%Hnv4" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 : Nat)⌝)
      with [n m ProgressNotify] as ⟨%nv4, n, m, ProgressNotify, %Hnv4⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv3 _ rfl _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv3 _ (Hnv3 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `Filters`: the packed payload's length summed element by element, then its record's size
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "Filters" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Filters"] ↦ s3 ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗
        "%Hnv5" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv5 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) : Nat)⌝)
      with [n m Filters HB3] as ⟨%nv5, n, m, Filters, HB3, %Hnv5⟩
    · first
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
           | (isplitr
              · ipureintro; rfl
              iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
      | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at hbl3; word
         try wp_auto
         ihave HI : (∃ (j : Nat) (cv : w64) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "c" ∷ c_ptr ↦ cv ∗
             "e" ∷ e_ptr ↦ ev ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ ∗
             "%Hc" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z cv = ((wcrPack (f5.take j)).length : Nat)⌝ : IProp GF)
           $$ [i c e HB3]
         · iexists 0, _, _
           iframe
           ipureintro
           have hz0 : (0 : Nat) ≤ f5.length := Nat.zero_le _
           have hz1 : watchCreateReqSize rc < 2 ^ 63 → sint.Z (W64 0) = ((wcrPack (f5.take 0)).length : Nat) := by
             intro _; simp [wcrPack]
           exact ⟨hz0, hz1⟩
         wp_for HI
         by_cases hj : j < f5.length
         · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
           obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
           simp only [decide_eq_true hc, ↓reduceIte]
           try simp only [_root_.decide_true, ↓reduceIte]
           wp_auto
           simp only [h0, hc, _root_.and_self, ↓reduceIte]
           obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
           wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 d3 x h0) $$ [HB3] as HB3
           · iframe; ipureintro; rw [hsj]; exact hx
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           wp_for_post
           iframe
           iexists (j + 1), _, x
           rw [hw]
           iframe
           ipureintro
           refine ⟨hj, ?_⟩
           intro hb
           have hpb : (wcrPack f5).length < 2 ^ 63 := by
             have h1 := watchCreateReq_pack_le rc
             have h2 : rc.filters = f5 := by rw [hrc]
             rw [h2] at h1
             exact Nat.lt_of_le_of_lt h1 hb
           exact watchCreateReq_packStep f5 j x hx cv (Hc hb) hpb
         · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
           have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
           have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
           simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
           have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
           try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
           have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
           subst hjl
           rw [List.take_length] at Hc
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb)))
    · first
      | (try wp_auto
         first | wp_join_done | skip
         (first
           | (iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
           | (isplitr
              · ipureintro; rfl
              iexists _
              iframe
              ipureintro
              intro hb
              exact watchCreateReq_stepZ nv4 _ (Hnv4 hb) _ (by have h : f5 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
      | (have hf5 : f5 ≠ [] := by intro h; subst h; simp at hbl3; word
         try wp_auto
         ihave HI : (∃ (j : Nat) (cv : w64) (ev : w32), "i" ∷ i_ptr ↦ W64 j ∗ "c" ∷ c_ptr ↦ cv ∗
             "e" ∷ e_ptr ↦ ev ∗ "HB3" ∷ s3 ↦*{d3} f5 ∗ "%Hj" ∷ ⌜j ≤ f5.length⌝ ∗
             "%Hc" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z cv = ((wcrPack (f5.take j)).length : Nat)⌝ : IProp GF)
           $$ [i c e HB3]
         · iexists 0, _, _
           iframe
           ipureintro
           have hz0 : (0 : Nat) ≤ f5.length := Nat.zero_le _
           have hz1 : watchCreateReqSize rc < 2 ^ 63 → sint.Z (W64 0) = ((wcrPack (f5.take 0)).length : Nat) := by
             intro _; simp [wcrPack]
           exact ⟨hz0, hz1⟩
         wp_for HI
         by_cases hj : j < f5.length
         · have hjs : j < sint.nat s3.len := HBl3.1 ▸ hj
           obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len HBl3.2 hjs
           simp only [decide_eq_true hc, ↓reduceIte]
           try simp only [_root_.decide_true, ↓reduceIte]
           wp_auto
           simp only [h0, hc, _root_.and_self, ↓reduceIte]
           obtain ⟨x, hx⟩ : ∃ x, f5[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
           wp_apply (wp_load_slice_index (V := w32) s3 (sint.Z (W64 (j : Int))) f5 d3 x h0) $$ [HB3] as HB3
           · iframe; ipureintro; rw [hsj]; exact hx
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           wp_for_post
           iframe
           iexists (j + 1), _, x
           rw [hw]
           iframe
           ipureintro
           refine ⟨hj, ?_⟩
           intro hb
           have hpb : (wcrPack f5).length < 2 ^ 63 := by
             have h1 := watchCreateReq_pack_le rc
             have h2 : rc.filters = f5 := by rw [hrc]
             rw [h2] at h1
             exact Nat.lt_of_le_of_lt h1 hb
           exact watchCreateReq_packStep f5 j x hx cv (Hc hb) hpb
         · have hj1 : j ≤ sint.nat s3.len := HBl3.1 ▸ Hj
           have hj2 : ¬ j < sint.nat s3.len := HBl3.1 ▸ hj
           have hc := rangeIdx_end j s3.len HBl3.2 hj2 hj1
           simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
           have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
           try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
           have hjl : j = f5.length := Nat.le_antisymm Hj (Nat.not_lt.1 hj)
           subst hjl
           rw [List.take_length] at Hc
           try wp_auto
           wp_apply wp_SizeVarint
           try wp_auto
           first | wp_join_done | skip
           first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_packRec nv4 cv f5 (Hc hb) hf5 _ (Hnv4 hb) (wcr_bound9 hS hb)))
  -- `PrevKv`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "PrevKv" ∷ l.[etcdserverpb.WatchCreateRequest, go!"PrevKv"] ↦ f6 ∗
        "%Hnv6" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv6 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 : Nat)⌝)
      with [n m PrevKv] as ⟨%nv6, n, m, PrevKv, %Hnv6⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv5 _ rfl _ (Hnv5 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv5 _ (Hnv5 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "WatchId" ∷ l.[etcdserverpb.WatchCreateRequest, go!"WatchId"] ↦ f7 ∗
        "%Hnv7" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv7 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 : Nat)⌝)
      with [n m WatchId] as ⟨%nv7, n, m, WatchId, %Hnv7⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepVar nv6 f7 (by assumption) _ (Hnv6 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv6 _ (Hnv6 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize]))))
  -- `Fragment`
  all_goals
    wp_join iprop(∃ nv8 : w64, "n" ∷ n_ptr ↦ nv8 ∗ "m" ∷ m_ptr ↦ l ∗
        "Fragment" ∷ l.[etcdserverpb.WatchCreateRequest, go!"Fragment"] ↦ f8 ∗
        "%Hnv8" ∷ ⌜watchCreateReqSize rc < 2 ^ 63 → sint.Z nv8 = (0 + EtcdPb.lenSize f1 + EtcdPb.lenSize f2 + varSize f3 + rangeReqBoolSize f4 + EtcdPb.lenSize (wcrPack f5) + rangeReqBoolSize f6 + varSize f7 + rangeReqBoolSize f8 : Nat)⌝)
      with [n m Fragment] as ⟨%nv8, n, m, Fragment, %Hnv8⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepBool nv7 _ rfl _ (Hnv7 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact watchCreateReq_stepZ nv7 _ (Hnv7 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [rangeReqBoolSize]))))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : watchCreateReqSize rc < 2 ^ 63 → sint.Z M = watchCreateReqSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        watchCreateReq_sizeAdd nv8 _ _ (Hnv8 hb) (by rw [hS] at hb; omega), hS]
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
    · unfold watchCreateReqOwnAt watchCreateReqOwnV
      iexists (etcdserverpb.WatchCreateRequest.mk st s1 s2 _ _ s3 _ _ _ us _)
      isplitl [state Key RangeEnd StartRevision ProgressNotify Filters PrevKv WatchId Fragment unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
