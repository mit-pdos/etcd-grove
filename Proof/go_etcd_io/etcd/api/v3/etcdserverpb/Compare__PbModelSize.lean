/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
then the unknown fields' length: `cmpSize`; the cache is stored. Each field's `if` is joined (`wp_join`,
as `raftpb.Message`'s) into the running sum claimed under the size bound, so the code after it is proved
once; each join case closes its sum by a step lemma guarded by a cheap check of the branch (an unguarded
mismatched lemma sends the unifier into `w64` arithmetic). The oneof's `switch` is joined too: its cases
are the member set (`cmpTUAt`), each through the type switch's assertions (`cmpTy_*`: the member types
differ) to the member's size, `cmpTUSize`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelSize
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

theorem cmp_stepZ (nv : w64) (A : Nat) (hn : sint.Z nv = A) (P : Nat) (hp : P = 0) :
    sint.Z nv = (A + P : Nat) := by
  subst hp; simpa using hn

theorem cmp_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem cmp_stepBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize d < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize d : Nat) := by
  have hls : EtcdPb.lenSize d = 1 + varintSize d.length + d.length := by unfold EtcdPb.lenSize; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem cmp_stepBytes64 (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (hd : ¬ d = []) (A : Nat)
    (hn : sint.Z nv = A) (hb : A + cmpLenSize64 d < 2 ^ 63) :
    sint.Z (nv + W64 2 + W64 (varintSize (uint.nat L) : Int) + L) = (A + cmpLenSize64 d : Nat) := by
  have hls : cmpLenSize64 d = 2 + varintSize d.length + d.length := by unfold cmpLenSize64; rw [if_neg hd]
  rw [hls] at hb ⊢
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem cmp_stepTUVar (nv x : w64) (A P : Nat) (hP : P = 1 + varintSize (uint.nat x)) (hn : sint.Z nv = A)
    (hb : A + P < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + P : Nat) := by
  subst hP
  word

theorem cmp_stepTUBytes (nv L : w64) (d : List w8) (hL : uint.nat L = d.length) (A P : Nat)
    (hP : P = 1 + varintSize d.length + d.length) (hn : sint.Z nv = A) (hb : A + P < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + P : Nat) := by
  subst hP
  rw [hL]
  have hL' : L = W64 (d.length : Int) := by
    apply BitVec.eq_of_toNat_eq; simp only [W64]; rw [← hL]; simp
  subst hL'
  word

theorem cmp_sizeAdd (nv : w64) (A L : Nat) (hn : sint.Z nv = A) (hb : A + L < 2 ^ 63) :
    sint.Z (nv + W64 (L : Int)) = A + L := by word

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Compare.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Compare.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := cmpRoC_cells l c $$ Hro
  iunfold cmpRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold cmpCells at Hc
  icases Hc with ⟨%s3, %s4, %iv, #Hf, #HB3, #HB4, #HT⟩
  iunfold cmpFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5⟩
  iunfold cmpFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.Compare l c.uf (cmpSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %HBl4 := ownSlice_len _ _ _ $$ HB4
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.Compare l c.uf γ sc o (cmpSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨f1, f2, f3, f4, f5, u⟩
  all_goals simp only at Huf HBl3 HBl4 Hul ⊢
  all_goals (try wp_auto)
  all_goals
    have hbl3 : uint.nat s3.len = f3.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hbl4 : uint.nat s4.len = f4.length := models_lab.pbcodec.uintOfSint _ _ HBl4
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : cmpSize rc = varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 + cmpTUSize f5 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Result`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
  -- `Target`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
  -- `Key`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv4 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hnv4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `TargetUnion`: the type switch, one case per member set
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv5 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 + cmpTUSize f5 : Nat)⌝) at next
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    rcases f5 with _ | (v | v | v | bs | v)
    · iunfold cmpTUAt at HT
      icases HT with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepZ nv4 _ (Hnv4 hb) _ rfl
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, #HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, #HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, #HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %sv, %hiv, #HV, #HVB⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      ihave %HVl := ownSlice_len _ _ _ $$ HVB
      have hvl : uint.nat sv.len = bs.length := models_lab.pbcodec.uintOfSint _ _ HVl
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepTUBytes nv4 sv.len bs hvl _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, #HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : cmpSize rc < 2 ^ 63 → sint.Z M = cmpSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        cmp_sizeAdd nv5 _ _ (Hnv5 hb) (by rw [hS] at hb; omega), hS]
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
    imod pbCacheSt_store_set etcdserverpb.Compare l _ γ sc' o' _ _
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
      unfold cmpFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem Compare.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Compare.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold cmpOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold cmpOwnV at Hv
  icases Hv with ⟨⟨%d3, HB3⟩, ⟨%d4, HB4⟩, ⟨%du, HUs⟩, ⟨%dt, %db, HT⟩, %Hvals⟩
  ihave %HBl3 := ownSlice_len _ _ _ $$ HB3
  ihave %HBl4 := ownSlice_len _ _ _ $$ HB4
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, hX2, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, f4, f5, u⟩
  rcases sv with ⟨st, X1, X2, s3, iv, s4, us, S⟩
  simp only at hX1 hX2 Huf Hsc HBl3 HBl4 Hul hcached hrc ⊢
  subst X1 X2 S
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
    · unfold cmpOwnAt cmpOwnV
      iexists (etcdserverpb.Compare.mk st _ _ s3 iv s4 us _)
      isplitl [state Result Target Key TargetUnion RangeEnd unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HB4]
        · iexists d4; iexact HB4
        isplitl [HUs]
        · iexists du; iexact HUs
        isplitl [HT]
        · iexists dt, db; iexact HT
        ipureintro; exact ⟨rfl, rfl, Huf⟩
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
    have hbl3 : uint.nat s3.len = f3.length := models_lab.pbcodec.uintOfSint _ _ HBl3
    have hbl4 : uint.nat s4.len = f4.length := models_lab.pbcodec.uintOfSint _ _ HBl4
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hS : cmpSize rc = varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 + cmpTUSize f5 + u.length := by subst hrc; rfl
  -- the running sum, field by field (`wp_join`: the code after each field's `if` proved once)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "%Hn0" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Result`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Result" ∷ l.[etcdserverpb.Compare, go!"Result"] ↦ f1 ∗
        "%Hnv1" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize (W64 (sint.Z f1)) : Nat)⌝)
      with [n m Result] as ⟨%nv1, n, m, Result, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv0 (W64 (sint.Z f1)) (fun h => (show ¬ f1 = 0 by assumption) ((cmp_sext_eq_zero f1).1 h)) _ (Hn0 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv0 _ (Hn0 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
  -- `Target`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Target" ∷ l.[etcdserverpb.Compare, go!"Target"] ↦ f2 ∗
        "%Hnv2" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) : Nat)⌝)
      with [n m Target] as ⟨%nv2, n, m, Target, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepVar nv1 (W64 (sint.Z f2)) (fun h => (show ¬ f2 = 0 by assumption) ((cmp_sext_eq_zero f2).1 h)) _ (Hnv1 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv1 _ (Hnv1 hb) _ (by first | rfl | (subst_vars; rfl) | simp_all [varSize, cmp_sext_eq_zero]))))
  -- `Key`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Key" ∷ l.[etcdserverpb.Compare, go!"Key"] ↦ s3 ∗
        "%Hnv3" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 : Nat)⌝)
      with [n m Key] as ⟨%nv3, n, m, Key, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes nv2 s3.len f3 hbl3 (by intro h; subst h; simp at HBl3; word) _ (Hnv2 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv2 _ (Hnv2 hb) _ (by have h : f3 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "RangeEnd" ∷ l.[etcdserverpb.Compare, go!"RangeEnd"] ↦ s4 ∗
        "%Hnv4" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv4 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 : Nat)⌝)
      with [n m RangeEnd] as ⟨%nv4, n, m, RangeEnd, %Hnv4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepBytes64 nv3 s4.len f4 hbl4 (by intro h; subst h; simp at HBl4; word) _ (Hnv3 hb) (by rw [hS] at hb; omega))))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                intro hb
                exact cmp_stepZ nv3 _ (Hnv3 hb) _ (by have h : f4 = [] := List.eq_nil_of_length_eq_zero (by word); subst h; rfl))))
  -- `TargetUnion`: the type switch, one case per member set
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "TargetUnion" ∷ l.[etcdserverpb.Compare, go!"TargetUnion"] ↦ iv ∗ "HT" ∷ cmpTUAt iv dt db f5 ∗
        "%Hnv5" ∷ ⌜cmpSize rc < 2 ^ 63 → sint.Z nv5 = (0 + varSize (W64 (sint.Z f1)) + varSize (W64 (sint.Z f2)) + EtcdPb.lenSize f3 + cmpLenSize64 f4 + cmpTUSize f5 : Nat)⌝) at next
      with [n m TargetUnion HT] as ⟨%nv5, n, m, TargetUnion, HT, %Hnv5⟩
    rcases f5 with _ | (v | v | v | bs | v)
    · iunfold cmpTUAt at HT
      icases HT with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitr
      · iunfold cmpTUAt; ipureintro; rfl
      ipureintro
      intro hb
      exact cmp_stepZ nv4 _ (Hnv4 hb) _ rfl
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitl [HV]
      · iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitl [HV]
      · iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitl [HV]
      · iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %sv, %hiv, HV, HVB⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      ihave %HVl := ownSlice_len _ _ _ $$ HVB
      have hvl : uint.nat sv.len = bs.length := models_lab.pbcodec.uintOfSint _ _ HVl
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitl [HV HVB]
      · iunfold cmpTUAt; iexists p, sv; iframe; ipureintro; exact ⟨rfl, hp⟩
      ipureintro
      intro hb
      exact cmp_stepTUBytes nv4 sv.len bs hvl _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
    · iunfold cmpTUAt at HT
      icases HT with ⟨%p, %hiv, HV⟩
      rcases hiv with ⟨hiv, hp⟩
      subst hiv
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      isplitl [HV]
      · iunfold cmpTUAt; iexists p; iframe; ipureintro; exact ⟨rfl, hp⟩
      ipureintro
      intro hb
      exact cmp_stepTUVar nv4 v _ _ rfl (Hnv4 hb) (by rw [hS] at hb; omega)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : cmpSize rc < 2 ^ 63 → sint.Z M = cmpSize rc := by
      intro hb
      rw [hM, models_lab.pbcodec.w64OfNat us.len u.length hul,
        cmp_sizeAdd nv5 _ _ (Hnv5 hb) (by rw [hS] at hb; omega), hS]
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
    · unfold cmpOwnAt cmpOwnV
      iexists (etcdserverpb.Compare.mk st _ _ s3 iv s4 us _)
      isplitl [state Result Target Key TargetUnion RangeEnd unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB3]
        · iexists d3; iexact HB3
        isplitl [HB4]
        · iexists d4; iexact HB4
        isplitl [HUs]
        · iexists du; iexact HUs
        isplitl [HT]
        · iexists dt, db; iexact HT
        ipureintro; exact ⟨rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
