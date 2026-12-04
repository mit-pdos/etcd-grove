/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DowngradeInfo__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise the
bool's part (`Enabled`: its tag and the varint of `1` if set, as `AuthStatusResponse`'s) and the string's
(`TargetVersion`: tag, length and bytes if non-empty) joined (`wp_join`, as `AuthenticateRequest`'s), then
the unknown fields' length: `downgradeInfoSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- A non-empty string's part (its tag, length and bytes). -/
theorem downgradeInfo_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

/-- `Enabled`'s part: set (its tag and the one-byte varint of `1`). -/
theorem downgradeInfo_enX (c : DowngradeInfoC) (nv : w64) (hm : c.enabled = true)
    (hn : downgradeInfoSize c < 2 ^ 63 → sint.Z nv = 0) :
    downgradeInfoSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) =
      ((if c.enabled then 2 else 0) : Nat) := by
  intro hb
  have h0 := hn hb
  have h1 : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  unfold downgradeInfoSize at hb
  simp only [hm, ↓reduceIte] at hb ⊢
  rw [h1]; word

/-- `Enabled`'s part: unset. -/
theorem downgradeInfo_en0 (c : DowngradeInfoC) (nv : w64) (hm : c.enabled = false)
    (hn : downgradeInfoSize c < 2 ^ 63 → sint.Z nv = 0) :
    downgradeInfoSize c < 2 ^ 63 → sint.Z nv = ((if c.enabled then 2 else 0) : Nat) := by
  intro hb; rw [hn hb, hm]; simp

theorem downgradeInfo_lenPos (n : Nat) (hn : n < 2 ^ 63) (h : sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    ¬ n = 0 := by word

theorem downgradeInfo_len0 (n : Nat) (hn : n < 2 ^ 63) (h : ¬ sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    n = 0 := by word

theorem downgradeInfo_passX (c : DowngradeInfoC) (nv : w64) (e : List w8) (hec : c.targetVersion = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : downgradeInfoSize c < 2 ^ 63 → sint.Z nv = ((if c.enabled then 2 else 0) : Nat)) :
    downgradeInfoSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      ((if c.enabled then 2 else 0) + EtcdPb.lenSize c.targetVersion : Nat) := by
  intro hb; subst hec
  exact downgradeInfo_strStep nv c.targetVersion _ he hl (hn hb) (by unfold downgradeInfoSize at hb; omega)

theorem downgradeInfo_pass0 (c : DowngradeInfoC) (nv : w64) (e : List w8) (hec : c.targetVersion = e) (he : e = [])
    (hn : downgradeInfoSize c < 2 ^ 63 → sint.Z nv = ((if c.enabled then 2 else 0) : Nat)) :
    downgradeInfoSize c < 2 ^ 63 → sint.Z nv = ((if c.enabled then 2 else 0) + EtcdPb.lenSize c.targetVersion : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- The size after the strings and the unknown fields. -/
theorem downgradeInfo_end (c : DowngradeInfoC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : downgradeInfoSize c < 2 ^ 63 → sint.Z nv = ((if c.enabled then 2 else 0) + EtcdPb.lenSize c.targetVersion : Nat)) :
    downgradeInfoSize c < 2 ^ 63 → sint.Z (nv + L) = downgradeInfoSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by unfold downgradeInfoSize at hb; omega)]
  unfold downgradeInfoSize; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem DowngradeInfo.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := downgradeInfoRoC_cells l c $$ Hro
  iunfold downgradeInfoRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold downgradeInfoCells at Hc
  icases Hc with #Hf
  iunfold downgradeInfoFields at Hf
  icases Hf with ⟨#HF1, #HF2⟩
  iunfold downgradeInfoFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.DowngradeInfo l c.uf (downgradeInfoSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.DowngradeInfo l c.uf γ sc o (downgradeInfoSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨e, w, u⟩
  all_goals simp only at Huf  Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Enabled`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv3 = ((if rc.enabled then 2 else 0) : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
  -- `TargetVersion`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv4 = ((if rc.enabled then 2 else 0) + EtcdPb.lenSize rc.targetVersion : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : downgradeInfoSize rc < 2 ^ 63 → sint.Z M = downgradeInfoSize rc := by
      rw [hM]; exact downgradeInfo_end rc _ us.len hul' Hnv4
    subst hrc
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
    imod pbCacheSt_store_set etcdserverpb.DowngradeInfo l _ γ sc' o' _ _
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
      unfold downgradeInfoFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem DowngradeInfo.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    DowngradeInfo.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold downgradeInfoOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold downgradeInfoOwnV at Hv
  icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, hX2, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, w, u⟩
  rcases sv with ⟨st, X1, X2, us, S⟩
  simp only at hX1 hX2 Huf Hsc  Hul hcached hrc ⊢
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
    · unfold downgradeInfoOwnAt downgradeInfoOwnV
      iexists (etcdserverpb.DowngradeInfo.mk st _ _ us _)
      isplitl [state Enabled TargetVersion unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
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
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Enabled`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Enabled" ∷ l.[etcdserverpb.DowngradeInfo, go!"Enabled"] ↦ e ∗
        "%Hnv3" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv3 = ((if rc.enabled then 2 else 0) : Nat)⌝)
      with [n m Enabled] as ⟨%nv3, n, m, Enabled, %Hnv3⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.enabled = true := (by subst hrc; first | rfl | assumption)
                exact downgradeInfo_enX rc nv0 _g Hn0)
             | (have _g : rc.enabled = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact downgradeInfo_en0 rc nv0 _g Hn0))
  -- `TargetVersion`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "TargetVersion" ∷ l.[etcdserverpb.DowngradeInfo, go!"TargetVersion"] ↦ w ∗
        "%Hnv4" ∷ ⌜downgradeInfoSize rc < 2 ^ 63 → sint.Z nv4 = ((if rc.enabled then 2 else 0) + EtcdPb.lenSize rc.targetVersion : Nat)⌝)
      with [n m TargetVersion] as ⟨%nv4, n, m, TargetVersion, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := downgradeInfo_lenPos _ Hsl1 (by assumption); exact downgradeInfo_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact downgradeInfo_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (downgradeInfo_len0 _ Hsl1 (by assumption))) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : downgradeInfoSize rc < 2 ^ 63 → sint.Z M = downgradeInfoSize rc := by
      rw [hM]; exact downgradeInfo_end rc _ us.len hul' Hnv4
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
    · unfold downgradeInfoOwnAt downgradeInfoOwnV
      iexists (etcdserverpb.DowngradeInfo.mk st _ _ us _)
      isplitl [state Enabled TargetVersion unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
