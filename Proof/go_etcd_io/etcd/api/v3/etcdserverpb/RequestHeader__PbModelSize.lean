/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestHeader__PbModelSize.lean`: cached, the size cache is
loaded (from `pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise
`ID`'s part (its tag and varint if non-zero), the string's (`Username`: tag, length and bytes if non-empty) and
`AuthRevision`'s (as `ID`'s) joined (`wp_join`, as `DowngradeRequest`'s), then the unknown fields' length:
`reqHeaderSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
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
theorem reqHeader_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

/-- A non-zero `uint64`'s part (its tag and varint). -/
theorem reqHeader_stepVar (nv x : w64) (hx : ¬ x = 0) (A : Nat) (hn : sint.Z nv = A) (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  word

theorem reqHeader_idX (c : ReqHeaderC) (nv : w64) (t : w64) (hec : c.id = t) (ht : ¬ t = 0)
    (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = 0) :
    reqHeaderSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat t) : Int)) = (varSize c.id : Nat) := by
  intro hb; subst hec
  have := reqHeader_stepVar nv c.id ht 0 (hn hb) (by unfold reqHeaderSize at hb; omega)
  simpa using this

theorem reqHeader_id0 (c : ReqHeaderC) (nv : w64) (t : w64) (hec : c.id = t) (ht : t = 0)
    (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = 0) :
    reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat) := by
  intro hb; subst hec; rw [hn hb, ht]
  unfold varSize; rw [if_pos rfl]; rfl

theorem reqHeader_arX (c : ReqHeaderC) (nv : w64) (t : w64) (hec : c.authRevision = t) (ht : ¬ t = 0)
    (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.username : Nat)) :
    reqHeaderSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat t) : Int)) =
        (varSize c.id + EtcdPb.lenSize c.username + varSize c.authRevision : Nat) := by
  intro hb; subst hec
  exact reqHeader_stepVar nv c.authRevision ht _ (hn hb) (by unfold reqHeaderSize at hb; omega)

theorem reqHeader_ar0 (c : ReqHeaderC) (nv : w64) (t : w64) (hec : c.authRevision = t) (ht : t = 0)
    (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.username : Nat)) :
    reqHeaderSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + EtcdPb.lenSize c.username + varSize c.authRevision : Nat) := by
  intro hb; subst hec
  have h0 : varSize c.authRevision = 0 := by unfold varSize; rw [if_pos ht]
  rw [hn hb, h0]; rfl

theorem reqHeader_lenPos (n : Nat) (hn : n < 2 ^ 63) (h : sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    ¬ n = 0 := by word

theorem reqHeader_len0 (n : Nat) (hn : n < 2 ^ 63) (h : ¬ sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    n = 0 := by word

theorem reqHeader_passX (c : ReqHeaderC) (nv : w64) (e : List w8) (hec : c.username = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat)) :
    reqHeaderSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (varSize c.id + EtcdPb.lenSize c.username : Nat) := by
  intro hb; subst hec
  exact reqHeader_strStep nv c.username _ he hl (hn hb) (by unfold reqHeaderSize at hb; omega)

theorem reqHeader_pass0 (c : ReqHeaderC) (nv : w64) (e : List w8) (hec : c.username = e) (he : e = [])
    (hn : reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat)) :
    reqHeaderSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.username : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- The size after the strings and the unknown fields. -/
theorem reqHeader_end (c : ReqHeaderC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : reqHeaderSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + EtcdPb.lenSize c.username + varSize c.authRevision : Nat)) :
    reqHeaderSize c < 2 ^ 63 → sint.Z (nv + L) = reqHeaderSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by unfold reqHeaderSize at hb; omega)]
  unfold reqHeaderSize; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem RequestHeader.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    RequestHeader.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := reqHeaderRoC_cells l c $$ Hro
  iunfold reqHeaderRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold reqHeaderCells at Hc
  icases Hc with #Hf
  iunfold reqHeaderFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold reqHeaderFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.RequestHeader l c.uf (reqHeaderSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.RequestHeader l c.uf γ sc o (reqHeaderSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨e, w, a, u⟩
  all_goals simp only at Huf  Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv3 = (varSize rc.id : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
  -- `Username`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv4 = (varSize rc.id + EtcdPb.lenSize rc.username : Nat)⌝)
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
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
  -- `AuthRevision`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv5 = (varSize rc.id + EtcdPb.lenSize rc.username + varSize rc.authRevision : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : reqHeaderSize rc < 2 ^ 63 → sint.Z M = reqHeaderSize rc := by
      rw [hM]; exact reqHeader_end rc _ us.len hul' Hnv5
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
    imod pbCacheSt_store_set etcdserverpb.RequestHeader l _ γ sc' o' _ _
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
      unfold reqHeaderFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem RequestHeader.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    RequestHeader.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold reqHeaderOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold reqHeaderOwnV at Hv
  icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, w, a, u⟩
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
    · unfold reqHeaderOwnAt reqHeaderOwnV
      iexists (etcdserverpb.RequestHeader.mk st _ _ _ us _)
      isplitl [state ID Username AuthRevision unknownFields sizeCache]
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
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "ID" ∷ l.[etcdserverpb.RequestHeader, go!"ID"] ↦ e ∗
        "%Hnv3" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv3 = (varSize rc.id : Nat)⌝)
      with [n m ID] as ⟨%nv3, n, m, ID, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_idX rc nv0 _ (by subst hrc; rfl) (by assumption) Hn0)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_id0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hn0)))
  -- `Username`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "Username" ∷ l.[etcdserverpb.RequestHeader, go!"Username"] ↦ w ∗
        "%Hnv4" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv4 = (varSize rc.id + EtcdPb.lenSize rc.username : Nat)⌝)
      with [n m Username] as ⟨%nv4, n, m, Username, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := reqHeader_lenPos _ Hsl1 (by assumption); exact reqHeader_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact reqHeader_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (reqHeader_len0 _ Hsl1 (by assumption))) Hnv3)
  -- `AuthRevision`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "AuthRevision" ∷ l.[etcdserverpb.RequestHeader, go!"AuthRevision"] ↦ a ∗
        "%Hnv5" ∷ ⌜reqHeaderSize rc < 2 ^ 63 → sint.Z nv5 = (varSize rc.id + EtcdPb.lenSize rc.username + varSize rc.authRevision : Nat)⌝)
      with [n m AuthRevision] as ⟨%nv5, n, m, AuthRevision, %Hnv5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_arX rc nv4 _ (by subst hrc; rfl) (by assumption) Hnv4)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                ipureintro
                exact reqHeader_ar0 rc nv4 _ (by subst hrc; rfl) (by first | rfl | assumption | simp_all) Hnv4)))
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : reqHeaderSize rc < 2 ^ 63 → sint.Z M = reqHeaderSize rc := by
      rw [hM]; exact reqHeader_end rc _ us.len hul' Hnv5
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
    · unfold reqHeaderOwnAt reqHeaderOwnV
      iexists (etcdserverpb.RequestHeader.mk st _ _ _ us _)
      isplitl [state ID Username AuthRevision unknownFields sizeCache]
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
