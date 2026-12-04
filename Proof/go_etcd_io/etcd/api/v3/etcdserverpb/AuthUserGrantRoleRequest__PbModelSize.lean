/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserGrantRoleRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise the
strings' parts (`User`, `Role`: tag, length and bytes if non-empty) joined (`wp_join`, as `AuthenticateResponse`'s), then
the unknown fields' length: `authUserGrantRoleReqSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleRequest__PbModelSize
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
theorem authUserGrantRoleReq_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem authUserGrantRoleReq_nameX (c : AuthUserGrantRoleReqC) (nv : w64) (e : List w8) (hec : c.user = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    authUserGrantRoleReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.user : Nat) := by
  intro hb; subst hec
  have := authUserGrantRoleReq_strStep nv c.user 0 he hl (by rw [hn hb]; rfl) (by unfold authUserGrantRoleReqSize at hb; omega)
  simpa using this

theorem authUserGrantRoleReq_name0 (c : AuthUserGrantRoleReqC) (nv : w64) (e : List w8) (hec : c.user = e) (he : e = [])
    (hn : authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.user : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

theorem authUserGrantRoleReq_lenPos (n : Nat) (hn : n < 2 ^ 63) (h : sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    ¬ n = 0 := by word

theorem authUserGrantRoleReq_len0 (n : Nat) (hn : n < 2 ^ 63) (h : ¬ sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    n = 0 := by word

theorem authUserGrantRoleReq_passX (c : AuthUserGrantRoleReqC) (nv : w64) (e : List w8) (hec : c.role = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.user : Nat)) :
    authUserGrantRoleReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.user + EtcdPb.lenSize c.role : Nat) := by
  intro hb; subst hec
  exact authUserGrantRoleReq_strStep nv c.role _ he hl (hn hb) (by unfold authUserGrantRoleReqSize at hb; omega)

theorem authUserGrantRoleReq_pass0 (c : AuthUserGrantRoleReqC) (nv : w64) (e : List w8) (hec : c.role = e) (he : e = [])
    (hn : authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.user : Nat)) :
    authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.user + EtcdPb.lenSize c.role : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- The size after the strings and the unknown fields. -/
theorem authUserGrantRoleReq_end (c : AuthUserGrantRoleReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.user + EtcdPb.lenSize c.role : Nat)) :
    authUserGrantRoleReqSize c < 2 ^ 63 → sint.Z (nv + L) = authUserGrantRoleReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by unfold authUserGrantRoleReqSize at hb; omega)]
  unfold authUserGrantRoleReqSize; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem AuthUserGrantRoleRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AuthUserGrantRoleRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := authUserGrantRoleReqRoC_cells l c $$ Hro
  iunfold authUserGrantRoleReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold authUserGrantRoleReqCells at Hc
  icases Hc with #Hf
  iunfold authUserGrantRoleReqFields at Hf
  icases Hf with ⟨#HF1, #HF2⟩
  iunfold authUserGrantRoleReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.AuthUserGrantRoleRequest l c.uf (authUserGrantRoleReqSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.AuthUserGrantRoleRequest l c.uf γ sc o (authUserGrantRoleReqSize c) fr $$ Ho Hset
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
        "%Hn0" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `User`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.lenSize rc.user : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Role`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.lenSize rc.user + EtcdPb.lenSize rc.role : Nat)⌝)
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
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z M = authUserGrantRoleReqSize rc := by
      rw [hM]; exact authUserGrantRoleReq_end rc _ us.len hul' Hnv4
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
    imod pbCacheSt_store_set etcdserverpb.AuthUserGrantRoleRequest l _ γ sc' o' _ _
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
      unfold authUserGrantRoleReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem AuthUserGrantRoleRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AuthUserGrantRoleRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold authUserGrantRoleReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold authUserGrantRoleReqOwnV at Hv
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
    · unfold authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV
      iexists (etcdserverpb.AuthUserGrantRoleRequest.mk st _ _ us _)
      isplitl [state User Role unknownFields sizeCache]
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
        "%Hn0" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `User`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "User" ∷ l.[etcdserverpb.AuthUserGrantRoleRequest, go!"User"] ↦ e ∗
        "%Hnv3" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.lenSize rc.user : Nat)⌝)
      with [n m User] as ⟨%nv3, n, m, User, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserGrantRoleReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserGrantRoleReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Role`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "Role" ∷ l.[etcdserverpb.AuthUserGrantRoleRequest, go!"Role"] ↦ w ∗
        "%Hnv4" ∷ ⌜authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.lenSize rc.user + EtcdPb.lenSize rc.role : Nat)⌝)
      with [n m Role] as ⟨%nv4, n, m, Role, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserGrantRoleReq_lenPos _ Hsl1 (by assumption); exact authUserGrantRoleReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserGrantRoleReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserGrantRoleReq_len0 _ Hsl1 (by assumption))) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserGrantRoleReqSize rc < 2 ^ 63 → sint.Z M = authUserGrantRoleReqSize rc := by
      rw [hM]; exact authUserGrantRoleReq_end rc _ us.len hul' Hnv4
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
    · unfold authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV
      iexists (etcdserverpb.AuthUserGrantRoleRequest.mk st _ _ us _)
      isplitl [state User Role unknownFields sizeCache]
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
