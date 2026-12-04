/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserChangePasswordRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise the
strings' parts (`Name`, `Password`, `HashedPassword`: tag, length and bytes if non-empty) joined (`wp_join`, as `AuthenticateResponse`'s), then
the unknown fields' length: `authUserChangePasswordReqSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserChangePasswordRequest__PbModelSize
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
theorem authUserChangePasswordReq_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem authUserChangePasswordReq_nameX (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.name = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    authUserChangePasswordReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec
  have := authUserChangePasswordReq_strStep nv c.name 0 he hl (by rw [hn hb]; rfl) (by unfold authUserChangePasswordReqSize at hb; omega)
  simpa using this

theorem authUserChangePasswordReq_name0 (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.name = e) (he : e = [])
    (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

theorem authUserChangePasswordReq_lenPos (n : Nat) (hn : n < 2 ^ 63) (h : sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    ¬ n = 0 := by word

theorem authUserChangePasswordReq_len0 (n : Nat) (hn : n < 2 ^ 63) (h : ¬ sint.Z (W64 0) < sint.Z (W64 (n : Int))) :
    n = 0 := by word

theorem authUserChangePasswordReq_passX (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.password = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name : Nat)) :
    authUserChangePasswordReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat) := by
  intro hb; subst hec
  exact authUserChangePasswordReq_strStep nv c.password _ he hl (hn hb) (by unfold authUserChangePasswordReqSize at hb; omega)

theorem authUserChangePasswordReq_pass0 (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.password = e) (he : e = [])
    (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name : Nat)) :
    authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

theorem authUserChangePasswordReq_hashX (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.hashedPassword = e)
    (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat)) :
    authUserChangePasswordReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.lenSize c.hashedPassword : Nat) := by
  intro hb; subst hec
  exact authUserChangePasswordReq_strStep nv c.hashedPassword _ he hl (hn hb) (by unfold authUserChangePasswordReqSize at hb; omega)

theorem authUserChangePasswordReq_hash0 (c : AuthUserChangePasswordReqC) (nv : w64) (e : List w8) (hec : c.hashedPassword = e) (he : e = [])
    (hn : authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat)) :
    authUserChangePasswordReqSize c < 2 ^ 63 →
      sint.Z nv = (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.lenSize c.hashedPassword : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- The size after the strings and the unknown fields. -/
theorem authUserChangePasswordReq_end (c : AuthUserChangePasswordReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : authUserChangePasswordReqSize c < 2 ^ 63 →
      sint.Z nv = (EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.lenSize c.hashedPassword : Nat)) :
    authUserChangePasswordReqSize c < 2 ^ 63 → sint.Z (nv + L) = authUserChangePasswordReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by unfold authUserChangePasswordReqSize at hb; omega)]
  unfold authUserChangePasswordReqSize; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem AuthUserChangePasswordRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AuthUserChangePasswordRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := authUserChangePasswordReqRoC_cells l c $$ Hro
  iunfold authUserChangePasswordReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold authUserChangePasswordReqCells at Hc
  icases Hc with #Hf
  iunfold authUserChangePasswordReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold authUserChangePasswordReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.AuthUserChangePasswordRequest l c.uf (authUserChangePasswordReqSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.AuthUserChangePasswordRequest l c.uf γ sc o (authUserChangePasswordReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨e, w, x, u⟩
  all_goals simp only at Huf  Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.lenSize rc.name : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Password`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password : Nat)⌝)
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
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
  -- `HashedPassword`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv5 = (EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.lenSize rc.hashedPassword : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z M = authUserChangePasswordReqSize rc := by
      rw [hM]; exact authUserChangePasswordReq_end rc _ us.len hul' Hnv5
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
    imod pbCacheSt_store_set etcdserverpb.AuthUserChangePasswordRequest l _ γ sc' o' _ _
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
      unfold authUserChangePasswordReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem AuthUserChangePasswordRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    AuthUserChangePasswordRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold authUserChangePasswordReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold authUserChangePasswordReqOwnV at Hv
  icases Hv with ⟨⟨%du, HUs⟩, %Hvals⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX1, hX2, hX3, Huf⟩ := Hvals
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, w, x, u⟩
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
    · unfold authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
      iexists (etcdserverpb.AuthUserChangePasswordRequest.mk st _ _ _ us _)
      isplitl [state Name Password HashedPassword unknownFields sizeCache]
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
        "%Hn0" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "Name" ∷ l.[etcdserverpb.AuthUserChangePasswordRequest, go!"Name"] ↦ e ∗
        "%Hnv3" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.lenSize rc.name : Nat)⌝)
      with [n m Name] as ⟨%nv3, n, m, Name, %Hnv3⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserChangePasswordReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserChangePasswordReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Password`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "Password" ∷ l.[etcdserverpb.AuthUserChangePasswordRequest, go!"Password"] ↦ w ∗
        "%Hnv4" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password : Nat)⌝)
      with [n m Password] as ⟨%nv4, n, m, Password, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : w.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl1 (by assumption); exact authUserChangePasswordReq_passX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv3)
             | exact authUserChangePasswordReq_pass0 rc nv3 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl1 (by assumption))) Hnv3)
  -- `HashedPassword`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "HashedPassword" ∷ l.[etcdserverpb.AuthUserChangePasswordRequest, go!"HashedPassword"] ↦ x ∗
        "%Hnv5" ∷ ⌜authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z nv5 = (EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.lenSize rc.hashedPassword : Nat)⌝)
      with [n m HashedPassword] as ⟨%nv5, n, m, HashedPassword, %Hnv5⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : x.length ≠ 0 := authUserChangePasswordReq_lenPos _ Hsl2 (by assumption); exact authUserChangePasswordReq_hashX rc nv4 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv4)
             | exact authUserChangePasswordReq_hash0 rc nv4 _ (by subst hrc; rfl)
                 (List.eq_nil_of_length_eq_zero (authUserChangePasswordReq_len0 _ Hsl2 (by assumption))) Hnv4)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserChangePasswordReqSize rc < 2 ^ 63 → sint.Z M = authUserChangePasswordReqSize rc := by
      rw [hM]; exact authUserChangePasswordReq_end rc _ us.len hul' Hnv5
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
    · unfold authUserChangePasswordReqOwnAt authUserChangePasswordReqOwnV
      iexists (etcdserverpb.AuthUserChangePasswordRequest.mk st _ _ _ us _)
      isplitl [state Name Password HashedPassword unknownFields sizeCache]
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
