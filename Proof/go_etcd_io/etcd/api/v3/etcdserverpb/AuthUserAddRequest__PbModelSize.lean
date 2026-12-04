/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelSize.lean`: as
`LeaseGrantResponse`'s, each string's part (`Name`, `Password`, `HashedPassword`: tag, length and bytes if
non-empty) joined (`wp_join`) into the running sum claimed under the size bound, and `Options`'s size by its own
`PbModelSize(cached)` (under its witness, the parent's, when cached) between them, in field order; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance authUserAddReq_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem authUserAddReqFresh_split (l : Loc) (c : AuthUserAddReqC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.AuthUserAddRequest, go!"Options"] ↦□ ph : IProp GF) -∗
      (if fr then authUserAddReqFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.AuthUserAddRequest l c.uf (authUserAddReqSize c) else True) ∗
      (if fr then authUserAddReqSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold authUserAddReqFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem authUserAddReqSubFresh_uao (ph : Loc) (h : UserAddOptsC) (n w e u : List w8) (fr : Bool) :
    (if fr then authUserAddReqSubFresh (GF := GF) ph ⟨n, w, some h, e, u⟩ else True) ⊢
      (if fr then userAddOptsFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold authUserAddReqSubFresh; iintro H; iexact H

theorem authUserAddReqSubFresh_uao' (ph : Loc) (h : UserAddOptsC) (n w e u : List w8) :
    authUserAddReqSubFresh (GF := GF) ph ⟨n, w, some h, e, u⟩ ⊢ userAddOptsFresh ph h := by
  unfold authUserAddReqSubFresh; iintro H; iexact H

theorem authUserAddReqSize_eq (c : AuthUserAddReqC) :
    authUserAddReqSize c = 0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) + EtcdPb.lenSize c.hashedPassword + c.uf.length := by
  simp only [authUserAddReqSize]; omega

theorem authUserAddReq_uaoBound (c : AuthUserAddReqC) (h : UserAddOptsC) (hh : c.options = some h)
    (hb : authUserAddReqSize c < 2 ^ 63) : userAddOptsSize h < 2 ^ 63 := by
  have hs := authUserAddReqSize_eq c
  simp only [hh, EtcdPb.optLenSize, Option.map_some] at hs
  omega

theorem authUserAddReq_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem authUserAddReq_str0 (nv : w64) (e : List w8) (A : Nat) (he : e = []) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.lenSize e : Nat) := by
  rw [hn]; simp [EtcdPb.lenSize, he]

/-- A string's part joined into the running sum, set or empty. -/
theorem authUserAddReq_strX (c : AuthUserAddReqC) (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hb' : authUserAddReqSize c < 2 ^ 63 → A + EtcdPb.lenSize e < 2 ^ 63)
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (A : Nat)) :
    authUserAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  intro hb
  exact authUserAddReq_strStep nv e A he hl (hn hb) (hb' hb)

theorem authUserAddReq_str0' (c : AuthUserAddReqC) (nv : w64) (e : List w8) (A : Nat) (he : e = [])
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (A : Nat)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (A + EtcdPb.lenSize e : Nat) := by
  intro hb; exact authUserAddReq_str0 nv e A he (hn hb)

theorem authUserAddReq_nameX (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.name = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)) :
    authUserAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (0 + EtcdPb.lenSize c.name : Nat) := by
  subst hec
  exact authUserAddReq_strX c nv c.name 0 he hl (fun hb => by have hs := authUserAddReqSize_eq c; omega) hn

theorem authUserAddReq_name0 (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.name = e) (he : e = [])
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name : Nat) := by
  subst hec; exact authUserAddReq_str0' c nv c.name 0 he hn

theorem authUserAddReq_pwX (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.password = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name : Nat)) :
    authUserAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat) := by
  subst hec
  exact authUserAddReq_strX c nv c.password _ he hl (fun hb => by have hs := authUserAddReqSize_eq c; omega) hn

theorem authUserAddReq_pw0 (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.password = e) (he : e = [])
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name : Nat)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat) := by
  subst hec; exact authUserAddReq_str0' c nv c.password _ he hn

theorem authUserAddReq_optsNone (c : AuthUserAddReqC) (hh : c.options = none) (nv : w64)
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) : Nat) := by
  intro hb; rw [hn hb, hh]; simp [EtcdPb.optLenSize]

theorem authUserAddReq_optsSome (c : AuthUserAddReqC) (h : UserAddOptsC) (hh : c.options = some h) (nv k1 : w64)
    (hk1 : authUserAddReqSize c < 2 ^ 63 → sint.Z k1 = userAddOptsSize h)
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat)) :
    authUserAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) : Nat) := by
  intro hb
  have hs := authUserAddReqSize_eq c
  simp only [hh, EtcdPb.optLenSize, Option.map_some] at hs ⊢
  rw [sizeStep nv k1 _ (userAddOptsSize h) (hn hb) (hk1 hb) (by omega)]
  push_cast; omega

theorem authUserAddReq_hpX (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.hashedPassword = e)
    (he : ¬ e = []) (hl : e.length < 2 ^ 63) (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) : Nat)) :
    authUserAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) + EtcdPb.lenSize c.hashedPassword : Nat) := by
  subst hec
  exact authUserAddReq_strX c nv c.hashedPassword _ he hl (fun hb => by have hs := authUserAddReqSize_eq c; omega) hn

theorem authUserAddReq_hp0 (c : AuthUserAddReqC) (nv : w64) (e : List w8) (hec : c.hashedPassword = e)
    (he : e = []) (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) : Nat)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) + EtcdPb.lenSize c.hashedPassword : Nat) := by
  subst hec; exact authUserAddReq_str0' c nv c.hashedPassword _ he hn

/-- The size after the strings and the sub-message, and the unknown fields. -/
theorem authUserAddReq_end (c : AuthUserAddReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : authUserAddReqSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + EtcdPb.optLenSize (c.options.map userAddOptsSize) + EtcdPb.lenSize c.hashedPassword : Nat)) :
    authUserAddReqSize c < 2 ^ 63 → sint.Z (nv + L) = authUserAddReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := authUserAddReqSize_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := authUserAddReqRoC_cells l c $$ Hro
  iunfold authUserAddReqRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold authUserAddReqSubs at Hsubs
  icases Hsubs with ⟨%ph, #HN, #HW, #HH, #HE, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := authUserAddReqFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.AuthUserAddRequest l c.uf (authUserAddReqSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.AuthUserAddRequest l c.uf γ sc o (authUserAddReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨nm, pw, _ | h, e, u⟩
  all_goals simp only [optUao] at Huf Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize rc.name : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Password`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
  -- `Options`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold userAddOptsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := authUserAddReqSubFresh_uao ph _ _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_UaoSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hnv3" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.optLenSize (rc.options.map userAddOptsSize) : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      first
        | exact authUserAddReq_optsNone rc (by subst hrc; rfl) nv2 Hnv2
        | exact authUserAddReq_optsSome rc h (by subst hrc; rfl) nv2 k1
            (fun hb => Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (authUserAddReq_uaoBound rc h (by subst hrc; rfl) hb)) Hnv2
    icases HN with ⟨%nv3, n, %Hnv3⟩
  -- `HashedPassword`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv4" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.optLenSize (rc.options.map userAddOptsSize) + EtcdPb.lenSize rc.hashedPassword : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserAddReqSize rc < 2 ^ 63 → sint.Z M = authUserAddReqSize rc := by
      rw [hM]; exact authUserAddReq_end rc _ us.len hul' Hnv4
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
    imod pbCacheSt_store_set etcdserverpb.AuthUserAddRequest l _ γ sc' o' _ _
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
        unfold authUserAddReqFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold authUserAddReqSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [authUserAddReqSize, EtcdPb.optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem authUserAddReqOwnPre_split (sc : w32) (ph : Loc) (c : AuthUserAddReqC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (authUserAddReqSize c)⌝ ∗ authUserAddReqSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (authUserAddReqSize c)⌝ ∗
        (if cached then authUserAddReqSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := authUserAddReqOwnPre_split sc ph c cached $$ Hpre
  iunfold authUserAddReqOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
  obtain ⟨hnm, hpw, hph, her, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, NMv, PWv, PH, ERv, us, S⟩
  simp only at hnm hpw hph her hsc Hul ⊢
  subst NMv PWv PH ERv S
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
    · unfold authUserAddReqOwnP
      iexists (etcdserverpb.AuthUserAddRequest.mk st c.name c.password ph c.hashedPassword us _)
      isplitl [state Name Password Options HashedPassword unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh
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
  all_goals rcases c with ⟨nm, pw, _ | h, e, u⟩
  all_goals simp only [optUao] at Huf Hul ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Name" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"Name"] ↦ nm ∗
        "%Hnv1" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv1 = (0 + EtcdPb.lenSize rc.name : Nat)⌝)
      with [n m Name] as ⟨%nv1, n, m, Name, %Hnv1⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : nm.length ≠ 0 := (by word); exact authUserAddReq_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact authUserAddReq_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `Password`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Password" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"Password"] ↦ pw ∗
        "%Hnv2" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv2 = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password : Nat)⌝)
      with [n m Password] as ⟨%nv2, n, m, Password, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : pw.length ≠ 0 := (by word); exact authUserAddReq_pwX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl1 Hnv1)
             | exact authUserAddReq_pw0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
  -- `Options`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold userAddOptsRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_UaoSize ph h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_UaoSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply authUserAddReqSubFresh_uao' ph h; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hnv3" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.optLenSize (rc.options.map userAddOptsSize) : Nat)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      first
        | exact authUserAddReq_optsNone rc (by subst hrc; rfl) nv2 Hnv2
        | exact authUserAddReq_optsSome rc h (by subst hrc; rfl) nv2 k1
            (fun hb => Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
              (authUserAddReq_uaoBound rc h (by subst hrc; rfl) hb)) Hnv2
    icases HN with ⟨%nv3, n, %Hnv3⟩
  -- `HashedPassword`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "HashedPassword" ∷ l.[etcdserverpb.AuthUserAddRequest, go!"HashedPassword"] ↦ e ∗
        "%Hnv4" ∷ ⌜authUserAddReqSize rc < 2 ^ 63 → sint.Z nv4 = (0 + EtcdPb.lenSize rc.name + EtcdPb.lenSize rc.password + EtcdPb.optLenSize (rc.options.map userAddOptsSize) + EtcdPb.lenSize rc.hashedPassword : Nat)⌝)
      with [n m HashedPassword] as ⟨%nv4, n, m, HashedPassword, %Hnv4⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact authUserAddReq_hpX rc nv3 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 Hnv3)
             | exact authUserAddReq_hp0 rc nv3 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv3)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : authUserAddReqSize rc < 2 ^ 63 → sint.Z M = authUserAddReqSize rc := by
      rw [hM]; exact authUserAddReq_end rc _ us.len hul' Hnv4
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
    isplitl [state Name Password Options HashedPassword unknownFields sizeCache HUs]
    · unfold authUserAddReqOwnP
      iexists (etcdserverpb.AuthUserAddRequest.mk st _ _ _ _ us _)
      isplitl [state Name Password Options HashedPassword unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, Huf⟩
      simp only [optUao]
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
        | (unfold authUserAddReqSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [authUserAddReqSize, EtcdPb.optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

end proof

end EtcdGrove
end Perennial
