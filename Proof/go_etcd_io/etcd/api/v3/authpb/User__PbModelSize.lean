/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/User__PbModelSize.lean`. The method's code is proved once
(`User.PbModelSize.wp_proofCore`), of a message whose fields are held at any fraction and whose size cache is
reached through a resource `K` (the invariant of a frozen message, the points-to of an owned one), which the
store turns into `K'`: each byte field's part (tag, length and bytes if not empty) joined (`wp_join`) into the
running sum claimed under the size bound, every role's in the loop, `Options`'s size by its own
`PbModelSize(cached)`, the unknown fields' length.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.User__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributesWire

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

/-- A byte field's part added to the running sum: nothing if empty, else its tag, length and bytes. -/
theorem authUser_bytes0 (nv : w64) (e : List w8) (A : Nat) (he : e = []) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.lenSize e : Nat) := by
  rw [hn]; simp [EtcdPb.lenSize, he]

theorem authUser_bytesX (nv L : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hL : uint.nat L = e.length)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat L) : Int) + L) = (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z L = e.length := by word
  rw [sizeStep nv L A e.length hn hk (by omega)]
  push_cast; omega

/-- One role's part added to the running sum. -/
theorem authUser_roleStep (rs : List (List w8)) (j : Nat) (k : List w8) (hk : rs[j]? = some k) (nv : w64)
    (A : Nat) (hn : sint.Z nv = (A + bytesRepSize (rs.take j) : Nat)) (hb : A + bytesRepSize rs < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
      (A + bytesRepSize (rs.take (j + 1)) : Nat) := by
  have hle := attrsStrRepSize_take_le rs (j + 1)
  rw [bytesRepSize_take_succ rs j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ hn hLz (by omega)]
  push_cast; omega

theorem authUserSubFresh_uao (po : Loc) (c : AuthUserC) (o : UserAddOptsC) (hc : c.options = some o) :
    authUserSubFresh (GF := GF) po c ⊢ userAddOptsFresh po o := by
  unfold authUserSubFresh; rw [hc]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
/-- The method's code (see the file header). -/
theorem User.PbModelSize.wp_proofCore
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG))
    (K K' : IProp GF) (l : Loc) (dq : DFrac) (r : AuthUserRefs) (c : AuthUserC) (cached : Bool) (Hl : l ≠ null)
    (hload : cached = true → K ⊢ |={⊤,∅}=> ∃ sc : w32, l.[authpb.User, go!"sizeCache"] ↦ sc ∗
      ⌜authUserSize c < 2 ^ 63 → sc = cacheStore (authUserSize c)⌝ ∗
      (l.[authpb.User, go!"sizeCache"] ↦ sc ={∅,⊤}=∗ K))
    (hstore : ∀ sc' : w32, (authUserSize c < 2 ^ 63 → sc' = cacheStore (authUserSize c)) →
      K ⊢ |={⊤,∅}=> ∃ sc : w32, l.[authpb.User, go!"sizeCache"] ↦ sc ∗
        (l.[authpb.User, go!"sizeCache"] ↦ sc' ={∅,⊤}=∗ K'))
    (hhit : cached = true → K ⊢ K') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserFields l dq r ∗ authUserData r c ∗
        (if cached then authUserSubFresh r.options c else True) ∗ K }}
      (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelSize")) (Val #cached))
    {{ (n : w64), RET #n; authUserFields l dq r ∗ authUserData r c ∗
        ⌜authUserSize c < 2 ^ 63 → sint.Z n = authUserSize c⌝ ∗
        (⌜authUserSize c < 2 ^ 63⌝ -∗ authUserSubFresh r.options c) ∗ K' }} := by
  wp_start as ⟨Hf, Hd, Hsf0, HK⟩
  iunfold authUserFields at Hf
  icases Hf with ⟨Hv, HU⟩
  iunfold authUserVis at Hv
  icases Hv with ⟨HN, HW, HR, HO⟩
  iunfold authUserData at Hd
  icases Hd with ⟨⟨%d1, B1⟩, ⟨%d2, B2⟩, ⟨%d3, B3⟩, #Hh, ⟨%du, HUs⟩⟩
  ihave %HL1 := ownSlice_len _ _ _ $$ B1
  ihave %HL2 := ownSlice_len _ _ _ $$ B2
  ihave %HL3 := ownSlice_len _ _ _ $$ B3
  ihave %HL4 := ownSlice_len _ _ _ $$ HUs
  ihave #Hsf : (if cached = true then authUserSubFresh (GF := GF) r.options c else True) $$ [Hsf0]
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iexact Hsf0
  have hu1 : uint.nat r.name.len = c.name.length := models_lab.pbcodec.uintOfSint _ _ HL1
  have hu2 : uint.nat r.password.len = c.password.length := models_lab.pbcodec.uintOfSint _ _ HL2
  have hu4 : uint.nat r.uf.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ HL4
  have hS : authUserSize c = EtcdPb.lenSize c.name + EtcdPb.lenSize c.password + bytesRepSize c.roles +
    EtcdPb.optLenSize (c.options.map userAddOptsSize) + c.uf.length := by unfold authUserSize; rfl
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  -- the cache, when asked for: a hit returns
  wp_if_destruct
  rotate_left
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  imod (hload rfl) $$ HK with ⟨%sc, Hsc, %Hscv, Hclose⟩
  imodintro
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose $$ Hsc with HK
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    unfold authUserFields authUserVis authUserData
    iframe HN HW HR HO HU Hh
    isplitl [B1 B2 B3 HUs]
    · isplitl [B1]
      · iexists d1; iexact B1
      isplitl [B2]
      · iexists d2; iexact B2
      isplitl [B3]
      · iexists d3; iexact B3
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := Hscv hsz
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        try simp only [hle, ↓reduceIte] at Hif
        word
    isplitr
    · iintro -
      try simp only [↓reduceIte]
      iexact Hsf
    iapply (hhit rfl); iexact HK
  all_goals
    -- the running sum, field by field
    ihave HN0 : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜authUserSize c < 2 ^ 63 → sint.Z nv = (0 : Nat)⌝ : IProp GF) $$ [n]
    · iexists _; iframe; ipureintro; intro _; rfl
    icases HN0 with ⟨%nv0, n, %Hn0⟩
    -- `Name`
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HN" ∷ l.[authpb.User, go!"Name"] ↦{dq} r.name ∗
        "%Hn1" ∷ ⌜authUserSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name : Nat)⌝)
      with [n m HN] as ⟨%nv1, n, m, HN, %Hn1⟩
    · have hne : ¬ c.name = [] := by
        intro h; rw [h] at HL1; simp at HL1; word
      wp_apply wp_SizeVarint
      try wp_auto
      try wp_join_done
      iexists _
      iframe
      ipureintro
      intro hb
      exact authUser_bytesX _ r.name.len c.name _ hne hu1 (Hn0 hb) (by rw [hS] at hb; omega)
    · have he : c.name = [] := List.eq_nil_of_length_eq_zero (by word)
      iexists _
      iframe
      ipureintro
      intro hb
      exact authUser_bytes0 _ c.name _ he (Hn0 hb)
    -- `Password`
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HW" ∷ l.[authpb.User, go!"Password"] ↦{dq} r.password ∗
        "%Hn2" ∷ ⌜authUserSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password : Nat)⌝)
      with [n m HW] as ⟨%nv2, n, m, HW, %Hn2⟩
    · have hne : ¬ c.password = [] := by
        intro h; rw [h] at HL2; simp at HL2; word
      wp_apply wp_SizeVarint
      try wp_auto
      try wp_join_done
      iexists _
      iframe
      ipureintro
      intro hb
      exact authUser_bytesX _ r.password.len c.password _ hne hu2 (Hn1 hb) (by rw [hS] at hb; omega)
    · have he : c.password = [] := List.eq_nil_of_length_eq_zero (by word)
      iexists _
      iframe
      ipureintro
      intro hb
      exact authUser_bytes0 _ c.password _ he (Hn1 hb)
    -- `Roles`
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "B3" ∷ r.roles ↦*{d3} c.roles ∗ "%Hj" ∷ ⌜j ≤ c.roles.length⌝ ∗
        "%Hn" ∷ ⌜authUserSize c < 2 ^ 63 →
          sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password +
            bytesRepSize (c.roles.take j) : Nat)⌝ : IProp GF) $$ [i n e B3]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn2 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < c.roles.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j r.roles.len HL3.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, c.roles[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) r.roles (sint.Z (W64 (j : Int))) c.roles _ en h0) $$ [B3] as B3
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, fun hb => ?_⟩
      exact authUser_roleStep c.roles j en hen nv _ (Hn hb) (by rw [hS] at hb; omega)
    have hc := rangeIdx_end j r.roles.len HL3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = c.roles.length := by omega
    subst hjl
    rw [List.take_length] at Hn
    try wp_auto
    -- `Options`: its size by its own method
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗ "m" ∷ m_ptr ↦ l ∗ "HO" ∷ l.[authpb.User, go!"Options"] ↦{dq} r.options ∗
        "%Hn4" ∷ ⌜authUserSize c < 2 ^ 63 → sint.Z nv = (0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password +
          bytesRepSize c.roles + EtcdPb.optLenSize (c.options.map userAddOptsSize) : Nat)⌝ ∗
        "Hsub" ∷ (⌜authUserSize c < 2 ^ 63⌝ -∗ authUserSubFresh r.options c))
      at next with [n m HO cached] as ⟨%nv4, n, m, HO, %Hn4, Hsub⟩
    · cases hco : c.options with
      | none =>
        ihave %Hpn : ⌜r.options = null⌝ $$ [Hh]
        · try rw [hco]
          iunfold optUao at Hh; iexact Hh
        try wp_auto
        rw [Hpn]
        try wp_auto
        wp_join_done
        iexists _
        iframe
        isplitr
        · ipureintro; intro hb; rw [Hn hb]; simp [EtcdPb.optLenSize]
        · iintro -; unfold authUserSubFresh; rw [hco]; itrivial
      | some o =>
        ihave #Hx : userAddOptsRoC r.options o $$ [Hh]
        · try rw [hco]
          iunfold optUao at Hh; iexact Hh
        ihave %Hpn : ⌜r.options ≠ null⌝ $$ [Hx]
        · iunfold userAddOptsRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
        try wp_auto
        try simp only [decide_eq_false Hpn, Bool.not_false]
        try wp_auto
        first
          | (wp_apply (wp_UaoSize r.options o true true) $$ [$Hpkg $Hx] as %k1 ⟨%Hk1, Hfr⟩
             · simp only [↓reduceIte]; iapply (authUserSubFresh_uao r.options c o hco); iexact Hsf)
          | (wp_apply (wp_UaoSize r.options o false false) $$ [$Hpkg $Hx] as %k1 ⟨%Hk1, Hfr⟩
             · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
        wp_apply wp_SizeVarint
        try wp_auto
        wp_join_done
        have hob : authUserSize c < 2 ^ 63 → 0 + EtcdPb.lenSize c.name + EtcdPb.lenSize c.password +
            bytesRepSize c.roles + (1 + varintSize (userAddOptsSize o) + userAddOptsSize o) < 2 ^ 63 := by
          intro hb; rw [hS, hco] at hb; simp only [Option.map_some, EtcdPb.optLenSize] at hb; omega
        iexists _
        iframe
        isplitr
        · ipureintro
          intro hb
          have h1 := hob hb
          have h2 := Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
          rw [sizeStep _ k1 _ (userAddOptsSize o) (Hn hb) h2 h1]
          simp only [Option.map_some, EtcdPb.optLenSize]
          push_cast; omega
        · iintro %hb
          have h1 := hob hb
          first
            | iexact Hsf
            | (unfold authUserSubFresh
               rw [hco]
               simp only
               iapply Hfr; ipureintro; first | exact ⟨rfl, by omega⟩ | omega)
    -- the unknown fields, then the cache
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : authUserSize c < 2 ^ 63 → sint.Z M = authUserSize c := by
        intro hb
        rw [hM, models_lab.pbcodec.w64OfNat r.uf.len c.uf.length hu4]
        rw [sizeAdd _ _ _ (Hn4 hb) (by rw [hS] at hb; omega), hS]
        push_cast; omega
      rw [← hM] at Hif ⊢
      wp_apply (wp_StoreInt32 _ _)
      imod (hstore _ (fun hsz => cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz))) $$ HK with ⟨%sc, Hsc, Hclose⟩
      imodintro
      inext
      iexists sc
      iframe Hsc
      iintro Hsc
      imod Hclose $$ Hsc with HK
      imodintro
      wp_auto
      iapply HΦ
      unfold authUserFields authUserVis authUserData
      iframe HN HW HR HO HU Hh Hsub HK
      isplitl
      · isplitl [B1]
        · iexists d1; iexact B1
        isplitl [B2]
        · iexists d2; iexact B2
        isplitl [B3]
        · iexists d3; iexact B3
        iexists du; iexact HUs
      ipureintro; exact key

/-- `spec`: the cache in the invariant of the frozen message. -/
theorem User.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG)) :
    User.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached
  wp_start_folded as ⟨#Hro, Hfr⟩
  ihave %Hl : ⌜l ≠ null⌝ $$ [Hro]
  · iunfold authUserRoC at Hro; icases Hro with ⟨%H, -⟩; ipureintro; exact H
  ihave #Hcells := authUserRoC_cells l c $$ Hro
  icases authUserRoC_open l c $$ Hro with ⟨%r, #HO, Hf, Hd⟩
  ihave #Hfr2 : (if cached = true then authUserFresh (GF := GF) l c else True) $$ [Hfr]
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iexact Hfr
  ihave #Hpf : (if cached = true then pbFresh (GF := GF) authpb.User l c.uf (authUserSize c) else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; unfold authUserFresh; icases Hfr2 with ⟨H, -⟩; iexact H
  ihave #Hsf : (if cached = true then authUserSubFresh (GF := GF) r.options c else True) $$ []
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]
      unfold authUserFresh
      icases Hfr2 with ⟨-, %po, #HO', #H⟩
      ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HO HO'
      rw [e]; iexact H
  iunfold authUserRoC at Hro
  icases Hro with ⟨-, -, #Hpb, -⟩
  icases pbFresh_opt authpb.User l c.uf (authUserSize c) cached $$ Hpb Hpf with ⟨%γ, #Hinv, Hset⟩
  wp_apply (User.PbModelSize.wp_proofCore wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_UaoSize
    (iprop(pbCacheInv authpb.User l c.uf γ ∗ pbCells authpb.User l c.uf (authUserSize c) ∗
      □ (if cached = true then dghostVar γ DFrac.discard (some (authUserSize c)) else iprop(True))))
    (iprop(⌜authUserSize c < 2 ^ 63⌝ -∗ pbFresh authpb.User l c.uf (authUserSize c)))
    l DFrac.discard r c cached Hl ?_ ?_ ?_) $$ [Hf Hd Hset] as %n ⟨-, -, %Hn, Hsub, HK⟩
  · -- a load
    intro hc
    subst hc
    iintro ⟨#Hinv, #Hcells, #Hset⟩
    unfold pbCacheInv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
    ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt authpb.User l c.uf γ sc o (authUserSize c) true $$ Ho Hset
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    iexists sc
    iframe Hsc
    isplitr
    · ipureintro; intro _; exact (Hfsc rfl).1
    iintro Hsc
    imod Hclose2 with -
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st, sc, o; iframe
    imodintro
    iframe Hinv Hcells Hset
  · -- the store
    intro sc' hsc'
    iintro ⟨#Hinv, #Hcells, -⟩
    unfold pbCacheInv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    iexists sc
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set authpb.User l _ γ sc o _ _ hsc' $$ Ho Hcells with ⟨%o', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st, _, o'; iframe
    imodintro
    iintro %hb
    unfold pbFresh pbCacheInv
    iexists γ
    iframe Hinv
    iapply Hrf; ipureintro; exact hb
  · -- a hit
    intro hc
    subst hc
    simp only [↓reduceIte]
    iintro ⟨#Hinv, -, #Hset⟩
    iintro -
    unfold pbFresh
    iexists γ
    iframe Hinv Hset
  · iframe Hf Hd Hsf Hinv Hcells
    ihave #Hset2 : (if cached = true then dghostVar (GF := GF) γ DFrac.discard (some (authUserSize c)) else iprop(True)) $$ [Hset]
    · cases cached
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iexact Hset
    imodintro
    iexact Hset2
  iapply HΦ
  isplitr
  · ipureintro; exact Hn
  iintro %hb
  unfold authUserFresh
  isplitl [HK]
  · iapply HK; ipureintro; exact hb
  iexists r.options
  iframe HO
  iapply Hsub; ipureintro; exact hb

/-- `specOwned`: the cache the owned struct's. -/
theorem User.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_UaoSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG)) :
    User.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c r sc cached hb
  wp_start_folded as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc, #Hsf⟩ : ⌜cached = true → sc = cacheStore (authUserSize c)⌝ ∗
      (if cached = true then authUserSubFresh (GF := GF) r.options c else True) $$ [Hpre]
  · cases cached
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro; intro h; cases h
      · itrivial
    · simp only [↓reduceIte]
      icases Hpre with ⟨%H, #Hs⟩
      isplitr
      · ipureintro; intro _; exact H
      · iexact Hs
  iunfold authUserOwnP at Hown
  icases Hown with ⟨%st, Hl, Hd, %Huf⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  iStructNamed Hl
  wp_apply (User.PbModelSize.wp_proofCore wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_UaoSize
    (iprop(l.[authpb.User, go!"sizeCache"] ↦ sc))
    (iprop(l.[authpb.User, go!"sizeCache"] ↦ cacheStore (authUserSize c)))
    l (DFrac.own 1) r c cached Hl0 ?_ ?_ ?_)
    $$ [Name Password Roles Options unknownFields Hd sizeCache] as %n ⟨Hf, Hd, %Hn, Hsub, sizeCache⟩
  · intro hc
    iintro H
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists sc
    iframe H
    isplitr
    · ipureintro; intro _; exact Hsc hc
    iintro H
    imod Hclose with -
    imodintro
    iexact H
  · intro sc' hsc'
    rw [hsc' hb]
    iintro H
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists sc
    iframe H
    iintro H
    imod Hclose with -
    imodintro
    iexact H
  · intro hc; rw [Hsc hc]
  · unfold authUserFields authUserVis
    iframe
    iexact Hsf
  iapply HΦ
  isplitr
  · ipureintro; exact Hn hb
  unfold authUserOwnPFresh authUserOwnP authUserFields authUserVis
  icases Hf with ⟨⟨Name, Password, Roles, Options⟩, unknownFields⟩
  isplitr [Hsub]
  · iexists st
    iframe Hd
    isplitl
    · iapply typedPointsto_combine _ _ _ Hl0
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro; exact Huf
  iapply Hsub; ipureintro; exact hb

end proof

end EtcdGrove
end Perennial
