/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/StatusResponse__PbModelSize.lean`: cached, the size cache is
loaded and, if above 0, returned less one; otherwise the fields' parts in order, each joined (`wp_join`) into the
running sum claimed under the size bound (as `Member`'s): the `Header` (by its `PbModelSize(cached)`, under its
witness when cached, as `MemberAddResponse`'s), the scalars, strings and bool, a range loop over `Errors`, the
`DowngradeInfo` (as the `Header`); then the unknown fields' length: `statusRespSize`; the cache stored into the
level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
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

instance statusResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem statusResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem statusResp_iteTT (P : IProp GF) : P ⊢ if True then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem statusResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem statusRespFresh_split (l : Loc) (c : StatusRespC) (ph pd : Loc) (fr : Bool) :
    (l.[etcdserverpb.StatusResponse, go!"Header"] ↦□ ph : IProp GF) -∗ l.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦□ pd -∗
      (if fr then statusRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.StatusResponse l c.uf (statusRespSize c) else True) ∗
      (if fr then statusRespSubFresh ph pd c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold statusRespFresh
    iintro #HH #HD ⟨#Hpf, %ph', %pd', #HH', #HD', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HD HD'
    subst e1 e2
    iframe Hpf Hsf

theorem statusRespSubFresh_hdr (ph pd : Loc) (c : StatusRespC) (h : HdrC) (hh : c.header = some h) (fr : Bool) :
    (if fr then statusRespSubFresh (GF := GF) ph pd c else True) ⊢ (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold statusRespSubFresh; simp only [hh]; iintro ⟨H, -⟩; iexact H

theorem statusRespSubFresh_dgi (ph pd : Loc) (c : StatusRespC) (m : DowngradeInfoC) (hm : c.downgradeInfo = some m)
    (fr : Bool) :
    (if fr then statusRespSubFresh (GF := GF) ph pd c else True) ⊢ (if fr then downgradeInfoFresh pd m else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold statusRespSubFresh; simp only [hm]; iintro ⟨-, H⟩; iexact H

theorem statusRespSubFresh_hdrT (ph pd : Loc) (c : StatusRespC) (h : HdrC) (hh : c.header = some h) :
    statusRespSubFresh (GF := GF) ph pd c ⊢ hdrFresh ph h := by
  unfold statusRespSubFresh; simp only [hh]; iintro ⟨H, -⟩; iexact H

theorem statusRespSubFresh_dgiT (ph pd : Loc) (c : StatusRespC) (m : DowngradeInfoC)
    (hm : c.downgradeInfo = some m) :
    statusRespSubFresh (GF := GF) ph pd c ⊢ downgradeInfoFresh pd m := by
  unfold statusRespSubFresh; simp only [hm]; iintro ⟨-, H⟩; iexact H

theorem statusRespSubFresh_dgiR (ph pd : Loc) (rc c : StatusRespC) (hrc : rc = c) (m : DowngradeInfoC)
    (hm : rc.downgradeInfo = some m) (fr : Bool) :
    (if fr then statusRespSubFresh (GF := GF) ph pd c else True) ⊢ (if fr then downgradeInfoFresh pd m else True) := by
  subst hrc; exact statusRespSubFresh_dgi ph pd rc m hm fr

theorem statusRespSubFresh_dgiRT (ph pd : Loc) (rc c : StatusRespC) (hrc : rc = c) (m : DowngradeInfoC)
    (hm : rc.downgradeInfo = some m) :
    statusRespSubFresh (GF := GF) ph pd c ⊢ downgradeInfoFresh pd m := by
  subst hrc; exact statusRespSubFresh_dgiT ph pd rc m hm

/-! The running size, one part at a time. -/

theorem statusResp_stepLenH (k : w64) (s : Nat) (o : Option Nat) (ho : o = some s) (hk : sint.Z k = s)
    (hb : EtcdPb.optLenSize o < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = (EtcdPb.optLenSize o : Nat) := by
  subst ho
  simp only [EtcdPb.optLenSize] at hb ⊢
  rw [sizeStep (W64 0) k 0 s rfl hk (by omega)]
  push_cast; omega

theorem statusResp_stepLenH0 (o : Option Nat) (ho : o = none) :
    sint.Z (W64 0) = (EtcdPb.optLenSize o : Nat) := by
  subst ho; simp [EtcdPb.optLenSize]

theorem statusResp_stepLen (nv k : w64) (A s : Nat) (o : Option Nat) (ho : o = some s) (hn : sint.Z nv = A)
    (hk : sint.Z k = s) (hb : A + EtcdPb.optLenSize o < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = (A + EtcdPb.optLenSize o : Nat) := by
  subst ho
  simp only [EtcdPb.optLenSize] at hb ⊢
  rw [sizeStep nv k A s hn hk (by omega)]
  push_cast; omega

theorem statusResp_stepLen0 (nv : w64) (A : Nat) (o : Option Nat) (ho : o = none) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.optLenSize o : Nat) := by
  subst ho; rw [hn]; simp [EtcdPb.optLenSize]

theorem statusResp_stepVar (nv x y : w64) (A : Nat) (hxy : y = x) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize y < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize y : Nat) := by
  subst hxy
  have hv : varSize y = 1 + varintSize (uint.nat y) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv y A hn (by rw [show (uint.Z y).toNat = uint.nat y from rfl]; omega)]
  rw [show (uint.Z y).toNat = uint.nat y from rfl]
  push_cast; omega

theorem statusResp_stepVar0 (nv y : w64) (A : Nat) (hx : y = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize y : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem statusResp_stepStr (nv : w64) (e y : List w8) (A : Nat) (hey : y = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize y < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize y : Nat) := by
  subst hey
  have hls : EtcdPb.lenSize y = 1 + varintSize y.length + y.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 y.length) = y.length := by word
  rw [sizeStep nv (W64 y.length) A y.length hn hk (by omega)]
  push_cast; omega

theorem statusResp_stepStr0 (nv : w64) (y : List w8) (A : Nat) (he : y = []) (hn : sint.Z nv = A) :
    sint.Z nv = (A + EtcdPb.lenSize y : Nat) := by
  rw [hn, he]; simp [EtcdPb.lenSize]

theorem statusResp_stepBool (nv : w64) (y : Bool) (A : Nat) (hy : y = true) (hn : sint.Z nv = A)
    (hb : A + (if y then 2 else 0) < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = (A + (if y then 2 else 0) : Nat) := by
  subst hy
  simp only [↓reduceIte] at hb ⊢
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

theorem statusResp_stepBool0 (nv : w64) (y : Bool) (A : Nat) (hy : y = false) (hn : sint.Z nv = A) :
    sint.Z nv = (A + (if y then 2 else 0) : Nat) := by
  rw [hn, hy]; simp

theorem statusResp_stepLoop (c : StatusRespC) (j : Nat) (k : List w8) (hk : c.errors[j]? = some k) (nv : w64)
    (A : Nat) (hA : A + bytesRepSize c.errors ≤ statusRespSize c)
    (hn : statusRespSize c < 2 ^ 63 → sint.Z nv = (A + bytesRepSize (c.errors.take j) : Nat)) :
    statusRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (A + bytesRepSize (c.errors.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberStrRepSize_take_le c.errors (j + 1)
  rw [bytesRepSize_take_succ c.errors j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

theorem statusResp_end (rc : StatusRespC) (nv L : w64) (hL : uint.nat L = rc.uf.length)
    (hn : statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) : Nat)) :
    statusRespSize rc < 2 ^ 63 → sint.Z (nv + L) = statusRespSize rc := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L rc.uf.length hL]
  have hs : statusRespSize rc = EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) + rc.uf.length := rfl
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem statusRespOwnPre_split (sc : w32) (ph pd : Loc) (c : StatusRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (statusRespSize c)⌝ ∗ statusRespSubFresh (GF := GF) ph pd c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (statusRespSize c)⌝ ∗
        (if cached then statusRespSubFresh ph pd c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DgiSize : DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG)) :
    StatusResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := statusRespRoC_cells l c $$ Hro
  iunfold statusRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold statusRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %pd, %ss, #HF, #HS, #Hh, #Hd⟩
  iunfold statusRespFields at HF
  icases HF with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8, #HF9, #HF10, #HF11, #HF12, #HF13⟩
  ihave ⟨Hpf, #Hsf⟩ := statusRespFresh_split l c ph pd fr $$ HF1 HF13 Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.StatusResponse l c.uf (statusRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.StatusResponse l c.uf γ sc o (statusRespSize c) fr $$ Ho Hset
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
  -- the size: the fields' parts, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨oh, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩
  all_goals simp only at Huf Hul Hsl ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- `Header`
  all_goals rcases oh with _ | h
  all_goals simp only [optHdr] at Huf ⊢
  all_goals first
    | (icases Hh with %Hp0
       subst Hp0
       try wp_auto
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) : Nat)⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         ipureintro
         exact fun hb => statusResp_stepLenH0 (rc.header.map hdrSize) (by subst hrc; rfl)
       icases HN with ⟨%nv1, n, %Hn1⟩)
    | (ihave %Hp1 : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       first
         | ihave #Hhf := statusRespSubFresh_hdr ph pd (⟨some h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩) h rfl _ $$ Hsf
         | (ihave #H0 := statusRespSubFresh_hdrT ph pd (⟨some h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩) h rfl $$ Hsf
            ihave #Hhf := statusResp_iteTT _ $$ H0)
         | ihave #Hhf := statusResp_iteF (hdrFresh (GF := GF) ph h)
       try wp_auto
       try simp only [decide_eq_false Hp1, Bool.not_false]
       try wp_auto
       first
         | wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
         | (wp_apply (wp_HdrSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iexact H0)
       wp_apply wp_SizeVarint
       try wp_auto
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) : Nat)⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         ipureintro
         exact fun hb => statusResp_stepLenH k1 (hdrSize h) (rc.header.map hdrSize) (by subst hrc; rfl)
             (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
               (by unfold statusRespSize at hb; subst hrc; simp only [Option.map_some, EtcdPb.optLenSize] at hb; omega))
             (by unfold statusRespSize at hb; omega)
       icases HN with ⟨%nv1, n, %Hn1⟩)
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn2" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv2 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hn2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
  -- `DbSize`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn3" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hn3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
  -- `Leader`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn4" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader : Nat)⌝)
      with [n m] as ⟨%nv4, n, m, %Hn4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
  -- `RaftIndex`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn5" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv5 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hn5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
  -- `RaftTerm`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn6" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv6 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm : Nat)⌝)
      with [n m] as ⟨%nv6, n, m, %Hn6⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
  -- `RaftAppliedIndex`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn7" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv7 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex : Nat)⌝)
      with [n m] as ⟨%nv7, n, m, %Hn7⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
  -- `Errors`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 →
          sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize (rc.errors.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn7 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) ss (sint.Z (W64 (j : Int))) ks DFrac.discard en h0) as HS'
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact statusResp_stepLoop rc j en (by subst hrc; exact hen) nv (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex)
        (by unfold statusRespSize; omega) Hn
    have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = ks.length := by omega
    subst hjl
    have hrk : rc.errors = ks := by subst hrc; rfl
    have Hn8 : statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `DbSizeInUse`
  all_goals
    wp_join iprop(∃ nv9 : w64, "n" ∷ n_ptr ↦ nv9 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn9" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv9 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse : Nat)⌝)
      with [n m] as ⟨%nv9, n, m, %Hn9⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv10 : w64, "n" ∷ n_ptr ↦ nv10 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn10" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv10 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) : Nat)⌝)
      with [n m] as ⟨%nv10, n, m, %Hn10⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
  -- `StorageVersion`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl11
    wp_join iprop(∃ nv11 : w64, "n" ∷ n_ptr ↦ nv11 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn11" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv11 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion : Nat)⌝)
      with [n m] as ⟨%nv11, n, m, %Hn11⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
  -- `DbSizeQuota`
  all_goals
    wp_join iprop(∃ nv12 : w64, "n" ∷ n_ptr ↦ nv12 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn12" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv12 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota : Nat)⌝)
      with [n m] as ⟨%nv12, n, m, %Hn12⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
  -- `DowngradeInfo`
  all_goals rcases od with _ | m
  all_goals simp only [optDowngradeInfo] at Huf ⊢
  all_goals first
    | (icases Hd with %Hp0
       subst Hp0
       try wp_auto
       have Hn13 : statusRespSize rc < 2 ^ 63 → sint.Z nv12 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) : Nat) := by
         exact fun hb => statusResp_stepLen0 nv12 (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota) (rc.downgradeInfo.map downgradeInfoSize) (by subst hrc; rfl) (Hn12 hb))
    | (ihave %Hp1 : ⌜pd ≠ null⌝ $$ [Hd]
       · iunfold downgradeInfoRoC at Hd; icases Hd with ⟨%H, -⟩; ipureintro; exact H
       first
         | ihave #Hgf := statusRespSubFresh_dgiR _ pd rc _ hrc m (by subst hrc; rfl) _ $$ Hsf
         | (ihave #H0 := statusRespSubFresh_dgiRT _ pd rc _ hrc m (by subst hrc; rfl) $$ Hsf
            ihave #Hgf := statusResp_iteTT _ $$ H0)
         | ihave #Hgf := statusResp_iteF (downgradeInfoFresh (GF := GF) pd m)
       try wp_auto
       try simp only [decide_eq_false Hp1, Bool.not_false]
       try wp_auto
       first
         | wp_apply (wp_DgiSize pd m _ _) $$ [$Hpkg $Hd $Hgf] as %km ⟨%Hkm, Hgfr⟩
         | (wp_apply (wp_DgiSize pd m true true) $$ [$Hpkg $Hd] as %km ⟨%Hkm, Hgfr⟩
            · simp only [↓reduceIte]; iexact H0)
       wp_apply wp_SizeVarint
       try wp_auto
       have Hn13 : statusRespSize rc < 2 ^ 63 →
           sint.Z (nv12 + W64 1 + W64 (varintSize (uint.nat km) : Int) + km) = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) : Nat) := by
         exact fun hb => statusResp_stepLen nv12 km (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota) (downgradeInfoSize m) (rc.downgradeInfo.map downgradeInfoSize)
               (by subst hrc; rfl) (Hn12 hb)
               (Hkm (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
                 (by unfold statusRespSize at hb; subst hrc; simp only [Option.map_some, EtcdPb.optLenSize] at hb; omega))
               (by unfold statusRespSize at hb; omega))
  all_goals
    have key0 := statusResp_end rc _ us.len hul' Hn13
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : statusRespSize rc < 2 ^ 63 → sint.Z M = statusRespSize rc := by
        rw [hM]; exact key0
      rw [← hM] at Hif ⊢
      subst hrc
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
      imod pbCacheSt_store_set etcdserverpb.StatusResponse l _ γ sc' o' _ _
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
        first
          | (exfalso; revert Hc; simp; done)
          | (unfold statusRespFresh
             isplitl [Hrf]
             · unfold pbFresh pbCacheInv
               iexists γ
               iframe Hinv
               iapply Hrf
               ipureintro; exact Hc.2
             iexists _, _
             iframe HF1 HF13
             unfold statusRespSubFresh
             simp only
             have hbd := Hc.2
             simp only [statusRespSize, EtcdPb.optLenSize, Option.map] at hbd
             first
               | (isplitl [Hhfr]
                  · iapply Hhfr
                    ipureintro
                    first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
               | (isplitr
                  · itrivial)
             first
               | (iapply Hgfr
                  ipureintro
                  first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
               | itrivial)

set_option maxHeartbeats 400000000 in
theorem StatusResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DgiSize : DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG)) :
    StatusResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph pd cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := statusRespOwnPre_split sc ph pd c cached $$ Hpre
  iunfold statusRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, #Hd, ⟨%ds, HE⟩, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hpd, hsc, hvals, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HE
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨oh, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩
  rcases sv with ⟨st, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, us, S⟩
  simp only [statusRespVals] at hph hpd hsc hvals Hul Hsl Huf hrc Hsc0 ⊢
  obtain ⟨e2, e3, e4, e5, e6, e7, e9, e10, e11, e12⟩ := hvals
  subst S1 S13 S S2 S3 S4 S5 S6 S7 S9 S10 S11 S12
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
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
    · unfold statusRespOwnP
      iexists (etcdserverpb.StatusResponse.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      isplitl [state Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Huf⟩
      iframe Hh Hd
      isplitl [HE]
      · iexists ds; iexact HE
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
  -- the size: the fields' parts, then the unknown fields'
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- `Header`
  all_goals rcases oh with _ | h
  all_goals simp only [optHdr] at Huf ⊢
  all_goals first
    | (icases Hh with %Hp0
       subst Hp0
       try wp_auto
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) : Nat)⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         ipureintro
         exact fun hb => statusResp_stepLenH0 (rc.header.map hdrSize) (by subst hrc; rfl)
       icases HN with ⟨%nv1, n, %Hn1⟩)
    | (ihave %Hp1 : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       first
         | ihave #Hhf := statusRespSubFresh_hdr ph pd (⟨some h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩) h rfl _ $$ Hsf
         | (ihave #H0 := statusRespSubFresh_hdrT ph pd (⟨some h, v2, x3, x4, x5, x6, x7, ks, x9, b10, v11, x12, od, u⟩) h rfl $$ Hsf
            ihave #Hhf := statusResp_iteTT _ $$ H0)
         | ihave #Hhf := statusResp_iteF (hdrFresh (GF := GF) ph h)
       try wp_auto
       try simp only [decide_eq_false Hp1, Bool.not_false]
       try wp_auto
       first
         | wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
         | (wp_apply (wp_HdrSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iexact H0)
       wp_apply wp_SizeVarint
       try wp_auto
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) : Nat)⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         ipureintro
         exact fun hb => statusResp_stepLenH k1 (hdrSize h) (rc.header.map hdrSize) (by subst hrc; rfl)
             (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
               (by unfold statusRespSize at hb; subst hrc; simp only [Option.map_some, EtcdPb.optLenSize] at hb; omega))
             (by unfold statusRespSize at hb; omega)
       icases HN with ⟨%nv1, n, %Hn1⟩)
  -- `Version`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Version" ∷ l.[etcdserverpb.StatusResponse, go!"Version"] ↦ v2 ∗
        "%Hn2" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv2 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version : Nat)⌝)
      with [n m Version] as ⟨%nv2, n, m, Version, %Hn2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v2.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv1 v2 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl2 (Hn1 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv1 rc.version (EtcdPb.optLenSize (rc.header.map hdrSize)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn1 hb))
  -- `DbSize`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "DbSize" ∷ l.[etcdserverpb.StatusResponse, go!"DbSize"] ↦ x3 ∗
        "%Hn3" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv3 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize : Nat)⌝)
      with [n m DbSize] as ⟨%nv3, n, m, DbSize, %Hn3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x3 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv2 x3 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; rfl) _g (Hn2 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv2 rc.dbSize (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version) (by subst hrc; first | rfl | assumption) (Hn2 hb))
  -- `Leader`
  all_goals
    wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
        "Leader" ∷ l.[etcdserverpb.StatusResponse, go!"Leader"] ↦ x4 ∗
        "%Hn4" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv4 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader : Nat)⌝)
      with [n m Leader] as ⟨%nv4, n, m, Leader, %Hn4⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x4 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv3 x4 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; rfl) _g (Hn3 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv3 rc.leader (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize) (by subst hrc; first | rfl | assumption) (Hn3 hb))
  -- `RaftIndex`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "RaftIndex" ∷ l.[etcdserverpb.StatusResponse, go!"RaftIndex"] ↦ x5 ∗
        "%Hn5" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv5 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex : Nat)⌝)
      with [n m RaftIndex] as ⟨%nv5, n, m, RaftIndex, %Hn5⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x5 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv4 x5 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; rfl) _g (Hn4 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv4 rc.raftIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader) (by subst hrc; first | rfl | assumption) (Hn4 hb))
  -- `RaftTerm`
  all_goals
    wp_join iprop(∃ nv6 : w64, "n" ∷ n_ptr ↦ nv6 ∗ "m" ∷ m_ptr ↦ l ∗
        "RaftTerm" ∷ l.[etcdserverpb.StatusResponse, go!"RaftTerm"] ↦ x6 ∗
        "%Hn6" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv6 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm : Nat)⌝)
      with [n m RaftTerm] as ⟨%nv6, n, m, RaftTerm, %Hn6⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x6 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv5 x6 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; rfl) _g (Hn5 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv5 rc.raftTerm (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex) (by subst hrc; first | rfl | assumption) (Hn5 hb))
  -- `RaftAppliedIndex`
  all_goals
    wp_join iprop(∃ nv7 : w64, "n" ∷ n_ptr ↦ nv7 ∗ "m" ∷ m_ptr ↦ l ∗
        "RaftAppliedIndex" ∷ l.[etcdserverpb.StatusResponse, go!"RaftAppliedIndex"] ↦ x7 ∗
        "%Hn7" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv7 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex : Nat)⌝)
      with [n m RaftAppliedIndex] as ⟨%nv7, n, m, RaftAppliedIndex, %Hn7⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x7 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv6 x7 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; rfl) _g (Hn6 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv6 rc.raftAppliedIndex (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm) (by subst hrc; first | rfl | assumption) (Hn6 hb))
  -- `Errors`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HE" ∷ S8 ↦*{ds} ks ∗ "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜statusRespSize rc < 2 ^ 63 →
          sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize (rc.errors.take j) : Nat)⌝ : IProp GF) $$ [i n e HE]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn7 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j S8.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) S8 (sint.Z (W64 (j : Int))) ks ds en h0) $$ [HE] as HE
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
      refine ⟨hj, ?_⟩
      exact statusResp_stepLoop rc j en (by subst hrc; exact hen) nv (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex)
        (by unfold statusRespSize; omega) Hn
    have hc := rangeIdx_end j S8.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = ks.length := by omega
    subst hjl
    have hrk : rc.errors = ks := by subst hrc; rfl
    have Hn8 : statusRespSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `DbSizeInUse`
  all_goals
    wp_join iprop(∃ nv9 : w64, "n" ∷ n_ptr ↦ nv9 ∗ "m" ∷ m_ptr ↦ l ∗
        "DbSizeInUse" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeInUse"] ↦ x9 ∗
        "%Hn9" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv9 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse : Nat)⌝)
      with [n m DbSizeInUse] as ⟨%nv9, n, m, DbSizeInUse, %Hn9⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x9 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv x9 rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; rfl) _g (Hn8 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv rc.dbSizeInUse (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors) (by subst hrc; first | rfl | assumption) (Hn8 hb))
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv10 : w64, "n" ∷ n_ptr ↦ nv10 ∗ "m" ∷ m_ptr ↦ l ∗
        "IsLearner" ∷ l.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦ b10 ∗
        "%Hn10" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv10 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) : Nat)⌝)
      with [n m IsLearner] as ⟨%nv10, n, m, IsLearner, %Hn10⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact fun hb => statusResp_stepBool nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb) (by unfold statusRespSize at hb; omega))
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact fun hb => statusResp_stepBool0 nv9 rc.isLearner (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse) _g (Hn9 hb)))
  -- `StorageVersion`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl11
    wp_join iprop(∃ nv11 : w64, "n" ∷ n_ptr ↦ nv11 ∗ "m" ∷ m_ptr ↦ l ∗
        "StorageVersion" ∷ l.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦ v11 ∗
        "%Hn11" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv11 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion : Nat)⌝)
      with [n m StorageVersion] as ⟨%nv11, n, m, StorageVersion, %Hn11⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : v11.length ≠ 0 := (by word)
                exact fun hb => statusResp_stepStr nv10 v11 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl11 (Hn10 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepStr0 nv10 rc.storageVersion (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0)) (by subst hrc; apply List.eq_nil_of_length_eq_zero; word) (Hn10 hb))
  -- `DbSizeQuota`
  all_goals
    wp_join iprop(∃ nv12 : w64, "n" ∷ n_ptr ↦ nv12 ∗ "m" ∷ m_ptr ↦ l ∗
        "DbSizeQuota" ∷ l.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦ x12 ∗
        "%Hn12" ∷ ⌜statusRespSize rc < 2 ^ 63 → sint.Z nv12 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota : Nat)⌝)
      with [n m DbSizeQuota] as ⟨%nv12, n, m, DbSizeQuota, %Hn12⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x12 = 0 := (by assumption)
                exact fun hb => statusResp_stepVar nv11 x12 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; rfl) _g (Hn11 hb) (by unfold statusRespSize at hb; omega))
             | exact fun hb => statusResp_stepVar0 nv11 rc.dbSizeQuota (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion) (by subst hrc; first | rfl | assumption) (Hn11 hb))
  -- `DowngradeInfo`
  all_goals rcases od with _ | m
  all_goals simp only [optDowngradeInfo] at Huf ⊢
  all_goals first
    | (icases Hd with %Hp0
       subst Hp0
       try wp_auto
       have Hn13 : statusRespSize rc < 2 ^ 63 → sint.Z nv12 = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) : Nat) := by
         exact fun hb => statusResp_stepLen0 nv12 (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota) (rc.downgradeInfo.map downgradeInfoSize) (by subst hrc; rfl) (Hn12 hb))
    | (ihave %Hp1 : ⌜pd ≠ null⌝ $$ [Hd]
       · iunfold downgradeInfoRoC at Hd; icases Hd with ⟨%H, -⟩; ipureintro; exact H
       first
         | ihave #Hgf := statusRespSubFresh_dgiR _ pd rc _ hrc m (by subst hrc; rfl) _ $$ Hsf
         | (ihave #H0 := statusRespSubFresh_dgiRT _ pd rc _ hrc m (by subst hrc; rfl) $$ Hsf
            ihave #Hgf := statusResp_iteTT _ $$ H0)
         | ihave #Hgf := statusResp_iteF (downgradeInfoFresh (GF := GF) pd m)
       try wp_auto
       try simp only [decide_eq_false Hp1, Bool.not_false]
       try wp_auto
       first
         | wp_apply (wp_DgiSize pd m _ _) $$ [$Hpkg $Hd $Hgf] as %km ⟨%Hkm, Hgfr⟩
         | (wp_apply (wp_DgiSize pd m true true) $$ [$Hpkg $Hd] as %km ⟨%Hkm, Hgfr⟩
            · simp only [↓reduceIte]; iexact H0)
       wp_apply wp_SizeVarint
       try wp_auto
       have Hn13 : statusRespSize rc < 2 ^ 63 →
           sint.Z (nv12 + W64 1 + W64 (varintSize (uint.nat km) : Int) + km) = (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota + EtcdPb.optLenSize (rc.downgradeInfo.map downgradeInfoSize) : Nat) := by
         exact fun hb => statusResp_stepLen nv12 km (EtcdPb.optLenSize (rc.header.map hdrSize) + EtcdPb.lenSize rc.version + varSize rc.dbSize + varSize rc.leader + varSize rc.raftIndex + varSize rc.raftTerm + varSize rc.raftAppliedIndex + bytesRepSize rc.errors + varSize rc.dbSizeInUse + (if rc.isLearner then 2 else 0) + EtcdPb.lenSize rc.storageVersion + varSize rc.dbSizeQuota) (downgradeInfoSize m) (rc.downgradeInfo.map downgradeInfoSize)
               (by subst hrc; rfl) (Hn12 hb)
               (Hkm (by first | exact Or.inl rfl | exact Or.inr (hcf rfl) | exact Or.inr rfl)
                 (by unfold statusRespSize at hb; subst hrc; simp only [Option.map_some, EtcdPb.optLenSize] at hb; omega))
               (by unfold statusRespSize at hb; omega))
  all_goals
    have key0 := statusResp_end rc _ us.len hul' Hn13
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : statusRespSize rc < 2 ^ 63 → sint.Z M = statusRespSize rc := by
        rw [hM]; exact key0
      rw [← hM] at Hif ⊢
      subst hrc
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
      isplitl [state Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo unknownFields sizeCache HUs HE]
      · unfold statusRespOwnP
        iexists (etcdserverpb.StatusResponse.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        isplitl [state Header Version DbSize Leader RaftIndex RaftTerm RaftAppliedIndex Errors DbSizeInUse IsLearner StorageVersion DbSizeQuota DowngradeInfo unknownFields sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Huf⟩
        simp only [optHdr, optDowngradeInfo]
        ihave HE' : (∃ d, S8 ↦*{d} ks : IProp GF) $$ [HE]
        · iexists ds; iexact HE
        ihave HU' : (∃ d, us ↦*{d} u : IProp GF) $$ [HUs]
        · iexists du; iexact HUs
        iframe
        try iframe Hh
        try iframe Hd
        try itrivial
      isplitr
      · ipureintro
        intro hsz
        exact ⟨key hsz, cacheStore_of_sum M _ _
          (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
      · iintro %Hc
        first
          | iexact Hsf
          | (unfold statusRespSubFresh
             simp only
             have hbd := Hc
             simp only [statusRespSize, EtcdPb.optLenSize, Option.map] at hbd
             first
               | (isplitl [Hhfr]
                  · iapply Hhfr
                    ipureintro
                    first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
               | (isplitr
                  · itrivial)
             first
               | (iapply Hgfr
                  ipureintro
                  first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega)
               | itrivial)

end proof

end EtcdGrove
end Perennial
