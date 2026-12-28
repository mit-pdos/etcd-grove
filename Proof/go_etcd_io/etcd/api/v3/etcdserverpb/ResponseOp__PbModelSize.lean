/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseOp__PbModelSize.lean` and
`TxnResponse__PbModelSize.lean`, together (a recursive group, `etc/recursive-groups.txt`;
`notes/decisions.md`, "Mutually recursive functions: one proof module per recursive group"):
`ResponseOp.PbModelSize` calls `TxnResponse.PbModelSize` on a transaction member, which calls
`ResponseOp.PbModelSize` on each element of `Responses`. Both frozen triples are proved for contents of size
below `N`, by induction on `N` (`size_joint`): a member's or an element's size is below its parent's, as the
request side's (`RequestOp__PbModelSize.lean`). `TxnResponse`'s header and flag as `RangeResponse`'s, each
joined (`wp_join`), then the range loop over `Responses` (the running sum and, uncached, the elements'
witnesses collected). The owned variants call the frozen
triples of their sub-messages (`ResponseOp`'s member, `TxnResponse`'s elements), so they are not recursive.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseFresh

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

/-! ## The triples, one content at a time -/

/-- `ResponseOp.PbModelSize.spec`'s triple at one content. -/
abbrev respOpSizeT (l : Loc) (c : RespOpC) (cached fr : Bool) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ respOpRoC (GF := GF) l c ∗
      (if fr then respOpFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜respOpSize c < 2 ^ 63 → sint.Z n = respOpSize c⌝ ∗
      (⌜cached = false⌝ -∗ respOpFresh l c) }}

/-- `TxnResponse.PbModelSize.spec`'s triple at one content. -/
abbrev txnRespSizeT (l : Loc) (t : TxnRespC) (cached fr : Bool) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespRoC (GF := GF) l t ∗
      (if fr then txnRespFresh l t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜txnRespSize t < 2 ^ 63 → sint.Z n = txnRespSize t⌝ ∗
      (⌜cached = false⌝ -∗ txnRespFresh l t) }}

/-! ## The running sum's steps -/

/-- A member's record added to an empty sum. -/
theorem respOpSz_member (k : w64) (S U : Nat) (hk : S < 2 ^ 63 → sint.Z k = S) (hb : msgLen S + U < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = msgLen S := by
  have hS : S < 2 ^ 63 := by have := msgLen_gt S; omega
  have := sizeStep (W64 0) k 0 S rfl (hk hS) (by unfold msgLen at hb; omega)
  rw [this]; unfold msgLen; omega

/-- The unknown fields added. -/
theorem respOpSz_end (nv L : w64) (A U : Nat) (hL : uint.nat L = U) (hn : sint.Z nv = A) (hb : A + U < 2 ^ 63) :
    sint.Z (nv + L) = A + U := by
  rw [models_lab.pbcodec.w64OfNat L U hL]
  exact sizeAdd nv A U hn hb

set_option goose.wp.extras true

/-! ## `ResponseOp`, frozen, below `N + 1`, over `TxnResponse`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem respOpSize_step
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (N : Nat)
    (IH : ∀ (l : Loc) (t : TxnRespC) (cached fr : Bool), txnRespSize t < N → (cached = true → fr = true) →
      txnRespSizeT (GF := GF) (hG := hG) l t cached fr) :
    ∀ (l : Loc) (c : RespOpC) (cached fr : Bool), respOpSize c < N + 1 → (cached = true → fr = true) →
      respOpSizeT (GF := GF) (hG := hG) l c cached fr := by
  intro l c cached fr hN hcf
  unfold respOpSizeT
  rcases c with ⟨o, u⟩
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := respOpRoC_cells l ⟨o, u⟩ $$ Hro
  simp only [respOpRoC]
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, %Huf⟩
  ihave ⟨Hpf, #Hmf⟩ := respOpSz_fresh_split l ⟨o, u⟩ iv fr $$ HR Hfr
  ihave Hpf := guardF_ite fr (respOpSize ⟨o, u⟩) (pbFresh etcdserverpb.ResponseOp l u (respOpSize ⟨o, u⟩)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.ResponseOp l u (respOpSize ⟨o, u⟩) (fr && decide (respOpSize ⟨o, u⟩ < 2 ^ 63)) $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : respOpSize ⟨o, u⟩ = respOpUSize o + u.length := respOpSize_eq _
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o', Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.ResponseOp l u γ sc o' (respOpSize ⟨o, u⟩) (fr && decide (respOpSize ⟨o, u⟩ < 2 ^ 63)) $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o'; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜respOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = respOpUSize o⌝ ∗
        "Hmo" ∷ respOpUFresh iv o ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv)) at next
      with [n m cached] as ⟨%nv1, n, m, %Hn1, Hmo, cached⟩
    rcases o with _ | (r | r | r | t)
    · simp only [respOpURo]
      icases HO with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      isplitr
      · ipureintro; intro _; rfl
      · simp only [respOpUFresh]; itrivial
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_range iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (rangeRespSize r) (rangeRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_RangeSize q r _ (fr && decide (rangeRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.range r), u⟩ < 2 ^ 63, msgLen (rangeRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (rangeRespSize r) (rangeRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_put iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (putRespSize r) (putRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_PutSize q r _ (fr && decide (putRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.put r), u⟩ < 2 ^ 63, msgLen (putRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (putRespSize r) (putRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_delRange iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (delRangeRespSize r) (delRangeRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_DelRangeSize q r _ (fr && decide (delRangeRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.delRange r), u⟩ < 2 ^ 63,
          msgLen (delRangeRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (delRangeRespSize r) (delRangeRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := respOpSz_get_txn iv t w q hiv fr $$ HW Hmf
      subst hiv
      have hlt : txnRespSize t < N := by
        have := msgLen_gt (txnRespSize t); simp only [respOpSize] at hN; omega
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (IH q t _ fr hlt hcf) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.txn t), u⟩ < 2 ^ 63, msgLen (txnRespSize t) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (txnRespFresh q t))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply Hkf; ipureintro; first | exact h0 | trivial)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : respOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = respOpSize ⟨o, u⟩ := by
      intro hb
      rw [hM, respOpSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
      push_cast; rfl
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o'', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.ResponseOp l _ γ sc' o'' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o3, Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o3; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · iintro %Hc
      first
        | (exfalso; revert Hc; simp; done)
        | (rw [respOpFresh_eq]
           isplitl [Hrf]
           · iapply guardF_intro
             iintro %h1
             unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact h1
           iexists iv
           iframe HR
           iexact Hmo)

/-! ## `TxnResponse`, frozen, below `N + 1`, over `ResponseOp`'s below `N` -/

/-- One element's record added to the running sum. -/
theorem txnRespSz_loopStep (nv kw : w64) (A B s T : Nat) (hn : T < 2 ^ 63 → sint.Z nv = (A + B : Nat))
    (hk : s < 2 ^ 63 → sint.Z kw = s) (hle : A + B + msgLen s ≤ T) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) = (A + (B + msgLen s) : Nat) := by
  intro hT
  have hs : s < 2 ^ 63 := by have := msgLen_gt s; omega
  rw [sizeStep nv kw (A + B) s (hn hT) (hk hs) (by unfold msgLen at hle; omega)]
  unfold msgLen; push_cast; omega

/-- A set `bool` field's part (its tag and the one-byte varint of `1`). -/
theorem txnRespSz_stepB (nv : w64) (A : Nat) (hn : sint.Z nv = A) (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) = A + 2 := by
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

@[simp] theorem txnRespSz_boolSize_true : txnBoolSize true = 2 := rfl

theorem txnRespSz_hdrSome (h : HdrC) : hdrOptSize (some h) = msgLen (hdrSize h) := rfl

set_option maxHeartbeats 400000000 in
theorem txnRespSize_step
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (N : Nat)
    (IH : ∀ (l : Loc) (c : RespOpC) (cached fr : Bool), respOpSize c < N → (cached = true → fr = true) →
      respOpSizeT (GF := GF) (hG := hG) l c cached fr) :
    ∀ (l : Loc) (t : TxnRespC) (cached fr : Bool), txnRespSize t < N + 1 → (cached = true → fr = true) →
      txnRespSizeT (GF := GF) (hG := hG) l t cached fr := by
  intro l t cached fr hN hcf
  unfold txnRespSizeT
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := txnRespRoC_cells l t $$ Hro
  rw [txnRespRoC_eq]
  iunfold txnRespSubs at Hro
  icases Hro with ⟨%Hl, ⟨%ph, %s3, %ps3, #F1, #Hh, #F2, #F3, #HS3, #H3s⟩, #Hpb, %Huf⟩
  ihave ⟨Hpf, #Hsf⟩ := txnRespSz_fresh_split l t ph s3 ps3 fr $$ F1 F3 HS3 Hfr
  ihave Hpf := guardF_ite fr (txnRespSize t) (pbFresh etcdserverpb.TxnResponse l t.uf (txnRespSize t)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.TxnResponse l t.uf (txnRespSize t) (fr && decide (txnRespSize t < 2 ^ 63)) $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = t.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave #H3s' := respOpsRoC_to ps3 t.responses $$ H3s
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s'
  have hS := txnRespSize_eq t
  obtain ⟨cb, hcb⟩ : ∃ cb : Bool, cb = cached := ⟨cached, rfl⟩
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o', Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.TxnResponse l t.uf γ sc o' (txnRespSize t) (fr && decide (txnRespSize t < 2 ^ 63)) $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o'; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- `Header`: its part, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜txnRespSize t < 2 ^ 63 → sint.Z nv1 = hdrOptSize t.header⌝ ∗
        "Hhfr" ∷ hdrOptFresh ph t.header ∗
        "cached" ∷ cached_ptr ↦ cb) at next
      with [n m cached] as ⟨%nv1, n, m, %Hn1, Hhfr, cached⟩
    · subst hcb
      cases hh : t.header with
      | none =>
        simp only [optHdr, hdrOptFresh]
        icases Hh with %Hph
        subst Hph
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        first
          | (isplitr
             · (ipureintro; intro _; simp [hdrOptSize, EtcdPb.optLenSize]; done)
             · itrivial)
          | (ipureintro; intro _; simp [hdrOptSize, EtcdPb.optLenSize]; done)
      | some h =>
        simp only [optHdr, hdrOptFresh]
        ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
        · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
        ihave #Hhg := txnRespSz_sub_hdr ph ps3 t h hh fr $$ Hsf
        ihave #Hhf := guardF_ite fr (hdrSize h) (hdrFresh ph h) $$ Hhg
        try wp_auto
        try simp only [decide_eq_false Hphn, Bool.not_false]
        try wp_auto
        wp_apply (wp_HdrSize ph h _ (fr && decide (hdrSize h < 2 ^ 63))) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        have hS' := hS
        rw [hh, txnRespSz_hdrSome] at hS'
        have hb : txnRespSize t < 2 ^ 63 → msgLen (hdrSize h) + 0 < 2 ^ 63 := fun hb => by omega
        iexists _
        iframe
        isplitr
        · ipureintro
          intro h'
          rw [txnRespSz_hdrSome]
          exact respOpSz_member k1 _ 0 (fun hs => Hk1 (by first | exact Or.inl rfl | exact Or.inr (guardFr (hcf rfl) hs)) hs) (hb h')
        · iapply (witF_of fr _ hcf (guardF (hdrSize h) (hdrFresh ph h)))
          isplitr [Hhfr]
          · iexact Hhg
          · iintro %h0
            first
              | exact absurd h0 (by decide)
              | (iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
  all_goals subst hcb
  -- `Succeeded`: its part, joined
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn2" ∷ ⌜txnRespSize t < 2 ^ 63 →
          sint.Z nv2 = (hdrOptSize t.header + txnBoolSize t.succeeded : Nat)⌝) at next
      with [n m] as ⟨%nv2, n, m, %Hn2⟩
    · cases hsb : t.succeeded
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        intro hb
        rw [Hn1 hb]; simp [txnBoolSize]
      · try wp_auto
        wp_apply wp_EncodeBool
        try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        intro hb
        simp only [txnRespSz_boolSize_true]
        exact txnRespSz_stepB nv1 _ (Hn1 hb) (by rw [hS, hsb] at hb; simp [txnBoolSize] at hb; omega)
  -- `Responses`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc3" ∷ ([∗list] q;e ∈ ps3.take j;t.responses.take j, respOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.responses.length⌝ ∗
        "%Hn3" ∷ ⌜txnRespSize t < 2 ^ 63 →
          sint.Z nv = ((hdrOptSize t.header + txnBoolSize t.succeeded) +
            ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn2 hb]; simp
    wp_for HI
    by_cases hj : j < t.responses.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ H3s'
      ihave #Hxf := txnRespSz_sub_resp ph ps3 t j p en hp hen fr $$ Hsf
      have hlt : respOpSize en < N :=
        txnRespSz_elem_lt t.responses j en hen (txnRespSize t) N (by rw [hS]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS3
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (IH p en _ fr hlt hcf) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : (hdrOptSize t.header + txnBoolSize t.succeeded) +
          ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum + msgLen (respOpSize en) ≤
          txnRespSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (respOpSize c)) t.responses (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, respOpsSize_eq]
        omega
      isplitl [Hacc3 Hkwf]
      · iapply (accF_step (fun q e => respOpFresh (GF := GF) q e) ps3 t.responses j p en hp hen) $$ Hacc3
        iapply (witF_of fr _ hcf (respOpFresh p en))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0 | trivial)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnRespSz_loopStep nv kw _ _ _ _ Hn3 Hkw hle
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.responses.length := by omega
    subst hjl
    have e1 : ps3.take t.responses.length = ps3 := by rw [← Hll3, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn3
    iclear i e
    try wp_auto
  -- the unknown fields, then the cache
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : txnRespSize t < 2 ^ 63 → sint.Z M = txnRespSize t := by
      intro hb
      rw [hM, respOpSz_end nv us.len _ _ hul (Hn3 hb) (by rw [hS, respOpsSize_eq] at hb; omega), hS,
        respOpsSize_eq]
      push_cast; omega
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o'', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.TxnResponse l _ γ sc' o'' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o3, Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o3; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · iintro %Hc
      first
        | (exfalso; revert Hc; simp; done)
        | (rw [txnRespFresh_eq]
           isplitl [Hrf]
           · iapply guardF_intro
             iintro %h1
             unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact h1
           iexists ph, s3, ps3
           iframe F1 F3 HS3
           isplitl [Hhfr]
           · iexact Hhfr
           iapply respOpsFresh_of
           iexact Hacc3)


/-! ## The group, by induction on the size -/

section joint
variable
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_EncodeBool wp_HdrSize in
/-- **Both frozen triples, for contents of size below `N`** (by induction on `N`). -/
private theorem size_joint : ∀ N : Nat,
    (∀ (l : Loc) (c : RespOpC) (cached fr : Bool), respOpSize c < N → (cached = true → fr = true) →
      respOpSizeT (GF := GF) (hG := hG) l c cached fr) ∧
    (∀ (l : Loc) (t : TxnRespC) (cached fr : Bool), txnRespSize t < N → (cached = true → fr = true) →
      txnRespSizeT (GF := GF) (hG := hG) l t cached fr)
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨respOpSize_step wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize N
        (size_joint N).2,
     txnRespSize_step wp_SizeVarint wp_EncodeBool wp_LoadInt32 wp_StoreInt32 wp_HdrSize N (size_joint N).1⟩

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_EncodeBool wp_HdrSize in
theorem ResponseOp.PbModelSize.wp_proof : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG) :=
  fun l c cached fr hcf =>
    (size_joint wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_EncodeBool wp_HdrSize
      (respOpSize c + 1)).1 l c cached fr (Nat.lt_succ_self _) hcf

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_EncodeBool wp_HdrSize in
theorem TxnResponse.PbModelSize.wp_proof : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  fun l t cached fr hcf =>
    (size_joint wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_EncodeBool wp_HdrSize
      (txnRespSize t + 1)).2 l t cached fr (Nat.lt_succ_self _) hcf

end joint

/-- The owned call's freshness premise split: the cache's value and the member's witness. -/
theorem respOpSz_ownPre_split (sc : w32) (iv : GoInterface) (c : RespOpC) (cached : Bool) :
    (if cached then ⌜respOpSize c < 2 ^ 63 → sc = cacheStore (respOpSize c)⌝ ∗ respOpUFresh (GF := GF) iv c.resp else True) ⊢
      ⌜cached = true → respOpSize c < 2 ^ 63 → sc = cacheStore (respOpSize c)⌝ ∗ (if cached then respOpUFresh iv c.resp else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem ResponseOp.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnResponse.PbModelSize.spec (GF := GF) (hG := hG)) :
    ResponseOp.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc iv cached
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hmf0⟩ := respOpSz_ownPre_split sc iv ⟨o, u⟩ cached $$ Hpre
  obtain ⟨fr, hfr⟩ : ∃ fr : Bool, fr = cached := ⟨cached, rfl⟩
  have hcf : cached = true → fr = true := fun h => hfr ▸ h
  ihave #Hmf : (if fr = true then respOpUFresh iv o else True) $$ []
  · rw [hfr]; iexact Hmf0
  iclear Hmf0
  iunfold respOpOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
  obtain ⟨hiv, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat sv.unknownFields'.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : respOpSize ⟨o, u⟩ = respOpUSize o + u.length := respOpSize_eq _
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, RQ, us, S⟩
  simp only at hiv hsc hul ⊢
  subst RQ S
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
    · unfold respOpOwnP
      iexists (etcdserverpb.ResponseOp.mk st iv us _)
      isplitl [state Response unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe HO
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := hsc hsz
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
    · subst hfr
      simp only [↓reduceIte]
      iexact Hmf
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜respOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = respOpUSize o⌝ ∗
        "Hmo" ∷ respOpUFresh iv o ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
        "Response" ∷ l.[etcdserverpb.ResponseOp, go!"Response"] ↦ iv) at next
      with [n m cached Response] as ⟨%nv1, n, m, %Hn1, Hmo, cached, Response⟩
    rcases o with _ | (r | r | r | t)
    · simp only [respOpURo]
      icases HO with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      isplitr
      · ipureintro; intro _; rfl
      · simp only [respOpUFresh]; itrivial
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_range iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (rangeRespSize r) (rangeRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_RangeSize q r _ (fr && decide (rangeRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.range r), u⟩ < 2 ^ 63, msgLen (rangeRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (rangeRespSize r) (rangeRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_put iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (putRespSize r) (putRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_PutSize q r _ (fr && decide (putRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.put r), u⟩ < 2 ^ 63, msgLen (putRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (putRespSize r) (putRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqg := respOpSz_get_delRange iv r w q hiv fr $$ HW Hmf
      ihave #Hqf := guardF_ite fr (delRangeRespSize r) (delRangeRespFresh q r) $$ Hqg
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_DelRangeSize q r _ (fr && decide (delRangeRespSize r < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.delRange r), u⟩ < 2 ^ 63,
          msgLen (delRangeRespSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk
          (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (guardF (delRangeRespSize r) (delRangeRespFresh q r)))
        isplitr [Hkf]
        · iexact Hqg
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply guardF_intro; iintro %h1; iapply Hkf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
    · simp only [respOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := respOpSz_get_txn iv t w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_TxnSize q t _ fr hcf) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : respOpSize ⟨some (.txn t), u⟩ < 2 ^ 63, msgLen (txnRespSize t) + u.length < 2 ^ 63 :=
        fun hb => by simp only [respOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact respOpSz_member k _ u.length Hk (hb h)
      · iunfold respOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (witF_of fr _ hcf (txnRespFresh q t))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply Hkf; ipureintro; first | exact h0 | trivial)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : respOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = respOpSize ⟨o, u⟩ := by
      intro hb
      rw [hM, respOpSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
      push_cast; rfl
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
    isplitl [state Response unknownFields sizeCache HUs]
    · unfold respOpOwnP
      iexists (etcdserverpb.ResponseOp.mk st iv us _)
      isplitl [state Response unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe HO
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · iexact Hmo

/-- The owned call's freshness premise split: the cache's value and the elements' witnesses. -/
theorem txnRespSz_ownPre_split (sc : w32) (ph : Loc) (ps3 : List Loc) (t : TxnRespC) (cached : Bool) :
    (if cached then ⌜txnRespSize t < 2 ^ 63 → sc = cacheStore (txnRespSize t)⌝ ∗ txnRespSubFresh (GF := GF) ph ps3 t else True) ⊢
      ⌜cached = true → txnRespSize t < 2 ^ 63 → sc = cacheStore (txnRespSize t)⌝ ∗
        (if cached then txnRespSubFresh ph ps3 t else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem TxnResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG)) :
    TxnResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l t sc ph s3 ps3 cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf0⟩ := txnRespSz_ownPre_split sc ph ps3 t cached $$ Hpre
  obtain ⟨fr, hfr⟩ : ∃ fr : Bool, fr = cached := ⟨cached, rfl⟩
  have hcf : cached = true → fr = true := fun h => hfr ▸ h
  ihave #Hsf : (if fr = true then txnRespSubFresh ph ps3 t else True) $$ []
  · rw [hfr]; iexact Hsf0
  iclear Hsf0
  iunfold txnRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
  obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat sv.unknownFields'.len = t.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave #H3s' := respOpsRoC_to ps3 t.responses $$ H3s
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s'
  have hS := txnRespSize_eq t
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, SB, SL3, us, S⟩
  simp only at h1 h2 h3 hsc hul ⊢
  subst PH SB SL3 S
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
  obtain ⟨cb, hcb⟩ : ∃ cb : Bool, cb = cached := ⟨cached, rfl⟩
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
    · unfold txnRespOwnP
      iexists (etcdserverpb.TxnResponse.mk st ph t.succeeded s3 us _)
      isplitl [state Header Succeeded Responses unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh H3s
      isplitl [HS3]
      · iexists d3; iexact HS3
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := hsc hsz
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
    · subst hfr
      simp only [↓reduceIte]
      iexact Hsf
  -- `Header`: its part, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜txnRespSize t < 2 ^ 63 → sint.Z nv1 = hdrOptSize t.header⌝ ∗
        "Hhfr" ∷ hdrOptFresh ph t.header ∗
        "cached" ∷ cached_ptr ↦ cb ∗
        "Header" ∷ l.[etcdserverpb.TxnResponse, go!"Header"] ↦ ph) at next
      with [n m cached Header] as ⟨%nv1, n, m, %Hn1, Hhfr, cached, Header⟩
    · subst hcb
      cases hh : t.header with
      | none =>
        simp only [optHdr, hdrOptFresh]
        icases Hh with %Hph
        subst Hph
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        first
          | (isplitr
             · (ipureintro; intro _; simp [hdrOptSize, EtcdPb.optLenSize]; done)
             · itrivial)
          | (ipureintro; intro _; simp [hdrOptSize, EtcdPb.optLenSize]; done)
      | some h =>
        simp only [optHdr, hdrOptFresh]
        ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
        · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
        ihave #Hhg := txnRespSz_sub_hdr ph ps3 t h hh fr $$ Hsf
        ihave #Hhf := guardF_ite fr (hdrSize h) (hdrFresh ph h) $$ Hhg
        try wp_auto
        try simp only [decide_eq_false Hphn, Bool.not_false]
        try wp_auto
        wp_apply (wp_HdrSize ph h _ (fr && decide (hdrSize h < 2 ^ 63))) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        have hS' := hS
        rw [hh, txnRespSz_hdrSome] at hS'
        have hb : txnRespSize t < 2 ^ 63 → msgLen (hdrSize h) + 0 < 2 ^ 63 := fun hb => by omega
        iexists _
        iframe
        isplitr
        · ipureintro
          intro h'
          rw [txnRespSz_hdrSome]
          exact respOpSz_member k1 _ 0 (fun hs => Hk1 (by first | exact Or.inl rfl | exact Or.inr (guardFr (hcf rfl) hs)) hs) (hb h')
        · iapply (witF_of fr _ hcf (guardF (hdrSize h) (hdrFresh ph h)))
          isplitr [Hhfr]
          · iexact Hhg
          · iintro %h0
            first
              | exact absurd h0 (by decide)
              | (iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
  all_goals subst hcb
  -- `Succeeded`: its part, joined
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn2" ∷ ⌜txnRespSize t < 2 ^ 63 →
          sint.Z nv2 = (hdrOptSize t.header + txnBoolSize t.succeeded : Nat)⌝ ∗
        "Succeeded" ∷ l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦ t.succeeded) at next
      with [n m Succeeded] as ⟨%nv2, n, m, %Hn2, Succeeded⟩
    · cases hsb : t.succeeded
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        intro hb
        rw [Hn1 hb]; simp [txnBoolSize]
      · try wp_auto
        wp_apply wp_EncodeBool
        try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        intro hb
        simp only [txnRespSz_boolSize_true]
        exact txnRespSz_stepB nv1 _ (Hn1 hb) (by rw [hS, hsb] at hb; simp [txnBoolSize] at hb; omega)
  -- `Responses`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc3" ∷ ([∗list] q;e ∈ ps3.take j;t.responses.take j, respOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.responses.length⌝ ∗
        "%Hn3" ∷ ⌜txnRespSize t < 2 ^ 63 →
          sint.Z nv = ((hdrOptSize t.header + txnBoolSize t.succeeded) +
            ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn2 hb]; simp
    wp_for HI
    by_cases hj : j < t.responses.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ H3s'
      ihave #Hxf := txnRespSz_sub_resp ph ps3 t j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_RespOpSize p en _ fr hcf) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : (hdrOptSize t.header + txnBoolSize t.succeeded) +
          ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum + msgLen (respOpSize en) ≤
          txnRespSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (respOpSize c)) t.responses (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, respOpsSize_eq]
        omega
      isplitl [Hacc3 Hkwf]
      · iapply (accF_step (fun q e => respOpFresh (GF := GF) q e) ps3 t.responses j p en hp hen) $$ Hacc3
        iapply (witF_of fr _ hcf (respOpFresh p en))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0 | trivial)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnRespSz_loopStep nv kw _ _ _ _ Hn3 Hkw hle
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.responses.length := by omega
    subst hjl
    have e1 : ps3.take t.responses.length = ps3 := by rw [← Hll3, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn3
    iclear i e
    try wp_auto
  -- the unknown fields, then the cache
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : txnRespSize t < 2 ^ 63 → sint.Z M = txnRespSize t := by
      intro hb
      rw [hM, respOpSz_end nv us.len _ _ hul (Hn3 hb) (by rw [hS, respOpsSize_eq] at hb; omega), hS,
        respOpsSize_eq]
      push_cast; omega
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
    isplitl [state Header Succeeded Responses unknownFields sizeCache HUs HS3]
    · unfold txnRespOwnP
      iexists (etcdserverpb.TxnResponse.mk st ph t.succeeded s3 us _)
      isplitl [state Header Succeeded Responses unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh H3s
      isplitl [HS3]
      · iexists d3; iexact HS3
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · unfold txnRespSubFresh
      isplitl [Hhfr]
      · iexact Hhfr
      · iapply respOpsFresh_of
        iexact Hacc3


set_option maxHeartbeats 400000000 in
/-- `TxnResponse.PbModelSize.specHdrLent`: `txnRespSize_step`'s uncached walk, the header by its
`specLent`, each (frozen) element by `ResponseOp.PbModelSize.spec` uncached, the store by
`pbCacheSt_store_lent` over the whole lent reply (`txnRespLent_cells`). Not recursive. -/
theorem TxnResponse.PbModelSize.wp_proofHdrLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG)) :
    TxnResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) := by
  intro l t dqI dqR
  wp_start as Hlent
  iunfold txnRespLent at Hlent
  icases Hlent with ⟨%Hl, Hsubs, #Hpb, %Huf⟩
  iunfold txnRespSubsLent at Hsubs
  icases Hsubs with ⟨%ph, %s3, %ps3, #F1, #F2, #F3, #HS3, Hh, #H3s⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = t.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave #H3s' := respOpsRoC_to ps3 t.responses $$ H3s
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s'
  have hS := txnRespSize_eq t
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- `Header`: its part, joined
  wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
      "%Hn1" ∷ ⌜txnRespSize t < 2 ^ 63 → sint.Z nv1 = hdrOptSize t.header⌝ ∗
      "Hh" ∷ optHdrLent ph dqI dqR t.header ∗
      "cached" ∷ cached_ptr ↦ false) at next
    with [n m cached Hh] as ⟨%nv1, n, m, %Hn1, Hh, cached⟩
  · cases hh : t.header with
    | none =>
      simp only [optHdrLent]
      icases Hh with %Hph
      subst Hph
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      exact ⟨fun _ => by simp [hdrOptSize, EtcdPb.optLenSize], rfl⟩
    | some h =>
      simp only [optHdrLent]
      iunfold hdrLent at Hh
      icases Hh with ⟨%Hphn, Hhr⟩
      try wp_auto
      try simp only [decide_eq_false Hphn, Bool.not_false]
      try wp_auto
      wp_apply (wp_HdrSizeLent ph h dqI dqR) $$ [$Hpkg Hhr] as %k1 ⟨%Hk1, Hh⟩
      · iunfold hdrLent
        isplitr
        · ipureintro; exact Hphn
        iexact Hhr
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      have hS' := hS
      rw [hh, txnRespSz_hdrSome] at hS'
      have hb : txnRespSize t < 2 ^ 63 → msgLen (hdrSize h) + 0 < 2 ^ 63 := fun hb => by omega
      iexists _
      iframe
      ipureintro
      intro h'
      rw [txnRespSz_hdrSome]
      exact respOpSz_member k1 _ 0 Hk1 (hb h')
  -- `Succeeded`: its part, joined
  wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
      "%Hn2" ∷ ⌜txnRespSize t < 2 ^ 63 →
        sint.Z nv2 = (hdrOptSize t.header + txnBoolSize t.succeeded : Nat)⌝) at next
    with [n m] as ⟨%nv2, n, m, %Hn2⟩
  · cases hsb : t.succeeded
    · try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      rw [Hn1 hb]; simp [txnBoolSize]
    · try wp_auto
      wp_apply wp_EncodeBool
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      iexists _
      iframe
      ipureintro
      intro hb
      simp only [txnRespSz_boolSize_true]
      exact txnRespSz_stepB nv1 _ (Hn1 hb) (by rw [hS, hsb] at hb; simp [txnBoolSize] at hb; omega)
  -- `Responses`
  ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
      "e" ∷ e_ptr ↦ ev ∗
      "%Hj" ∷ ⌜j ≤ t.responses.length⌝ ∗
      "%Hn3" ∷ ⌜txnRespSize t < 2 ^ 63 →
        sint.Z nv = ((hdrOptSize t.header + txnBoolSize t.succeeded) +
          ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum : Nat)⌝ : IProp GF)
      $$ [i n e]
  · iexists 0, _, _
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    intro hb; rw [Hn2 hb]; simp
  wp_for HI
  by_cases hj : j < t.responses.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
    simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨en, hen⟩ : ∃ en, t.responses[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => respOpRoC (GF := GF) a b) hp hen $$ H3s'
    ihave #Hxf : iprop(if false = true then respOpFresh p en else True) $$ []
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 DFrac.discard p h0) as Hs
    · isplitr
      · iexact HS3
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    wp_apply (wp_RespOpSize p en false false (fun h => h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, -⟩
    try wp_auto
    wp_apply wp_SizeVarint
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _, p
    rw [hw]
    iframe
    have hle : (hdrOptSize t.header + txnBoolSize t.succeeded) +
        ((t.responses.take j).map fun c => msgLen (respOpSize c)).sum + msgLen (respOpSize en) ≤
        txnRespSize t := by
      have := txnSz_sum_take_le (fun c => msgLen (respOpSize c)) t.responses (j + 1)
      rw [txnSz_sum_take_succ _ _ j en hen] at this
      rw [hS, respOpsSize_eq]
      omega
    ipureintro
    refine ⟨hj, ?_⟩
    rw [txnSz_sum_take_succ _ _ j en hen]
    exact txnRespSz_loopStep nv kw _ _ _ _ Hn3 Hkw hle
  have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  have hjl : j = t.responses.length := by omega
  subst hjl
  rw [List.take_length] at Hn3
  iclear i e
  try wp_auto
  -- the unknown fields, then the cache
  wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : txnRespSize t < 2 ^ 63 → sint.Z M = txnRespSize t := by
      intro hb
      rw [hM, respOpSz_end nv us.len _ _ hul (Hn3 hb) (by rw [hS, respOpsSize_eq] at hb; omega), hS,
        respOpsSize_eq]
      push_cast; omega
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o'', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_lent etcdserverpb.TxnResponse l _ γ sc' o'' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) _ _ (txnRespLent_cells l dqI dqR t)
        $$ Ho [Hh] with ⟨HR, %o3, Ho⟩
    · iunfold txnRespLent
      isplitr
      · ipureintro; exact Hl
      isplitl
      · iunfold txnRespSubsLent
        iexists _, _, _
        iframe F1 F2 F3 HS3 Hh H3s
      isplitr
      · iexact Hpb
      · ipureintro; exact Huf
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o3; iframe
    imodintro
    wp_auto
    iapply HΦ
    iframe HR
    ipureintro; exact key

end proof

end EtcdGrove
end Perennial
