/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__PbModelSize.lean` and
`TxnRequest__PbModelSize.lean`, together (a recursive group, `etc/recursive-groups.txt`;
`notes/decisions.md`, "Mutually recursive functions: one proof module per recursive group"):
`RequestOp.PbModelSize` calls `TxnRequest.PbModelSize` on a transaction member, which calls
`RequestOp.PbModelSize` on each element of `Success`/`Failure`. Both frozen triples are proved for contents
of size below `N`, by induction on `N` (`size_joint`): a member's or an element's size is below its
parent's. Each level as `Compare`'s (the oneof's `switch`, joined) and `RangeResponse`'s (a range loop per
list, the running sum and, uncached, the elements' witnesses collected). The owned variants call the frozen
triples of their sub-messages (`RequestOp`'s member, `TxnRequest`'s elements), so they are not recursive.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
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

/-! ## The triples, one content at a time -/

/-- `RequestOp.PbModelSize.spec`'s triple at one content. -/
abbrev reqOpSizeT (l : Loc) (c : ReqOpC) (cached fr : Bool) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ reqOpRoC (GF := GF) l c ∗
      (if fr then reqOpFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜reqOpSize c < 2 ^ 63 → sint.Z n = reqOpSize c⌝ ∗
      (⌜cached = false ∧ reqOpSize c < 2 ^ 63⌝ -∗ reqOpFresh l c) }}

/-- `TxnRequest.PbModelSize.spec`'s triple at one content. -/
abbrev txnReqSizeT (l : Loc) (t : TxnReqC) (cached fr : Bool) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnReqRoC (GF := GF) l t ∗
      (if fr then txnReqFresh l t else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜txnReqSize t < 2 ^ 63 → sint.Z n = txnReqSize t⌝ ∗
      (⌜cached = false ∧ txnReqSize t < 2 ^ 63⌝ -∗ txnReqFresh l t) }}

/-! ## Freshness bookkeeping -/

instance reqOpSz_ite_persistent (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- **A sub-message's witness after its call**: under the parent's (`fr`), or from its uncached call. -/
theorem reqOpSz_fresh_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P]
    (S : Nat) (hS : S < 2 ^ 63) :
    (if fr then P else True) ∗ (⌜cached = false ∧ S < 2 ^ 63⌝ -∗ P) ⊢ P := by
  cases cached
  · iintro ⟨-, H⟩; iapply H; ipureintro; exact ⟨rfl, hS⟩
  · obtain rfl := hcf rfl
    simp only [↓reduceIte]
    iintro ⟨#H, -⟩; iexact H

/-- The parent's witness split: its own flag and its member's witness. -/
theorem reqOpSz_fresh_split (l : Loc) (c : ReqOpC) (iv : GoInterface) (fr : Bool) :
    (l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv : IProp GF) -∗ (if fr then reqOpFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.RequestOp l c.uf (reqOpSize c) else True) ∗
      (if fr then reqOpUFresh iv c.req else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #HR #Hf
    ihave ⟨#A, #B⟩ := reqOpFresh_member l c iv $$ HR Hf
    iframe A B

theorem reqOpSz_get_range (iv : GoInterface) (r : RangeReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyR #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.range r)) else True) -∗ (if fr then rangeReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_put (iv : GoInterface) (r : PutReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyP #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestPut, go!"RequestPut"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.put r)) else True) -∗ (if fr then putReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_delRange (iv : GoInterface) (r : DelRangeReqC) (w q : Loc)
    (hiv : iv = interface.mkOk reqOpTyD #w) (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.delRange r)) else True) -∗
      (if fr then delRangeReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem reqOpSz_get_txn (iv : GoInterface) (t : TxnReqC) (w q : Loc) (hiv : iv = interface.mkOk reqOpTyT #w)
    (fr : Bool) :
    (w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q : IProp GF) -∗
      (if fr then reqOpUFresh iv (some (.txn t)) else True) -∗ (if fr then txnReqFresh q t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, reqOpUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

/-! ## The running sum's steps -/

/-- A member's record added to an empty sum. -/
theorem reqOpSz_member (k : w64) (S U : Nat) (hk : S < 2 ^ 63 → sint.Z k = S) (hb : msgLen S + U < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = msgLen S := by
  have hS : S < 2 ^ 63 := by have := msgLen_gt S; omega
  have := sizeStep (W64 0) k 0 S rfl (hk hS) (by unfold msgLen at hb; omega)
  rw [this]; unfold msgLen; omega

/-- The unknown fields added. -/
theorem reqOpSz_end (nv L : w64) (A U : Nat) (hL : uint.nat L = U) (hn : sint.Z nv = A) (hb : A + U < 2 ^ 63) :
    sint.Z (nv + L) = A + U := by
  rw [models_lab.pbcodec.w64OfNat L U hL]
  exact sizeAdd nv A U hn hb

set_option goose.wp.extras true

/-! ## `RequestOp`, frozen, below `N + 1`, over `TxnRequest`'s below `N` -/

set_option maxHeartbeats 400000000 in
theorem reqOpSize_step
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (N : Nat)
    (IH : ∀ (l : Loc) (t : TxnReqC) (cached fr : Bool), txnReqSize t < N → (cached = true → fr = true) →
      txnReqSizeT (GF := GF) (hG := hG) l t cached fr) :
    ∀ (l : Loc) (c : ReqOpC) (cached fr : Bool), reqOpSize c < N + 1 → (cached = true → fr = true) →
      reqOpSizeT (GF := GF) (hG := hG) l c cached fr := by
  intro l c cached fr hN hcf
  unfold reqOpSizeT
  rcases c with ⟨o, u⟩
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := reqOpRoC_cells l ⟨o, u⟩ $$ Hro
  simp only [reqOpRoC]
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, %Huf⟩
  ihave ⟨Hpf, #Hmf⟩ := reqOpSz_fresh_split l ⟨o, u⟩ iv fr $$ HR Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.RequestOp l u (reqOpSize ⟨o, u⟩) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : reqOpSize ⟨o, u⟩ = reqOpUSize o + u.length := reqOpSize_eq _
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o', Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.RequestOp l u γ sc o' (reqOpSize ⟨o, u⟩) fr $$ Ho Hset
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
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜reqOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = reqOpUSize o⌝ ∗
        "Hmo" ∷ (⌜reqOpSize ⟨o, u⟩ < 2 ^ 63⌝ -∗ reqOpUFresh iv o) ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv)) at next
      with [n m cached] as ⟨%nv1, n, m, %Hn1, Hmo, cached⟩
    rcases o with _ | (r | r | r | t)
    · simp only [reqOpURo]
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
      · iintro -; simp only [reqOpUFresh]; itrivial
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_range iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_RangeSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.range r), u⟩ < 2 ^ 63, msgLen (rangeReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (rangeReqFresh q r) (rangeReqSize r)
          (by have := hb h; have := msgLen_gt (rangeReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_put iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_PutSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.put r), u⟩ < 2 ^ 63, msgLen (putReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (putReqFresh q r) (putReqSize r)
          (by have := hb h; have := msgLen_gt (putReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_delRange iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_DelRangeSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.delRange r), u⟩ < 2 ^ 63,
          msgLen (delRangeReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (delRangeReqFresh q r) (delRangeReqSize r)
          (by have := hb h; have := msgLen_gt (delRangeReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_txn iv t w q hiv fr $$ HW Hmf
      subst hiv
      have hlt : txnReqSize t < N := by
        have := msgLen_gt (txnReqSize t); simp only [reqOpSize] at hN; omega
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
      have hb : ∀ hb : reqOpSize ⟨some (.txn t), u⟩ < 2 ^ 63, msgLen (txnReqSize t) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length Hk (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (txnReqFresh q t) (txnReqSize t)
          (by have := hb h; have := msgLen_gt (txnReqSize t); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : reqOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = reqOpSize ⟨o, u⟩ := by
      intro hb
      rw [hM, reqOpSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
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
    imod pbCacheSt_store_set etcdserverpb.RequestOp l _ γ sc' o'' _ _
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
        | (rw [reqOpFresh_eq]
           isplitl [Hrf]
           · unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact Hc.2
           iexists iv
           iframe HR
           iapply Hmo; ipureintro; exact Hc.2)

/-! ## `TxnRequest`, frozen, below `N + 1`, over `RequestOp`'s below `N` -/

theorem txnSz_sum_take_succ {α : Type} (f : α → Nat) (xs : List α) (j : Nat) (x : α) (hx : xs[j]? = some x) :
    ((xs.take (j + 1)).map f).sum = ((xs.take j).map f).sum + f x := by
  rw [List.take_add_one, hx]
  simp

theorem txnSz_sum_take_le {α : Type} (f : α → Nat) (xs : List α) (j : Nat) :
    ((xs.take j).map f).sum ≤ (xs.map f).sum := by
  conv => rhs; rw [← List.take_append_drop j xs]
  rw [List.map_append, List.sum_append]; omega

theorem txnSz_sum_take_length {α : Type} (f : α → Nat) (xs : List α) :
    ((xs.take xs.length).map f).sum = (xs.map f).sum := by
  rw [List.take_length]

/-- One element's record added to the running sum. -/
theorem txnSz_loopStep (nv kw : w64) (A B s T : Nat) (hn : T < 2 ^ 63 → sint.Z nv = (A + B : Nat))
    (hk : s < 2 ^ 63 → sint.Z kw = s) (hle : A + B + msgLen s ≤ T) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) = (A + (B + msgLen s) : Nat) := by
  intro hT
  have hs : s < 2 ^ 63 := by have := msgLen_gt s; omega
  rw [sizeStep nv kw (A + B) s (hn hT) (hk hs) (by unfold msgLen at hle; omega)]
  unfold msgLen; push_cast; omega

/-- An element's witness after its call, under the size bound. -/
theorem txnSz_fresh_of (fr cached : Bool) (hcf : cached = true → fr = true) (P : IProp GF) [Persistent P]
    (S T : Nat) (hST : T < 2 ^ 63 → S < 2 ^ 63) :
    (if fr then P else True) ∗ (⌜cached = false ∧ S < 2 ^ 63⌝ -∗ P) ⊢ ⌜T < 2 ^ 63⌝ -∗ P := by
  iintro H %hT
  iapply (reqOpSz_fresh_of fr cached hcf P S (hST hT)) $$ H

/-- The parent's witness split: its own flag and its elements' witnesses. -/
theorem txnSz_fresh_split (l : Loc) (t : TxnReqC) (s1 s2 s3 : GoSlice) (ps1 ps2 ps3 : List Loc) (fr : Bool) :
    (l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 : IProp GF) -∗ s1 ↦*□ ps1 -∗
      l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 -∗ s2 ↦*□ ps2 -∗
      l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 -∗ s3 ↦*□ ps3 -∗ (if fr then txnReqFresh l t else True) -∗
      (if fr then pbFresh etcdserverpb.TxnRequest l t.uf (txnReqSize t) else True) ∗
      (if fr then txnReqSubFresh ps1 ps2 ps3 t else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #A1 #A2 #B1 #B2 #C1 #C2 #Hf
    ihave ⟨#A, #B⟩ := txnReqFresh_elems l t s1 s2 s3 ps1 ps2 ps3 $$ A1 A2 B1 B2 C1 C2 Hf
    iframe A B

theorem txnSz_sub_cmp (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : CmpC)
    (hp : ps1[j]? = some p) (he : t.compare[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then cmpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨#H, -⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpFresh (GF := GF) a b) hp he)
    iexact H

theorem txnSz_sub_succ (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : ReqOpC)
    (hp : ps2[j]? = some p) (he : t.success[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then reqOpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨-, #H, -⟩
    ihave #H' := reqOpsFresh_to ps2 t.success $$ H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpFresh (GF := GF) a b) hp he)
    iexact H'

theorem txnSz_sub_fail (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (j : Nat) (p : Loc) (e : ReqOpC)
    (hp : ps3[j]? = some p) (he : t.failure[j]? = some e) (fr : Bool) :
    (if fr then txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢ (if fr then reqOpFresh p e else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold txnReqSubFresh
    iintro ⟨-, -, #H⟩
    ihave #H' := reqOpsFresh_to ps3 t.failure $$ H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpFresh (GF := GF) a b) hp he)
    iexact H'

/-- The collected witnesses, one element more. -/
theorem txnSz_acc_step {α : Type} (Fr : Loc → α → IProp GF) (ps : List Loc) (xs : List α) (j : Nat) (p : Loc)
    (x : α) (P : Prop) (hp : ps[j]? = some p) (hx : xs[j]? = some x) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;xs.take j, Fr q e) -∗ (⌜P⌝ -∗ Fr p x) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);xs.take (j + 1), Fr q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hx]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem txnSz_elem_lt (xs : List ReqOpC) (j : Nat) (x : ReqOpC) (hx : xs[j]? = some x) (T N : Nat)
    (hT : reqOpsSize xs ≤ T) (hN : T < N + 1) : reqOpSize x < N := by
  have h1 := reqOpsSize_mem_le (List.mem_of_getElem? hx)
  have h2 := msgLen_gt (reqOpSize x)
  omega

set_option maxHeartbeats 400000000 in
theorem txnReqSize_step
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))
    (N : Nat)
    (IH : ∀ (l : Loc) (c : ReqOpC) (cached fr : Bool), reqOpSize c < N → (cached = true → fr = true) →
      reqOpSizeT (GF := GF) (hG := hG) l c cached fr) :
    ∀ (l : Loc) (t : TxnReqC) (cached fr : Bool), txnReqSize t < N + 1 → (cached = true → fr = true) →
      txnReqSizeT (GF := GF) (hG := hG) l t cached fr := by
  intro l t cached fr hN hcf
  unfold txnReqSizeT
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := txnReqRoC_cells l t $$ Hro
  rw [txnReqRoC_eq]
  iunfold txnReqSubs at Hro
  icases Hro with ⟨%Hl, ⟨⟨%s1, %ps1, #F1, #HS1, #H1s⟩, ⟨%s2, %ps2, #F2, #HS2, #H2s⟩, ⟨%s3, %ps3, #F3, #HS3, #H3s⟩⟩,
    #Hpb, %Huf⟩
  ihave ⟨Hpf, #Hsf⟩ := txnSz_fresh_split l t s1 s2 s3 ps1 ps2 ps3 fr $$ F1 HS1 F2 HS2 F3 HS3 Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.TxnRequest l t.uf (txnReqSize t) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = t.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave #H2s' := reqOpsRoC_to ps2 t.success $$ H2s
  ihave #H3s' := reqOpsRoC_to ps3 t.failure $$ H3s
  ihave %Hll1 := BigSepL2.bigSepL2_length $$ H1s
  ihave %Hll2 := BigSepL2.bigSepL2_length $$ H2s'
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s'
  have hS := txnReqSize_eq t
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o', Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.TxnRequest l t.uf γ sc o' (txnReqSize t) fr $$ Ho Hset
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
  -- `Compare`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps1.take j;t.compare.take j, cmpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.compare.length⌝ ∗
        "%Hn" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = (0 + ((t.compare.take j).map fun c => msgLen (cmpSize c)).sum : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro _; simp
    wp_for HI
    by_cases hj : j < t.compare.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps1[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.compare[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpRoC (GF := GF) a b) hp hen $$ H1s
      ihave #Hxf := txnSz_sub_cmp ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) s1 (sint.Z (W64 (j : Int))) ps1 DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS1
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_CmpSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : 0 + ((t.compare.take j).map fun c => msgLen (cmpSize c)).sum + msgLen (cmpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (cmpSize c)) t.compare (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        omega
      isplitl [Hacc Hkwf]
      · iapply (txnSz_acc_step (fun q e => cmpFresh (GF := GF) q e) ps1 t.compare j p en _ hp hen) $$ Hacc
        iapply (txnSz_fresh_of fr _ hcf (cmpFresh p en) (cmpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (cmpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw 0 _ _ _ Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (hcf rfl)) hb) hle
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.compare.length := by omega
    subst hjl
    have e1 : ps1.take t.compare.length = ps1 := by rw [← Hll1, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn
    iclear i e
    try wp_auto
  -- `Success`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc2" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps2.take j;t.success.take j, reqOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.success.length⌝ ∗
        "%Hn2" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = ((0 + (t.compare.map fun c => msgLen (cmpSize c)).sum) + ((t.success.take j).map fun c => msgLen (reqOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn hb]; simp
    wp_for HI
    by_cases hj : j < t.success.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hsl2.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps2[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.success[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H2s'
      ihave #Hxf := txnSz_sub_succ ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      have hlt : reqOpSize en < N := txnSz_elem_lt t.success j en hen (txnReqSize t) N (by rw [hS]; omega) hN
      wp_apply (wp_load_slice_index (V := Loc) s2 (sint.Z (W64 (j : Int))) ps2 DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS2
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
      have hle : (0 + (t.compare.map fun c => msgLen (cmpSize c)).sum) + ((t.success.take j).map fun c => msgLen (reqOpSize c)).sum + msgLen (reqOpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (reqOpSize c)) t.success (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, reqOpsSize_eq, reqOpsSize_eq]
        omega
      isplitl [Hacc2 Hkwf]
      · iapply (txnSz_acc_step (fun q e => reqOpFresh (GF := GF) q e) ps2 t.success j p en _ hp hen) $$ Hacc2
        iapply (txnSz_fresh_of fr _ hcf (reqOpFresh p en) (reqOpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (reqOpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw _ _ _ _ Hn2 Hkw hle
    have hc := rangeIdx_end j s2.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.success.length := by omega
    subst hjl
    have e1 : ps2.take t.success.length = ps2 := by rw [← Hll2, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn2
    iclear i e
    try wp_auto
  -- `Failure`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc3" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps3.take j;t.failure.take j, reqOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.failure.length⌝ ∗
        "%Hn3" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = ((0 + (t.compare.map fun c => msgLen (cmpSize c)).sum + (t.success.map fun c => msgLen (reqOpSize c)).sum) + ((t.failure.take j).map fun c => msgLen (reqOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn2 hb]; simp
    wp_for HI
    by_cases hj : j < t.failure.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.failure[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H3s'
      ihave #Hxf := txnSz_sub_fail ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      have hlt : reqOpSize en < N := txnSz_elem_lt t.failure j en hen (txnReqSize t) N (by rw [hS]; omega) hN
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
      have hle : (0 + (t.compare.map fun c => msgLen (cmpSize c)).sum + (t.success.map fun c => msgLen (reqOpSize c)).sum) + ((t.failure.take j).map fun c => msgLen (reqOpSize c)).sum + msgLen (reqOpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (reqOpSize c)) t.failure (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, reqOpsSize_eq, reqOpsSize_eq]
        omega
      isplitl [Hacc3 Hkwf]
      · iapply (txnSz_acc_step (fun q e => reqOpFresh (GF := GF) q e) ps3 t.failure j p en _ hp hen) $$ Hacc3
        iapply (txnSz_fresh_of fr _ hcf (reqOpFresh p en) (reqOpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (reqOpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw _ _ _ _ Hn3 Hkw hle
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.failure.length := by omega
    subst hjl
    have e1 : ps3.take t.failure.length = ps3 := by rw [← Hll3, List.take_length]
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
    have key : txnReqSize t < 2 ^ 63 → sint.Z M = txnReqSize t := by
      intro hb
      rw [hM, reqOpSz_end nv us.len _ _ hul (Hn3 hb) (by rw [hS, reqOpsSize_eq, reqOpsSize_eq] at hb; omega), hS,
        reqOpsSize_eq, reqOpsSize_eq]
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
    imod pbCacheSt_store_set etcdserverpb.TxnRequest l _ γ sc' o'' _ _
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
        | (rw [txnReqFresh_eq]
           isplitl [Hrf]
           · unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact Hc.2
           isplitl [Hacc]
           · iexists s1, ps1
             iframe F1 HS1
             iapply Hacc; ipureintro; exact Hc.2
           isplitl [Hacc2]
           · iexists s2, ps2
             iframe F2 HS2
             iapply reqOpsFresh_of
             iapply Hacc2; ipureintro; exact Hc.2
           · iexists s3, ps3
             iframe F3 HS3
             iapply reqOpsFresh_of
             iapply Hacc3; ipureintro; exact Hc.2)


/-! ## The group, by induction on the size -/

section joint
variable
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize in
/-- **Both frozen triples, for contents of size below `N`** (by induction on `N`). -/
private theorem size_joint : ∀ N : Nat,
    (∀ (l : Loc) (c : ReqOpC) (cached fr : Bool), reqOpSize c < N → (cached = true → fr = true) →
      reqOpSizeT (GF := GF) (hG := hG) l c cached fr) ∧
    (∀ (l : Loc) (t : TxnReqC) (cached fr : Bool), txnReqSize t < N → (cached = true → fr = true) →
      txnReqSizeT (GF := GF) (hG := hG) l t cached fr)
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 =>
    ⟨reqOpSize_step wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize N
        (size_joint N).2,
     txnReqSize_step wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_CmpSize N (size_joint N).1⟩

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize in
theorem RequestOp.PbModelSize.wp_proof : RequestOp.PbModelSize.spec (GF := GF) (hG := hG) :=
  fun l c cached fr hcf =>
    (size_joint wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize
      (reqOpSize c + 1)).1 l c cached fr (Nat.lt_succ_self _) hcf

include wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize in
theorem TxnRequest.PbModelSize.wp_proof : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  fun l t cached fr hcf =>
    (size_joint wp_SizeVarint wp_LoadInt32 wp_StoreInt32 wp_RangeSize wp_PutSize wp_DelRangeSize wp_CmpSize
      (txnReqSize t + 1)).2 l t cached fr (Nat.lt_succ_self _) hcf

end joint

/-- The owned call's freshness premise split: the cache's value and the member's witness. -/
theorem reqOpSz_ownPre_split (sc : w32) (iv : GoInterface) (c : ReqOpC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (reqOpSize c)⌝ ∗ reqOpUFresh (GF := GF) iv c.req else True) ⊢
      ⌜cached = true → sc = cacheStore (reqOpSize c)⌝ ∗ (if cached then reqOpUFresh iv c.req else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem RequestOp.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_PutSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_DelRangeSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_TxnSize : TxnRequest.PbModelSize.spec (GF := GF) (hG := hG)) :
    RequestOp.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc iv cached
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hmf0⟩ := reqOpSz_ownPre_split sc iv ⟨o, u⟩ cached $$ Hpre
  obtain ⟨fr, hfr⟩ : ∃ fr : Bool, fr = cached := ⟨cached, rfl⟩
  have hcf : cached = true → fr = true := fun h => hfr ▸ h
  ihave #Hmf : (if fr = true then reqOpUFresh iv o else True) $$ []
  · rw [hfr]; iexact Hmf0
  iclear Hmf0
  iunfold reqOpOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
  obtain ⟨hiv, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat sv.unknownFields'.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : reqOpSize ⟨o, u⟩ = reqOpUSize o + u.length := reqOpSize_eq _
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
    · unfold reqOpOwnP
      iexists (etcdserverpb.RequestOp.mk st iv us _)
      isplitl [state Request unknownFields sizeCache]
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
    · iintro %_
      subst hfr
      simp only [↓reduceIte]
      iexact Hmf
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜reqOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = reqOpUSize o⌝ ∗
        "Hmo" ∷ (⌜reqOpSize ⟨o, u⟩ < 2 ^ 63⌝ -∗ reqOpUFresh iv o) ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
        "Request" ∷ l.[etcdserverpb.RequestOp, go!"Request"] ↦ iv) at next
      with [n m cached Request] as ⟨%nv1, n, m, %Hn1, Hmo, cached, Request⟩
    rcases o with _ | (r | r | r | t)
    · simp only [reqOpURo]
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
      · iintro -; simp only [reqOpUFresh]; itrivial
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_range iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_RangeSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.range r), u⟩ < 2 ^ 63, msgLen (rangeReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (rangeReqFresh q r) (rangeReqSize r)
          (by have := hb h; have := msgLen_gt (rangeReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_put iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_PutSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.put r), u⟩ < 2 ^ 63, msgLen (putReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (putReqFresh q r) (putReqSize r)
          (by have := hb h; have := msgLen_gt (putReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_delRange iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_DelRangeSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : reqOpSize ⟨some (.delRange r), u⟩ < 2 ^ 63,
          msgLen (delRangeReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (delRangeReqFresh q r) (delRangeReqSize r)
          (by have := hb h; have := msgLen_gt (delRangeReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [reqOpURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := reqOpSz_get_txn iv t w q hiv fr $$ HW Hmf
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
      have hb : ∀ hb : reqOpSize ⟨some (.txn t), u⟩ < 2 ^ 63, msgLen (txnReqSize t) + u.length < 2 ^ 63 :=
        fun hb => by simp only [reqOpSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact reqOpSz_member k _ u.length Hk (hb h)
      · iintro %h
        iunfold reqOpUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (txnReqFresh q t) (txnReqSize t)
          (by have := hb h; have := msgLen_gt (txnReqSize t); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : reqOpSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = reqOpSize ⟨o, u⟩ := by
      intro hb
      rw [hM, reqOpSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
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
    isplitl [state Request unknownFields sizeCache HUs]
    · unfold reqOpOwnP
      iexists (etcdserverpb.RequestOp.mk st iv us _)
      isplitl [state Request unknownFields sizeCache]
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
theorem txnSz_ownPre_split (sc : w32) (ps1 ps2 ps3 : List Loc) (t : TxnReqC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (txnReqSize t)⌝ ∗ txnReqSubFresh (GF := GF) ps1 ps2 ps3 t else True) ⊢
      ⌜cached = true → sc = cacheStore (txnReqSize t)⌝ ∗
        (if cached then txnReqSubFresh ps1 ps2 ps3 t else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem TxnRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_CmpSize : Compare.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ReqOpSize : RequestOp.PbModelSize.spec (GF := GF) (hG := hG)) :
    TxnRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l t sc s1 s2 s3 ps1 ps2 ps3 cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf0⟩ := txnSz_ownPre_split sc ps1 ps2 ps3 t cached $$ Hpre
  obtain ⟨fr, hfr⟩ : ∃ fr : Bool, fr = cached := ⟨cached, rfl⟩
  have hcf : cached = true → fr = true := fun h => hfr ▸ h
  ihave #Hsf : (if fr = true then txnReqSubFresh ps1 ps2 ps3 t else True) $$ []
  · rw [hfr]; iexact Hsf0
  iclear Hsf0
  iunfold txnReqOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, ⟨%d1, HS1⟩, #H1s, ⟨%d2, HS2⟩, #H2s, ⟨%d3, HS3⟩, #H3s, ⟨%du, HUs⟩⟩
  obtain ⟨h1, h2, h3, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat sv.unknownFields'.len = t.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HS1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hsl3 := ownSlice_len _ _ _ $$ HS3
  ihave #H2s' := reqOpsRoC_to ps2 t.success $$ H2s
  ihave #H3s' := reqOpsRoC_to ps3 t.failure $$ H3s
  ihave %Hll1 := BigSepL2.bigSepL2_length $$ H1s
  ihave %Hll2 := BigSepL2.bigSepL2_length $$ H2s'
  ihave %Hll3 := BigSepL2.bigSepL2_length $$ H3s'
  have hS := txnReqSize_eq t
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, SL1, SL2, SL3, us, S⟩
  simp only at h1 h2 h3 hsc hul ⊢
  subst SL1 SL2 SL3 S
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
    · unfold txnReqOwnP
      iexists (etcdserverpb.TxnRequest.mk st s1 s2 s3 us _)
      isplitl [state Compare Success Failure unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe H1s H2s H3s
      isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HS2]
      · iexists d2; iexact HS2
      isplitl [HS3]
      · iexists d3; iexact HS3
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
    · iintro %_
      subst hfr
      simp only [↓reduceIte]
      iexact Hsf
  -- `Compare`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps1.take j;t.compare.take j, cmpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.compare.length⌝ ∗
        "%Hn" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = (0 + ((t.compare.take j).map fun c => msgLen (cmpSize c)).sum : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro _; simp
    wp_for HI
    by_cases hj : j < t.compare.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps1[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.compare[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => cmpRoC (GF := GF) a b) hp hen $$ H1s
      ihave #Hxf := txnSz_sub_cmp ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) s1 (sint.Z (W64 (j : Int))) ps1 d1 p h0) $$ [HS1] as HS1
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_CmpSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : 0 + ((t.compare.take j).map fun c => msgLen (cmpSize c)).sum + msgLen (cmpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (cmpSize c)) t.compare (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        omega
      isplitl [Hacc Hkwf]
      · iapply (txnSz_acc_step (fun q e => cmpFresh (GF := GF) q e) ps1 t.compare j p en _ hp hen) $$ Hacc
        iapply (txnSz_fresh_of fr _ hcf (cmpFresh p en) (cmpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (cmpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw 0 _ _ _ Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (hcf rfl)) hb) hle
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.compare.length := by omega
    subst hjl
    have e1 : ps1.take t.compare.length = ps1 := by rw [← Hll1, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn
    iclear i e
    try wp_auto
  -- `Success`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc2" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps2.take j;t.success.take j, reqOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.success.length⌝ ∗
        "%Hn2" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = ((0 + (t.compare.map fun c => msgLen (cmpSize c)).sum) + ((t.success.take j).map fun c => msgLen (reqOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn hb]; simp
    wp_for HI
    by_cases hj : j < t.success.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hsl2.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps2[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.success[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H2s'
      ihave #Hxf := txnSz_sub_succ ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) s2 (sint.Z (W64 (j : Int))) ps2 d2 p h0) $$ [HS2] as HS2
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en _ fr hcf) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : (0 + (t.compare.map fun c => msgLen (cmpSize c)).sum) + ((t.success.take j).map fun c => msgLen (reqOpSize c)).sum + msgLen (reqOpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (reqOpSize c)) t.success (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, reqOpsSize_eq, reqOpsSize_eq]
        omega
      isplitl [Hacc2 Hkwf]
      · iapply (txnSz_acc_step (fun q e => reqOpFresh (GF := GF) q e) ps2 t.success j p en _ hp hen) $$ Hacc2
        iapply (txnSz_fresh_of fr _ hcf (reqOpFresh p en) (reqOpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (reqOpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw _ _ _ _ Hn2 Hkw hle
    have hc := rangeIdx_end j s2.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.success.length := by omega
    subst hjl
    have e1 : ps2.take t.success.length = ps2 := by rw [← Hll2, List.take_length]
    rw [e1, List.take_length]
    rw [List.take_length] at Hn2
    iclear i e
    try wp_auto
  -- `Failure`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc3" ∷ (⌜txnReqSize t < 2 ^ 63⌝ -∗ [∗list] q;e ∈ ps3.take j;t.failure.take j, reqOpFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ t.failure.length⌝ ∗
        "%Hn3" ∷ ⌜txnReqSize t < 2 ^ 63 →
          sint.Z nv = ((0 + (t.compare.map fun c => msgLen (cmpSize c)).sum + (t.success.map fun c => msgLen (reqOpSize c)).sum) + ((t.failure.take j).map fun c => msgLen (reqOpSize c)).sum : Nat)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb; rw [Hn2 hb]; simp
    wp_for HI
    by_cases hj : j < t.failure.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s3.len Hsl3.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps3[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, t.failure[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => reqOpRoC (GF := GF) a b) hp hen $$ H3s'
      ihave #Hxf := txnSz_sub_fail ps1 ps2 ps3 t j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) s3 (sint.Z (W64 (j : Int))) ps3 d3 p h0) $$ [HS3] as HS3
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_ReqOpSize p en _ fr hcf) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hle : (0 + (t.compare.map fun c => msgLen (cmpSize c)).sum + (t.success.map fun c => msgLen (reqOpSize c)).sum) + ((t.failure.take j).map fun c => msgLen (reqOpSize c)).sum + msgLen (reqOpSize en) ≤
          txnReqSize t := by
        have := txnSz_sum_take_le (fun c => msgLen (reqOpSize c)) t.failure (j + 1)
        rw [txnSz_sum_take_succ _ _ j en hen] at this
        rw [hS, reqOpsSize_eq, reqOpsSize_eq]
        omega
      isplitl [Hacc3 Hkwf]
      · iapply (txnSz_acc_step (fun q e => reqOpFresh (GF := GF) q e) ps3 t.failure j p en _ hp hen) $$ Hacc3
        iapply (txnSz_fresh_of fr _ hcf (reqOpFresh p en) (reqOpSize en) (txnReqSize t)
          (fun h => by have := msgLen_gt (reqOpSize en); omega))
        isplitr [Hkwf]
        · iexact Hxf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkwf; ipureintro; first | exact h0.2 | exact ⟨rfl, h0.2⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      rw [txnSz_sum_take_succ _ _ j en hen]
      exact txnSz_loopStep nv kw _ _ _ _ Hn3 Hkw hle
    have hc := rangeIdx_end j s3.len Hsl3.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = t.failure.length := by omega
    subst hjl
    have e1 : ps3.take t.failure.length = ps3 := by rw [← Hll3, List.take_length]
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
    have key : txnReqSize t < 2 ^ 63 → sint.Z M = txnReqSize t := by
      intro hb
      rw [hM, reqOpSz_end nv us.len _ _ hul (Hn3 hb) (by rw [hS, reqOpsSize_eq, reqOpsSize_eq] at hb; omega), hS,
        reqOpsSize_eq, reqOpsSize_eq]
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
    isplitl [state Compare Success Failure unknownFields sizeCache HUs HS1 HS2 HS3]
    · unfold txnReqOwnP
      iexists (etcdserverpb.TxnRequest.mk st s1 s2 s3 us _)
      isplitl [state Compare Success Failure unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe H1s H2s H3s
      isplitl [HS1]
      · iexists d1; iexact HS1
      isplitl [HS2]
      · iexists d2; iexact HS2
      isplitl [HS3]
      · iexists d3; iexact HS3
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · iintro %Hc
      unfold txnReqSubFresh
      isplitl [Hacc]
      · iapply Hacc; ipureintro; exact Hc
      isplitl [Hacc2]
      · iapply reqOpsFresh_of
        iapply Hacc2; ipureintro; exact Hc
      · iapply reqOpsFresh_of
        iapply Hacc3; ipureintro; exact Hc

end proof

end EtcdGrove
end Perennial
