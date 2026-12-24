/-
**The leasing library's rights to send, from the ledger's** (`ledgerRight`, `InvLeaseRight.lean`): what `NewKV`, `Put`,
`Delete` and `Commit` ask of a KV that keeps the ledger. Lean-first (no Rocq counterpart).

* `ledgerRight_own` (`leasingOwn_free`): `NewKV`'s premise.
* `keyWrites_free`, `deleteWrites_free`: a `Put` or `Delete` of a leased key by a client whose token of it says `none`
  (`tokGuard_none`), and of any other key; a range delete only if it covers no tracked key.
* `lkvSends_ledger`: these as the right `Put` and `Delete` take.
* `commitRight_ledger`: `Commit` by the holders of the tracked keys the transaction may change, which come back
  (`leaseHeld`) with the answer.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRight
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingCommitLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI Iris.ProofMode mvcc txn client go_etcd_io.etcd.client.v3.leasing

set_option linter.unusedSectionVars false

section shapes
variable [GooseExts]

/-- What leasing sends of its own changes no data key while it is leased. -/
theorem leasingOwn_free {pfx k : GoString} (hk : LeasingDataKey pfx k) {t : TxnModel} (h : leasingOwn pfx t) :
    txnFree pfx k t := by
  cases h with
  | acquire k' id o => exact acquireTxn_free hk k' id o
  | modify _ _ _ _ hu => exact hu.elim
  | revoke k' top g hr =>
    rcases hr with ⟨o, rfl, -⟩ | ⟨-, hu⟩
    · exact modify_other_free (by simp [opSkips]) _ _ (revokeElse_skip hk k' _)
    · exact hu.elim
  | deleteRange k' e m he hu => exact (hu (opDeleteModel k' [withRangeM e]) (by simp [op_simps]) (by simp [op_simps]) (by simp [op_simps])).elim
  | rescind k' g => exact rescind_free hk k' _
  | user _ _ _ hu => exact hu.elim

/-- **A key's write is free** for the tracked key `k`: it leaves `k` alone, or it is of `k`, guarded at most at `1`. -/
theorem keyWrites_free {pfx k k' : GoString} {top : TxnOp} {G : GoString → w64 → Prop} {t : TxnModel}
    (hk : LeasingDataKey pfx k) (hs : k' ≠ k → opSkips k top) (hG : ∀ g, k' = k → G k' g → sint.Z g ≤ 1)
    (h : keyWrites pfx k' top G t) : txnFree pfx k t := by
  obtain ⟨g, hg, rfl | rfl⟩ := h <;> by_cases hkk : k' = k
  · subst hkk; exact modify_absent_free (hG g rfl hg) _ trivial
  · exact modify_other_free (hs hkk) _ _ trivial
  · subst hkk; exact modify_absent_free (hG g rfl hg) _ (revokeElse_skip hk k' _)
  · exact modify_other_free (hs hkk) _ _ (revokeElse_skip hk k' _)

/-- A write of the key `k'` alone leaves another key alone (`keyWrites_free`'s premise). -/
theorem writesKey_skips {k k' : GoString} {top : TxnOp} (h : writesKey k' top) (hne : k' ≠ k) : opSkips k top := by
  cases top <;> simp only [writesKey, opTarget, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case delete o =>
    obtain ⟨rfl, he⟩ := h
    simp [opSkips, Perennial.EtcdGrove.inRange, he, Ne.symm hne]
  all_goals
    obtain ⟨rfl, -⟩ := h
    simpa [opSkips] using hne

/-- **What a delete sends is free** for `k`, if `k` is not in the range, or is the one key named and the guards hold only
without a lease record. A range delete's guard may be at any revision, so one that covers a leased key is not free. -/
theorem deleteWrites_free {pfx k : GoString} {o : OpFull} {G : GoString → w64 → Prop} {t : TxnModel}
    (hk : LeasingDataKey pfx k)
    (hG : Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k = true →
      o.base.rangeEnd = [] ∧ ∀ g, G o.key g → sint.Z g ≤ 1)
    (h : deleteWrites pfx o G t) : txnFree pfx k t := by
  rcases h with ⟨he, h⟩ | ⟨he, m, rfl⟩
  · refine keyWrites_free hk (writesKey_skips (by simp only [writesKey, opTarget, he])) (fun g hkk hg => (hG ?_).2 g hg) h
    simp [Perennial.EtcdGrove.inRange, he, hkk]
  · have hr : Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k = false := by
      cases h : Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k with
      | false => rfl
      | true => exact absurd (hG h).1 he
    have h1 : (rangeDeleteOp o.key o.base.rangeEnd).key = o.key := by simp [rangeDeleteOp, op_simps]
    have h2 : (rangeDeleteOp o.key o.base.rangeEnd).base.rangeEnd = o.base.rangeEnd := by simp [rangeDeleteOp, op_simps]
    refine ⟨by simp [drpcTxn, opsSkip], Or.inl ?_⟩
    simp only [drpcTxn, opsSkip, opSkips, h1, h2, hr, _root_.and_true]

theorem txnWrote_gets (r : w64) (s : List EtcdKv) (fs : List OpFull) :
    txnWrote (runOps r s (fs.map TxnOp.get)).2 = false := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have := ih s
    simp only [txnWrote] at this
    simp only [List.map_cons, runOps, applyTxnOp, txnWrote, List.any_cons, this, TxnOpResult.wrote, Bool.or_false]

/-- **`serverTxn`'s transaction is free** for a key whose guard is at most at `1`. -/
theorem isServerTxnOf_free {pfx k : GoString} {G : GoString → w64 → Prop} {u t : TxnModel}
    (hG : ∀ g, G k g → sint.Z g ≤ 1) (hs : opsSkip k u.thenOps ∧ opsSkip k u.elseOps ∨
      ∃ op ∈ u.thenOps ++ u.elseOps, opTarget op = some (k, []))
    (h : isServerTxnOf pfx G u t) : txnFree pfx k t := by
  obtain ⟨gs, fs, rfl, hg, -⟩ := h
  rcases hs with ⟨h1, h2⟩ | ⟨op, hop, ht⟩
  · exact serverTxn_free u gs fs h1 h2
  · obtain ⟨g, hm, hg'⟩ := (hg op hop).2 k [] ht
    exact ⟨opsSkip_gets k fs, Or.inr ⟨g, hG g (hg' rfl), hm⟩⟩

/-- **A token that says `none`** bounds the guards on its key. -/
theorem tokGuard_none {γ : LeasingNames} {K : GoString → Bool} {F : GoString → Option LeaseVal} {k : GoString}
    (hin : k ∈ γ.keys) (hK : K k = true) (hF : F k = none) (g : w64) (h : tokGuard γ K F k g) : sint.Z g ≤ 1 := by
  have := h hin hK
  rw [hF] at this
  exact guardRev_none this

end shapes

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [EM : EtcdModel GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-- **`NewKV`'s premise** (`isLeasingEtcdClient`): anyone may send what leasing sends of its own. -/
theorem ledgerRight_own (ℓ : LeaseLedger) (P : TxnModel → Prop) (hk : ∀ k ∈ ℓ.keys, LeasingDataKey ℓ.pfx k)
    (hP : ∀ t, leasingOwn ℓ.pfx t → P t) :
    ⊢ □ (∀ t : TxnModel, ⌜leasingOwn ℓ.pfx t⌝ -∗ ledgerRight (GF := GF) ℓ P t (fun _ _ => iprop(True))) := by
  iintro !> %t %ht
  iapply ledgerRight_free ℓ P t (hP t ht) (fun k hin => leasingOwn_free (hk k hin) ht)

/-- **`Put`, `Delete` need no holder** when what they send is free for every tracked key. -/
theorem lkvSends_ledger (lkv : Loc) (ℓ : LeaseLedger) (P T : TxnModel → Prop) (hP : ∀ t, T t → P t)
    (hf : ∀ t, T t → ∀ k ∈ ℓ.keys, txnFree ℓ.pfx k t) :
    lkvCommits (GF := GF) lkv (ledgerRight ℓ P) ⊢ lkvSends lkv T := by
  iintro #H
  iapply lkvCommits_sends lkv (ledgerRight ℓ P) T
  iframe H
  iintro !> %t %ht
  iapply ledgerRight_free ℓ P t (hP t ht) (hf t ht)

theorem leaseHeld_false (ℓ : LeaseLedger) (A : List (GoString × Nat)) (r : w64) :
    leaseHeld (GF := GF) ℓ A false r ⊢ leaseHolders ℓ A := by
  unfold leaseHeld leaseHolders
  induction A with
  | nil => iintro -; iempintro
  | cons x A ih =>
    iintro H
    icases (BigSepL.bigSepL_cons).1 $$ H with ⟨Hx, H⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hx with ⟨Hx, -⟩
    iapply (BigSepL.bigSepL_cons).2
    iframe Hx
    iapply ih
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact H

/-- **`Commit` by the holders `A`** of the tracked keys the transaction may change: they come back with the answer. -/
theorem commitRight_ledger (lkv : Loc) (γ : LeasingNames) (ℓ : LeaseLedger) (P : TxnModel → Prop)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) (b : LTxnBuild) (A : List (GoString × Nat))
    {tops eops : List TxnOp} (h1 : b.thenOps = some tops) (h2 : b.elseOps = some eops)
    (hf : ∀ t, isServerTxnOf ℓ.pfx (tokGuard γ K F) (b.model tops eops) t →
      P t ∧ ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → txnFree ℓ.pfx k t) :
    lkvCommits (GF := GF) lkv (ledgerRight ℓ P) ∗ leaseHolders ℓ A ⊢
      commitRight lkv γ ℓ.pfx K F b (leaseHolders ℓ A)
        (fun r s => leaseHeld ℓ A (txnWrote (runTxn r s (b.model tops eops)).2.2) r) := by
  unfold commitRight
  iintro ⟨#H, HA⟩
  iexists ledgerRight ℓ P
  iframe H HA
  iintro !> %tops' %eops' %t %ht HA
  obtain ⟨h1', h2', ht⟩ := ht
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  obtain rfl := Option.some.inj (h2.symm.trans h2')
  unfold ledgerRight
  iexists A
  isplitl []
  · ipureintro; exact hf t ht
  iframe HA
  iintro %r %s Hh
  obtain ⟨gs, fs, rfl, -, -⟩ := ht
  cases hok : (runTxn r s ({ cmps := gs, thenOps := [.txn (b.model tops eops).cmps (b.model tops eops).thenOps (b.model tops eops).elseOps], elseOps := fs.map .get } : TxnModel)).1 with
  | true =>
    simp only [hok, ↓reduceIte]
    rw [(runTxn_outer r s (b.model tops eops) gs (fs.map .get) hok).2.2]
    iexact Hh
  | false =>
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    have hc : gs.all (cmpHolds s) = false := hok
    have hw : txnWrote (runTxn r s ({ cmps := gs, thenOps := [.txn (b.model tops eops).cmps (b.model tops eops).thenOps (b.model tops eops).elseOps], elseOps := fs.map .get } : TxnModel)).2.2 = false := by
      simp only [runTxn, hc, TxnModel.branch, Bool.false_eq_true, ↓reduceIte]
      exact txnWrote_gets r s fs
    rw [hw]
    iapply leaseHeld_false ℓ A r $$ Hh

end ghost

end Perennial.EtcdGrove.leasing
