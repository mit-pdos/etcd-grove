/-
Write bounds and lease-key lookups for the leasing KV. The workload restriction
is on writes. The wrapper may read its lease prefix even if no writer can put
there. The two transaction shapes below are those of serverTxn and deleteRangeRPC.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingCommitLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.leasingKV__deleteRangeRPC
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVWorkload

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

/-- The guard failure branch consists entirely of reads. -/
theorem fallback_inW (w : KVWl) (fos : List OpFull) :
    TxnOps.inW w (fos.map TxnOp.get) ∧ TxnOps.writes w (fos.map TxnOp.get) = 0 := by
  induction fos with
  | nil => exact ⟨trivial, rfl⟩
  | cons o os ih =>
    simp only [List.map_cons, TxnOps.inW, TxnOp.inW, TxnOps.writes, TxnOp.writes,
      ih.1, ih.2, and_self]

/-- Adding serverTxn's comparisons, nesting the user transaction and attaching
the fallback gets neither requires nor permits any extra writes. The user
transaction may itself contain nested transactions. -/
theorem serverTxn_inW_iff (w : KVWl) (m : TxnModel) (ms : List CmpModel) (fos : List OpFull) :
    KVOp.inW w (.txn ⟨ms, [.txn m.cmps m.thenOps m.elseOps], fos.map TxnOp.get⟩) ↔
      KVOp.inW w (.txn m) := by
  obtain ⟨hi, hw⟩ := fallback_inW w fos
  simp [KVOp.inW, KVOp.writes, TxnOps.inW, TxnOps.writes, TxnOp.inW, TxnOp.writes, hi, hw,
    and_assoc]

/-- A failed guard in serverTxn runs only fallback gets. Thus a retry has
not changed the store, even when the user transaction would have written.
The outer success bit is distinct from the user's branch choice. -/
theorem serverTxn_effect [GooseExts] (r : w64) (s : List EtcdKv) (m : TxnModel)
    (ms : List CmpModel) (fos : List OpFull) :
    let outer : TxnModel := ⟨ms, [.txn m.cmps m.thenOps m.elseOps], fos.map TxnOp.get⟩
    let res := runTxn r s outer
    res.2.1 = (if res.1 then (runTxn r s m).2.1 else s) ∧
      txnWrote res.2.2 = (res.1 && txnWrote (runTxn r s m).2.2) := by
  intro outer res
  cases h : res.1 with
  | true =>
    have hr := runTxn_outer r s m ms (fos.map TxnOp.get) h
    exact ⟨hr.1, hr.2.2.trans (Bool.true_and _).symm⟩
  | false =>
    have hg : ms.all (cmpHolds s) = false := h
    have hn : ∀ fs : List OpFull, txnWrote (runOps r s (fs.map TxnOp.get)).2 = false := by
      intro fs
      induction fs with
      | nil => rfl
      | cons o os ih =>
        simpa only [List.map_cons, runOps, applyTxnOp, txnWrote, List.any_cons,
          TxnOpResult.wrote, Bool.false_or] using ih
    simp only [res, outer, runTxn, hg, TxnModel.branch, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and]
    exact ⟨runOps_noWrite r s _ (hn fos), hn fos⟩

/-- The keys-only get and guard of deleteRangeRPC cost no writes. -/
theorem drpcTxn_inW_iff (w : KVWl) (pfx key e : GoString) (m : w64) :
    KVOp.inW w (.txn (drpcTxn pfx key e m)) ↔
      KVOp.inW w (.deleteRange (rangeDeleteOp key e)) := by
  simp [drpcTxn, KVOp.inW, KVOp.writes, TxnOps.inW, TxnOps.writes, TxnOp.inW, TxnOp.writes]

/-- Between two keys with the same prefix every key has that prefix. -/
theorem between_prefixed (pfx a b k : GoString)
    (ha : ¬ go.GoStringLt k (pfx ++ a)) (hb : go.GoStringLt k (pfx ++ b)) :
    pfx <+: k := by
  induction pfx generalizing k with
  | nil => simp
  | cons c p ih =>
    cases k with
    | nil => exact absurd (go.goStringLt_nil_cons ..) ha
    | cons d k =>
      simp only [List.cons_append, go.goStringLt_cons_iff] at ha hb
      rcases hb with h | ⟨rfl, h⟩
      · exact absurd (Or.inl h) ha
      exact List.cons_prefix_cons.mpr ⟨rfl, ih k (fun h' => ha (Or.inr ⟨rfl, h'⟩)) h⟩

/-- At any revision of a log confined to data keys, the lease-prefix
lookup is empty. This includes the prefixed byte-zero end of WithFromKey,
which becomes a bounded end after prefixing. -/
theorem leaseRange_empty {ks : List GoString} {vm : Nat} {log : mvcc.Log}
    (hl : mvcc.LogIn ks vm log) (pfx : GoString) (hk : ∀ k ∈ ks, LeasingDataKey pfx k)
    (r : Nat) (a b : GoString) (he : pfx ++ b ≠ [W8 0]) :
    (mvcc.stateAt log r).filter (fun v => inRange (pfx ++ a) (pfx ++ b) v.key) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v hv h
  have hd := hk _ (mvcc.stateAt_in hl r v hv).1
  unfold inRange at h
  split at h
  · have hkey := of_decide_eq_true h
    apply hd
    rw [hkey]
    exact List.prefix_append ..
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    exact hd (between_prefixed pfx a b v.key h.1 h.2)

/-- A missing lease key has create revision zero. In particular guardKeys
does not cause a retry for a point write with an empty local cache. -/
theorem leaseKey_guard {ks : List GoString} {vm : Nat} {log : mvcc.Log}
    (hl : mvcc.LogIn ks vm log) (pfx : GoString) (hk : ∀ k ∈ ks, LeasingDataKey pfx k)
    (r : Nat) (key : GoString) :
    cmpHolds (mvcc.stateAt log r)
      (compareM (cmpKeyM .create (pfx ++ key)) .lt (.num (W64 0 + W64 1))) = true := by
  have hempty : (mvcc.stateAt log r).filter (fun v => inRange (pfx ++ key) [] v.key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv h
    have hd := hk _ (mvcc.stateAt_in hl r v hv).1
    simp only [inRange, ↓reduceIte, decide_eq_true_eq] at h
    apply hd
    rw [h]
    exact List.prefix_append ..
  simp only [cmpHolds, compareM, cmpKeyM, hempty, ↓reduceIte]
  rfl

/-- With no lease keys, deleteRangeRPC's comparison against zero plus one
passes and its transaction returns the deletion count for the user's range.
No assumption about other concurrent writers of data keys is needed. -/
theorem drpcTxn_run {ks : List GoString} {vm : Nat} {log : mvcc.Log}
    (hl : mvcc.LogIn ks vm log) (pfx : GoString) (hk : ∀ k ∈ ks, LeasingDataKey pfx k)
    (r : Nat) (rev : w64) (key e : GoString) (he : pfx ++ e ≠ [W8 0]) :
    let s := mvcc.stateAt log r
    let og := opGetModel key [withRangeM e, withKeysOnlyM]
    let od := rangeDeleteOp key e
    runTxn rev s (drpcTxn pfx key e (W64 0)) =
      (true, s.filter (fun v => !inRange key e v.key),
        [.range (rangeSel s og) (rangeIn s og).length, .delete (rangeIn s od).length]) := by
  have hcmp : (drpcTxn pfx key e (W64 0)).cmps.all (cmpHolds (mvcc.stateAt log r)) = true := by
    simp only [drpcTxn, List.all_cons, List.all_nil, Bool.and_true, cmpHolds, compareM,
      cmpWithRangeM, cmpKeyM, leaseRange_empty hl pfx hk r key e he, ↓reduceIte]
    rfl
  simp only [runTxn, hcmp, TxnModel.branch, ↓reduceIte]
  simp only [drpcTxn, runOps_getDelete]
  rfl

end leasing
end EtcdGrove
end Perennial
