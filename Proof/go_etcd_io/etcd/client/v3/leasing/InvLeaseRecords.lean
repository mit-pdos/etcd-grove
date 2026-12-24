/-
**The leasing library's lease records on etcd's log** (#102 item 14, steps E and F). A leasing KV with prefix `pfx` puts
its session's lease only on its lease records `pfx ++ k`, so no data key ever carries a lease, and the revocation of
an expired session deletes lease records and nothing else. Lean-first (no Rocq counterpart).

`leasingLog pfx` is that property of the KV's changes, with each key written at most once per revision (which the
watcher of `waitRescind` and `monitorLease` needs, `leasingLog_noDup`). It is a conjunct for the adapter's `γ.W`
(`EtcdModelKV.lean`), kept by every grant, revocation and deletion, and by every transaction that names a lease only on lease
records and writes each key once (`leasingLog_txn`), `rescind`'s included (`leasingLog_rescind`). A user's
`Put(k, v, WithLease(id))` of a data key does not keep it: a condition on what the KV's users write.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingModel
public import Proof.go_etcd_io.etcd.client.v3.LogShape
public import Proof.go_etcd_io.etcd.client.v3.CursorWatchKM
public import Proof.go_etcd_io.etcd.client.v3.KMLease

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI mvcc txn client

set_option linter.unusedSectionVars false

variable [GooseExts]

/-- **Only lease records carry a lease, and a revision writes each key at most once.** -/
def leasingLog (pfx : GoString) (L : Log) : Prop := LeasedUnder (fun k => pfx <+: k) L ∧ NoDupKeysPerRev L

theorem leasingLog_init (pfx : GoString) : leasingLog pfx [[]] :=
  ⟨LeasedUnder.init _, by simp [NoDupKeysPerRev]⟩

theorem leasingLog_step (pfx : GoString) (op : KVOp) (hl : kvLeaseOk (fun k => pfx <+: k) op)
    (hn : ∀ t, op = .txn t → txnKeysNodup t) (σ : KVState) (hσ : KMStateOk σ) (h : leasingLog pfx σ.changes) :
    leasingLog pfx (kvOpStep op σ).changes :=
  ⟨leasedUnder_step _ op hl σ hσ h.1, noDupKeys_step op hn σ h.2⟩

/-- A client's transaction, as the adapter's `Commit` asks (`kv_txn_commit_km_mode_ok`). -/
theorem leasingLog_txn (pfx : GoString) (t : TxnModel)
    (hl : opsLeaseOk (fun k => pfx <+: k) t.thenOps ∧ opsLeaseOk (fun k => pfx <+: k) t.elseOps)
    (hn : txnKeysNodup (txnWireOf t)) (σ : KVState) (hσ : KMStateOk σ) (h : leasingLog pfx σ.changes) :
    leasingLog pfx (kvOpStep (.txn (txnWireOf t)) σ).changes :=
  leasingLog_step pfx _ (kvLeaseOk_txn _ t hl) (fun t' e => by cases e; exact hn) σ hσ h

/-- **A data key is never leased**: at every revision its record has lease `0`. -/
theorem leasingLog_data (pfx : GoString) {L : Log} (h : leasingLog pfx L) (r : Nat) (hr : r < L.length)
    {k : GoString} (hk : LeasingDataKey pfx k) {v : EtcdKv} (hv : kvOf (stateAt L r) k = some v) :
    v.lease = W64 0 := by
  obtain ⟨hm, rfl⟩ := kvOf_mem hv
  exact Classical.byContradiction fun h0 => hk (h.1.stateAt _ r hr v hm h0)

/-- **Revoking any lease leaves every data key's record as it is.** -/
theorem leasingLog_revoke_data (pfx : GoString) {σ : KVState} (hσ : KMStateOk σ) (h : leasingLog pfx σ.changes)
    (id : w64) {k : GoString} (hk : LeasingDataKey pfx k) :
    kvOf (kvOpStep (.leaseRevoke id) σ).kvs k = kvOf σ.kvs k :=
  revoke_other _ hσ h.1 id hk

/-! ## `rescind`'s transaction -/

/-- **`rescind(key, rev)`'s transaction**: delete the lease record if it was created before `rev`. -/
def rescindTxn (pfx key : GoString) (rev : w64) : TxnModel :=
  { cmps := [compareM (cmpKeyM .create (pfx ++ key)) .lt (.num rev)],
    thenOps := [.delete (opDeleteModel (pfx ++ key) [])], elseOps := [] }

/-- It is one the adapter's `Commit` takes: plain, writing, naming no lease, with no get. -/
theorem rescindTxn_shape (pfx key : GoString) (rev : w64) :
    client.TxnModel.plain (rescindTxn pfx key rev) ∧ (rescindTxn pfx key rev).Under [] ∧
      txn.txnReadonly (txnWireOf (rescindTxn pfx key rev)) = false ∧
      txnPlainL (txnWireOf (rescindTxn pfx key rev)) ∧
      ∀ o : OpFull, TxnOp.get o ∉ (rescindTxn pfx key rev).thenOps ++ (rescindTxn pfx key rev).elseOps := by
  refine ⟨?_, TxnModel.under_nil _, ?_, ?_, ?_⟩ <;>
    simp [rescindTxn, client.TxnModel.plain, client.TxnOp.plain, txnWireOf, opWire, txn.txnReadonly, txn.opIsGet,
      txnPlainL, txn.txnLeased, txn.txnNoKeep, txn.opsLeased, txn.opsNoKeep,
      txn.opLeased, txn.opNoKeep]

theorem leasingLog_rescind (pfx key : GoString) (rev : w64) (σ : KVState) (hσ : KMStateOk σ)
    (h : leasingLog pfx σ.changes) :
    leasingLog pfx (kvOpStep (.txn (txnWireOf (rescindTxn pfx key rev))) σ).changes := by
  refine leasingLog_txn pfx _ ?_ (oneWrite_nodup _ ?_ ?_) σ hσ h <;>
    simp [rescindTxn, opsLeaseOk, opLeaseOk, oneWrite, allGets]

/-! ## At the adapter -/

section adapter
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- The watcher's condition (`isCursorWatcher_of_km`). -/
theorem leasingLog_noDup (γ : KMNames) (pfx : GoString) (hW : ∀ l, γ.W l → leasingLog pfx l) : γ.NoDup :=
  fun l _ hl hp _ => noDupKeys_log (hW l hl).2 hp

/-- The cluster may grant and revoke leases. -/
theorem leasingLog_leaseRight (γ : KMNames) (pfx : GoString) (hW : γ.W = leasingLog pfx) :
    kmInv (GF := GF) γ ⊢ kvLeaseRight γ.kv :=
  kvLeaseRight_of_keep γ
    (fun id ttl σ hσ => by rw [hW]; exact leasingLog_step pfx (.leaseGrant id ttl) trivial (fun _ e => by cases e) σ hσ)
    (fun id σ hσ => by rw [hW]; exact leasingLog_step pfx (.leaseRevoke id) trivial (fun _ e => by cases e) σ hσ)

end adapter

end Perennial.EtcdGrove.leasing
