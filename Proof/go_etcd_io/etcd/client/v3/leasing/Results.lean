/-
The results of `client/v3/leasing` so far (units 1 and 2: the protocol premise and the lease
cache), restated at top level, with the trust base of each printed in the build log
(`#print axioms`). Every function of `cache.go`, and of `util.go` but `gatherOps` and
`gatherResponseOps` (nested transactions: unit 5), has a `Spec`/`Proof` pair and a linked result
(`Link.lean`, generated).

* **The leasing protocol is an invariant** (`leasing_protocol_step`): the KV's ledger (`leaseR`) says that no revision
  changed a tracked key while its lease record was there, but by the key's holder (`leaseHolder`, exclusive). Every
  operation keeps it: one that could make such a change needs the holder.
* **A leased value is stable** (`leasing_leased_value_stable`): the holder of `k`, having changed it last at or before
  `a`, finds `k` at `b ≥ a` as it was at `a`, if the lease record at `b` was created by `a`.
* **A revoked lease still protects** (`leasing_revoked_protects`): while the lease record is there (its value
  `"REVOKE"`, say), an operation that needs no holder does not change `k`.
* **The lease cache** (`leaseCache_Add`, `leaseCache_Get`, ...): exact transitions of the cache's
  state (`LeaseCacheSt`), with the client's step for each writer and the entries' acquisition
  facts (`entryFacts`); see their specs and `InvLeaseCache.lean`. `EvictRange` evicts `key`, not
  the keys in range, and `evalCmp` is not etcd's comparison: the specs state what the code does
  (findings, `notes/STATUS.md`).

Units 3, 4 and 5 (`txn.go`, `kv.go`): every function has a `Spec`/`Proof` pair and an
unconditional linked result (unit 5 proved the monitors, `NewKV` and `Close`, whose specs the
results of units 3 and 4 had taken as hypotheses).

* **Theorem 1, cached reads** (`leasing_get`, `getCached`; `leasing_getResult_acq`): a `Get` served from the cache returns the cached answer of an entry
  with its facts (etcd's record of the key at the entry's revision, the lease key with the
  holder's lease); by `leasing_leased_value_stable`, while that lease record lives and the holder does not
  change the key, that record is etcd's (if the entry's cached key-value is still its
  acquisition's: this client's own writes change it, theorem 3).
* **A cached entry is exact while its lease record lives** (`leasing_entryExact_stable`,
  `leasing_tokExact_commit`, `leasing_getCached_exact`, `leasing_tokExact_get`): the holder of a
  key's token (`leasingToks`, given by `NewKV` for the keys the caller names) knows its cached entry;
  its gets return it, and its own transactions keep it exact (what the history must satisfy:
  `leaseQuiet`, per key).
* **Theorem 2, uncached operations** (`leasing_get`'s other cases, `leasing_put`,
  `leasing_delete`, `leasing_Txn_Commit`): what the client's contracts promise, linearizable
  (`lo ≤ r`).
* **Theorem 3, the holder's writes** (`leasing_put`'s `putCommitted`: the cache's step;
  `leasing_update_tracks_put`, `leasing_update_ignoreValue`, `leasing_update_new_key`,
  `leasing_update_out_of_order`): when the cached record tracks etcd's after a put, and the three
  ways it does not (the lease, `WithIgnoreValue`, out-of-order updates).
* **Theorem 4, locally evaluated transactions** (`leasing_Txn_Commit`'s `evalResult`;
  `leasing_evalCmpM_agrees`, `leasing_leaseEvalCmps_agrees`, and the divergences
  `leasing_evalCmpM_absent_lt`, `leasing_evalCmpM_lease`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.Link
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingResults
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseExact
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRight

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

/-- **The leasing protocol is an invariant of the KV** (`InvLeaseLedger.lean`): every operation keeps it, given the
holders of the tracked keys it could change while leased. -/
theorem leasing_protocol_step (ℓ : LeaseLedger) (op : KVOp) (A : List (GoString × Nat)) (σ : KVState)
    (hσ : client.KMStateOk σ) (hW : client.LeasedUnder (fun k => ℓ.pfx <+: k) σ.changes) (hroom : kvRoom σ)
    (hf : ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → opFree ℓ.pfx k op) :
    leaseHolders (GF := GF) ℓ A ∗ leaseR ℓ σ.changes ⊢ |==> (leaseR ℓ (kvOpStep op σ).changes ∗
      leaseHolders ℓ (A.map fun x => (x.1, heldRev op σ x.2)) ∗
      ⌜∀ x ∈ A, x.2 ≤ σ.rev ∧ quietLog ℓ.pfx x.1 x.2 σ.log⌝) :=
  leaseR_step ℓ op A σ hσ hW hroom hf

/-- **A leased value is stable** (`InvLeaseRight.lean`). -/
theorem leasing_leased_value_stable (γ : client.KMNames) (ℓ : LeaseLedger) (k : GoString) (n : Nat) (a b : w64)
    (sa sb : List EtcdKv) (lb : EtcdKv) (hna : (n : Int) ≤ sint.Z a) (hab : sint.Z a ≤ sint.Z b)
    (hlb : kvOf sb (ℓ.pfx ++ k) = some lb) (hc : sint.Z lb.createRev ≤ sint.Z a) :
    client.kmInvR γ (leaseR ℓ) ∗ leaseHolder (GF := GF) ℓ k n ∗ (client.etcdModelOfKV γ).etcdState a [] sa ∗
        (client.etcdModelOfKV γ).etcdState b [] sb ⊢
      |={⊤}=> (leaseHolder ℓ k n ∗ ⌜(∃ la, kvOf sa (ℓ.pfx ++ k) = some la) ∧ kvOf sb k = kvOf sa k⌝) :=
  leaseHolder_stable γ ℓ k n a b sa sb lb hna hab hlb hc

/-- **A revoked lease still protects** (`InvLeaseLedger.lean`): while `k`'s lease record is there, whatever its value, an
operation that needs no holder leaves `k` as it is. So a writer that put `"REVOKE"` must wait for the record's deletion. -/
theorem leasing_revoked_protects (pfx k : GoString) (op : KVOp) (hf : opFree pfx k op) (σ : KVState)
    (hσ : client.KMStateOk σ) (hW : client.LeasedUnder (fun k => pfx <+: k) σ.changes) (hk : LeasingDataKey pfx k)
    (hroom : kvRoom σ) (hl : mvcc.findKey (pfx ++ k) σ.kvs ≠ none) :
    mvcc.findKey k (kvOpStep op σ).kvs = mvcc.findKey k σ.kvs :=
  Classical.byContradiction fun hne => hl (opFree_step hf hσ hW hk hroom hne)

/-- `lc.Add(key, resp, op)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Add.lean`). -/
theorem leaseCache_Add : leaseCache.Add.spec (GF := GF) (hG := hG) := leaseCache.wp_Add

/-- `lc.Get(ctx, op)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Get.lean`). -/
theorem leaseCache_Get : leaseCache.Get.spec (GF := GF) (hG := hG) := leaseCache.wp_Get

/-- `lc.Update(key, val, hdr)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Update.lean`). -/
theorem leaseCache_Update : leaseCache.Update.spec (GF := GF) (hG := hG) := leaseCache.wp_Update

/-- `lc.Delete(key, hdr)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Delete.lean`). -/
theorem leaseCache_Delete : leaseCache.Delete.spec (GF := GF) (hG := hG) := leaseCache.wp_Delete

/-- `lc.Evict(key)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Evict.lean`). -/
theorem leaseCache_Evict [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leaseCache.Evict.spec (GF := GF) (hG := hG) := leaseCache.wp_Evict

/-- `lc.EvictRange(key, end)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__EvictRange.lean`). -/
theorem leaseCache_EvictRange [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leaseCache.EvictRange.spec (GF := GF) (hG := hG) :=
  leaseCache.wp_EvictRange

/-- `lc.Lock(key)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Lock.lean`). -/
theorem leaseCache_Lock : leaseCache.Lock.spec (GF := GF) (hG := hG) := leaseCache.wp_Lock

/-- `lc.LockWriteOps(ops)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__LockWriteOps.lean`). -/
theorem leaseCache_LockWriteOps : leaseCache.LockWriteOps.spec (GF := GF) (hG := hG) :=
  leaseCache.wp_LockWriteOps

/-- `lc.Rev(key)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__Rev.lean`). -/
theorem leaseCache_Rev : leaseCache.Rev.spec (GF := GF) (hG := hG) := leaseCache.wp_Rev

/-- `lc.clearOldRevokes(ctx)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leaseCache__clearOldRevokes.lean`). -/
theorem leaseCache_clearOldRevokes [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leaseCache.clearOldRevokes.spec (GF := GF) (hG := hG) :=
  leaseCache.wp_clearOldRevokes

/-! ## Units 3 and 4: the leasing KV -/

/-- **Theorems 1 and 2 for reads**: `lkv.Get(ctx, key, opts...)` returns `getOutcome`: the
client's answer (linearizable unless serializable), the cache's (`getCached`: an entry with its
facts), an acquisition's (`getAcquired`: etcd's record at a revision `≥ lo`), or a failed
acquisition's (`getNotAcquired`: etcd's answer to `OpGet(key)`, the options ignored, a finding). -/
theorem leasing_get [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : leasingKV.Get.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_Get

/-- **Theorem 2 and 3 for puts**: `lkv.Put(ctx, key, val, opts...)` returns an error or the put
committed at a revision `r ≥ lo` on etcd's state at `r - 1` (`putCommitted`), with the cache's
step (`LeaseEntry.update` of the key's entry). -/
theorem leasing_put [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leasingKV.Put.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_Put

/-- **Theorem 2 for deletes**: `lkv.Delete(ctx, key, opts...)` returns an error or the delete of
the range committed at a revision `r ≥ lo` (`deleteCommitted`). -/
theorem leasing_delete [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leasingKV.Delete.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_Delete

/-- **Theorems 2 and 4 for transactions**: `txn.Commit()` returns the cache's evaluation
(`evalResult`: `leaseEvalCmps` of the cached entries, the cached gets' answers, at the cache's
header) or the client's answer for the user's transaction (`txnCommitResult`). -/
theorem leasing_Txn_Commit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : txnLeasing.Commit.spec (GF := GF) (hG := hG) :=
  txnLeasing.wp_Commit

/-- `lkv.Do(ctx, op)`, by the operation's kind. -/
theorem leasing_Do [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : leasingKV.Do.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_Do

/-- **Unit 5, the leasing KV's constructor**: `NewKV(cl, pfx, opts...)` returns the `KV` interface
value of a leasing KV (`isLeasingKV`) with every reader slot of its cache, the whole "open"
token, the close function's spec (`leasingCloseFn`) and `waitSession`'s error (`newKVResult`);
the session monitor and `clearOldRevokes` running. -/
theorem leasing_NewKV [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : NewKV.spec (GF := GF) (hG := hG) := wp_NewKV

/-- `lkv.Close()` (`Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__Close.lean`). -/
theorem leasing_Close : leasingKV.Close.spec (GF := GF) (hG := hG) := leasingKV.wp_Close

/-- **`waitRescind`'s outcomes** (a finding): `nil` after a delete of the lease key above `rev`, or
`nil` with no promise (the watch closed without a delete event). -/
theorem leasing_waitRescind : leasingKV.waitRescind.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_waitRescind

/-- The lease monitor (`get`'s goroutine) and the session monitor (`NewKV`'s) return. -/
theorem leasing_monitorLease [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : leasingKV.monitorLease.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_monitorLease

theorem leasing_monitorSession : leasingKV.monitorSession.spec (GF := GF) (hG := hG) :=
  leasingKV.wp_monitorSession

/-- `lkv.Txn(ctx)` (`Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__Txn.lean`). -/
theorem leasing_Txn : leasingKV.Txn.spec (GF := GF) (hG := hG) := leasingKV.wp_Txn

/-- **An exact entry is etcd's record while its lease record lives** (`InvLeaseExact.lean`). -/
theorem leasing_entryExact_stable (pfx k : GoString) (w : LeaseVal) (n : w64) (sn : List EtcdKv)
    (hn : sint.Z w.hm.revision ≤ sint.Z n) :
    entryExact (GF := GF) pfx k w ∗ leaseQuiet pfx k w.hm.revision n ∗ etcdState n [] sn ⊢
      ⌜∀ ln, kvOf sn (pfx ++ k) = some ln → sint.Z ln.createRev ≤ sint.Z w.hm.revision →
        kvOf sn k = w.kv⌝ :=
  entryExact_stable pfx k w n sn hn

/-- **The owner's transaction keeps its entry exact** (`InvLeaseExact.lean`). -/
theorem leasing_tokExact_commit (pfx k : GoString) (v v' : Option LeaseVal) (hm : HdrM) (r : w64)
    (s : List EtcdKv) (os : List OpFull) (tops : List TxnOp)
    (hr : hm.revision = r) (hr0 : 0 < sint.Z r) (hwf : EtcdStateWf [] s)
    (hops : os.mapM txnOpOf = some tops) (ht : tokOps hm k os v v')
    (hg : ∀ o ∈ os, opNames k o → keyGuarded pfx k v s)
    (htr : ∀ w, v = some w → Tracked k w os)
    (hlk : ∀ o ∈ os, opTouches (pfx ++ k) o → o.t ≠ W64 2)
    (hh : ∀ w, v = some w → sint.Z w.hm.revision ≤ sint.Z r ∧
      (txnWrote (runOps r s tops).2 = true → sint.Z w.hm.revision < sint.Z r)) :
    tokExact (GF := GF) pfx k v ∗
      txnStates [] r s (runOps r s tops).1 (txnWrote (runOps r s tops).2) ∗
      (∀ w, ⌜v = some w⌝ -∗ leaseQuiet pfx k w.hm.revision (r - W64 1)) ⊢ tokExact pfx k v' :=
  tokExact_commit pfx k v v' hm r s os tops hr hr0 hwf hops ht hg htr hlk hh

/-- **A cached get returns the entry the caller's last step left**, exact (`InvLeaseExact.lean`). -/
theorem leasing_getCached_exact (γ : LeasingNames) (pfx key : GoString) (v : Option LeaseVal)
    (o : OpFull) (ret : Loc) (hk : key ∈ γ.keys) :
    tokExact (GF := GF) pfx key v ∗ getCached γ pfx key v o ret ⊢
      ∃ (w : LeaseVal) (more : Bool) (count : w64), ⌜v = some w⌝ ∗ entryExact pfx key w ∗
        freshGetResp ret w.hm more count (w.get o) :=
  getCached_exact γ pfx key v o ret hk

/-- **`Get` keeps the token's entry exact**, or gives it a fresh exact one (`InvLeaseExact.lean`). -/
theorem leasing_tokExact_get (γ : LeasingNames) (pfx : GoString) (lo : w64)
    (v v' : Option LeaseVal) (o : OpFull) (ret : Loc) (err : GoInterface) :
    tokExact (GF := GF) pfx o.key v ∗ getOutcome γ pfx lo v v' o ret err ⊢
      tokExact pfx o.key v' ∗ getOutcome γ pfx lo v v' o ret err :=
  tokExact_get γ pfx lo v v' o ret err

/-- The cached get's answer of an entry whose cached key-value is its acquisition's. -/
theorem leasing_getResult_acq (o : OpFull) (e : LeaseEntry) (h : e.kv = e.acq) :
    getResult o e = if getEmpty o.base e.kvs then none
      else e.acq.map (fun v => if o.keysOnly then { v with value := [] } else v) :=
  getResult_acq o e h

/-- **Theorem 3**: `Update` tracks the holder's put iff the put keeps the cached lease. -/
theorem leasing_update_tracks_put (c : CachedKv) (r : w64) (valSl : GoSlice) (key val : GoString)
    (l : w64) (s : List EtcdKv) (hwf : EtcdStateWf [] s) (hrec : kvOf s key = some c.kv)
    (hmod : sint.Z c.kv.modRev < sint.Z r) :
    kvOf (applyTxnOp r s (.put key val l)).1 key = some (c.bump r valSl val).kv ↔
      l = c.kv.lease :=
  update_tracks_put c r valSl key val l s hwf hrec hmod

/-- **Theorem 3, `WithIgnoreValue`** (a finding): the cache serves the empty value. -/
theorem leasing_update_ignoreValue (c : CachedKv) (r : w64) (valSl : GoSlice) (key : GoString)
    (l : Option w64) (s : List EtcdKv) (hwf : EtcdStateWf [] s) (hrec : kvOf s key = some c.kv)
    (hmod : sint.Z c.kv.modRev < sint.Z r) :
    kvOf (applyTxnOp r s (.putIgnVal key l)).1 key = some (c.bump r valSl []).kv ↔
      c.kv.value = [] ∧ l.getD c.kv.lease = c.kv.lease :=
  update_ignoreValue c r valSl key l s hwf hrec hmod

/-- **Theorem 3, a key cached as absent**. -/
theorem leasing_update_new_key (p : Loc) (keySl valSl : GoSlice) (r : w64) (key val : GoString)
    (l : w64) (s : List EtcdKv) (hwf : EtcdStateWf [] s) (habs : kvOf s key = none)
    (hr : 0 < sint.Z r) :
    kvOf (applyTxnOp r s (.put key val l)).1 key =
        some ((freshKv p keySl key r).bump r valSl val).kv ↔ l = W64 0 :=
  update_new_key p keySl valSl r key val l s hwf habs hr

/-- **Theorem 3, out-of-order updates** (a finding). -/
theorem leasing_update_out_of_order (c : CachedKv) (r1 r2 : w64) (sl1 sl2 : GoSlice)
    (v1 v2 : GoString) (h1 : sint.Z c.kv.modRev < sint.Z r1) (h12 : sint.Z r1 < sint.Z r2) :
    (c.bump r2 sl2 v2).kv = { c.kv with version := c.kv.version + W64 1, modRev := r2, value := v2 } ∧
    ((c.bump r2 sl2 v2).bump r1 sl1 v1).kv =
      { c.kv with version := c.kv.version + W64 1 + W64 1, modRev := r2, value := v2 } :=
  update_out_of_order c r1 r2 sl1 sl2 v1 v2 h1 h12

/-- **Theorem 4: when the cache's comparison is etcd's**. -/
theorem leasing_evalCmpM_agrees (s : List EtcdKv) (m : CmpModel) (hwf : EtcdStateWf [] s)
    (hr : m.rangeEnd = []) (hl : m.target ≠ .lease)
    (habs : kvOf s m.key = none → m.target ≠ .value ∧ m.num = W64 0) :
    leaseCmpHolds m (kvOf s m.key) = cmpHolds s m :=
  evalCmpM_agrees s m hwf hr hl habs

/-- **Theorem 4: a transaction's comparisons**. -/
theorem leasing_leaseEvalCmps_agrees (st : LeaseCacheSt) (s : List EtcdKv) (hwf : EtcdStateWf [] s)
    (ms : List CmpModel)
    (hc : ∀ m ∈ ms, m.rangeEnd = [] ∧ m.target ≠ .lease ∧
      (∃ e, st.entries !! m.key = some e ∧ e.kv = kvOf s m.key) ∧
      (kvOf s m.key = none → m.target ≠ .value ∧ m.num = W64 0)) :
    leaseEvalCmps st ms = (ms.all (cmpHolds s), true) :=
  leaseEvalCmps_agrees st s hwf ms hc

/-- **Theorem 4, the divergences** (findings): an absent key, a lease comparison. -/
theorem leasing_evalCmpM_absent_lt (k : GoString) :
    leaseCmpHolds (compareM (cmpKeyM .create k) .lt (.num (W64 5))) none = false ∧
      cmpHolds [] (compareM (cmpKeyM .create k) .lt (.num (W64 5))) = true :=
  evalCmpM_absent_lt k

theorem leasing_evalCmpM_lease (v : EtcdKv) (hv : v.lease = W64 7) :
    leaseCmpHolds (compareM (cmpKeyM .lease v.key) .eq (.num (W64 8))) (some v) = true ∧
      cmpKv (compareM (cmpKeyM .lease v.key) .eq (.num (W64 8))) v = false :=
  evalCmpM_lease v hv

end results

end leasing
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.leasing.leasing_protocol_step
#print axioms Perennial.EtcdGrove.leasing.leasing_leased_value_stable
#print axioms Perennial.EtcdGrove.leasing.leasing_revoked_protects
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Add
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Get
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Update
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Delete
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Evict
#print axioms Perennial.EtcdGrove.leasing.leaseCache_EvictRange
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Lock
#print axioms Perennial.EtcdGrove.leasing.leaseCache_LockWriteOps
#print axioms Perennial.EtcdGrove.leasing.leaseCache_Rev
#print axioms Perennial.EtcdGrove.leasing.leaseCache_clearOldRevokes
#print axioms Perennial.EtcdGrove.leasing.leasing_get
#print axioms Perennial.EtcdGrove.leasing.leasing_put
#print axioms Perennial.EtcdGrove.leasing.leasing_delete
#print axioms Perennial.EtcdGrove.leasing.leasing_Txn_Commit
#print axioms Perennial.EtcdGrove.leasing.leasing_Do
#print axioms Perennial.EtcdGrove.leasing.leasing_Txn
#print axioms Perennial.EtcdGrove.leasing.leasing_NewKV
#print axioms Perennial.EtcdGrove.leasing.leasing_Close
#print axioms Perennial.EtcdGrove.leasing.leasing_waitRescind
#print axioms Perennial.EtcdGrove.leasing.leasing_monitorLease
#print axioms Perennial.EtcdGrove.leasing.leasing_monitorSession
#print axioms Perennial.EtcdGrove.leasing.leasing_entryExact_stable
#print axioms Perennial.EtcdGrove.leasing.leasing_tokExact_commit
#print axioms Perennial.EtcdGrove.leasing.leasing_getCached_exact
#print axioms Perennial.EtcdGrove.leasing.leasing_tokExact_get
#print axioms Perennial.EtcdGrove.leasing.leasing_getResult_acq
#print axioms Perennial.EtcdGrove.leasing.leasing_update_tracks_put
#print axioms Perennial.EtcdGrove.leasing.leasing_update_ignoreValue
#print axioms Perennial.EtcdGrove.leasing.leasing_update_new_key
#print axioms Perennial.EtcdGrove.leasing.leasing_update_out_of_order
#print axioms Perennial.EtcdGrove.leasing.leasing_evalCmpM_agrees
#print axioms Perennial.EtcdGrove.leasing.leasing_leaseEvalCmps_agrees
#print axioms Perennial.EtcdGrove.leasing.leasing_evalCmpM_absent_lt
#print axioms Perennial.EtcdGrove.leasing.leasing_evalCmpM_lease
