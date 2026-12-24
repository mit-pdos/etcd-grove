/-
**Properties of the KV's changes that the operations keep** (#102 item 14, step E): which keys carry a lease, and
that a revision writes each key at most once. A client instantiates the adapter's `γ.W` (`EtcdModelKV.lean`) with a
conjunction of them. Lean-first (no Rocq counterpart).

* `LeasedUnder P L`: every put of `L` that names a lease is to a key in `P`. So a record with a lease has its key in
  `P` (`LeasedUnder.stateAt`), and **a revocation deletes only keys in `P`** (`revoke_deletes`, `revoke_other`).
  Kept by every operation that names a lease only on keys in `P` (`kvLeaseOk`, `leasedUnder_step`): deletes, grants,
  revocations and puts that keep the key's lease are free. Its use: the leasing library puts a session's lease on
  its lease records `pfx ++ k` only, so an expiry leaves every data key alone.
* `txn.NoDupKeysPerRev L`: kept by every operation whose transaction has distinct keys (`noDupKeys_step`,
  `txn.txnKeysNodup`: etcd's `checkIntervals`; `oneWrite_nodup` for a transaction with one write per branch).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVNoDup

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open mvcc txn

set_option linter.unusedSectionVars false

/-! ## Which keys carry a lease -/

variable [GooseExts] (P : GoString → Prop)

/-- Every put of these changes that names a lease is to a key in `P`. -/
def leasedPuts (cs : List Change) : Prop := ∀ k v l, Change.put k v l ∈ cs → l ≠ W64 0 → P k

/-- **Only keys in `P` are ever put with a lease.** -/
def LeasedUnder (L : Log) : Prop := ∀ cs ∈ L, leasedPuts P cs

/-- Every record with a lease has its key in `P`. -/
def leasedRecs (s : List EtcdKv) : Prop := ∀ v ∈ s, v.lease ≠ W64 0 → P v.key

theorem LeasedUnder.init : LeasedUnder P [[]] := by simp [LeasedUnder, leasedPuts]

theorem LeasedUnder.log {σ : KVState} (h : LeasedUnder P σ.changes) : LeasedUnder P σ.log := by
  intro cs hcs
  rcases List.mem_cons.1 hcs with rfl | hc
  · simp [leasedPuts]
  · exact h cs hc

theorem leasedPuts_deletes (s : List EtcdKv) : leasedPuts P (s.map fun v => Change.del v.key) := by
  simp [leasedPuts]

theorem LeasedUnder.commit {σ : KVState} (h : LeasedUnder P σ.changes) {cs : List Change}
    (hc : leasedPuts P cs) : LeasedUnder P (σ.commit cs).changes := by
  unfold KVState.commit
  split
  · exact h
  intro ds hd
  rcases List.mem_append.1 hd with hd | hd
  · exact h ds hd
  · rwa [List.mem_singleton.1 hd]

/-- A record after a put is an old one, or the put's, with its lease. -/
theorem mem_putKv_lease {r : w64} {k val : GoString} {l : w64} {s : List EtcdKv} {v : EtcdKv}
    (h : v ∈ putKv r k val l s) : v ∈ s ∨ (v.key = k ∧ v.lease = l) := by
  unfold putKv at h
  rcases btInsert_mem h with h | h
  · right
    cases hf : s.find? (fun v => decide (v.key = k)) with
    | none => simp only [hf] at h; subst h; exact ⟨rfl, rfl⟩
    | some w =>
      simp only [hf] at h; subst h
      exact ⟨by simpa using List.find?_some hf, rfl⟩
  · exact Or.inl h

theorem leasedRecs_changes (r : w64) : ∀ (cs : List Change) (s : List EtcdKv), leasedRecs P s →
    leasedPuts P cs → leasedRecs P (applyChanges r s cs)
  | [], _, hs, _ => hs
  | c :: cs, s, hs, hc => by
    rw [applyChanges_cons]
    refine leasedRecs_changes r cs _ ?_ (fun k v l h => hc k v l (List.mem_cons_of_mem _ h))
    intro v hv hl
    cases c with
    | del k => exact hs v (mem_applyChange_del hv).1 hl
    | put k val l =>
      rcases mem_putKv_lease hv with h | ⟨hk, hle⟩
      · exact hs v h hl
      · rw [hk]; exact hc k val l List.mem_cons_self (hle ▸ hl)

/-- **A record with a lease has its key in `P`**, at every revision of the log. -/
theorem LeasedUnder.stateAt {L : Log} (h : LeasedUnder P L) :
    ∀ r, r < L.length → leasedRecs P (stateAt L r)
  | 0, hr => by
    rw [stateAt_zero L hr]
    exact leasedRecs_changes P _ _ _ (by simp [leasedRecs]) (h _ (List.getElem_mem hr))
  | j + 1, hr => by
    rw [stateAt_succ L j hr]
    exact leasedRecs_changes P _ _ _ (LeasedUnder.stateAt h j (by omega)) (h _ (List.getElem_mem hr))

theorem LeasedUnder.kvs {σ : KVState} (hσ : KMStateOk σ) (h : LeasedUnder P σ.changes) :
    leasedRecs P σ.kvs := by
  rw [hσ.kvs, ← stateAt_last σ.log]
  exact (h.log P).stateAt P _ (by simp [KVState.log])

mutual
/-- The operation names a lease only on a key in `P`. A put that keeps the key's lease names none. -/
def opLeaseOk : TxnOp → Prop
  | .put k _ l => l ≠ W64 0 → P k
  | .putIgnVal k (some l) => l ≠ W64 0 → P k
  | .txn _ ts es => opsLeaseOk ts ∧ opsLeaseOk es
  | _ => True

def opsLeaseOk : List TxnOp → Prop
  | [] => True
  | op :: ops => opLeaseOk op ∧ opsLeaseOk ops
end

/-- The lease of a key's record in `s`, `0` if absent, is one its key may have. -/
theorem keptLease {s : List EtcdKv} (hs : leasedRecs P s) (k : GoString)
    (h : ((findKey k s).map EtcdKv.lease).getD (W64 0) ≠ W64 0) : P k := by
  cases hf : findKey k s with
  | none => simp [hf] at h
  | some w =>
    have hk : w.key = k := by simpa using List.find?_some hf
    rw [← hk]
    exact hs w (List.mem_of_find?_eq_some hf) (by simpa [hf] using h)

mutual
theorem srvOp_leased (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), leasedRecs P s → opLeaseOk P op →
      leasedPuts P (srvOp s₀ r s op).1
  | s, .txn cs ts es, hs, ho => by
    simp only [opLeaseOk] at ho
    cases h : cs.all (cmpHolds s₀)
    · simp only [srvOp, h]; exact srvOps_leased s₀ r s es hs ho.2
    · simp only [srvOp, h]; exact srvOps_leased s₀ r s ts hs ho.1
  | _, .get _, _, _ => by simp [srvOp, leasedPuts]
  | _, .delete _, _, _ => by simp [srvOp, leasedPuts]
  | _, .put k v l, _, ho => by
    simp only [opLeaseOk] at ho
    intro k' v' l' hm hl
    simp only [srvOp, List.mem_singleton, Change.put.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    exact ho hl
  | s, .putKeep k v, hs, _ => by
    intro k' v' l' hm hl
    simp only [srvOp, List.mem_singleton, Change.put.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    exact keptLease P hs _ hl
  | s, .putIgnVal k none, hs, _ => by
    intro k' v' l' hm hl
    simp only [srvOp, List.mem_singleton, Change.put.injEq, Option.getD_none] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    exact keptLease P hs _ hl
  | s, .putIgnVal k (some l), _, ho => by
    simp only [opLeaseOk] at ho
    intro k' v' l' hm hl
    simp only [srvOp, List.mem_singleton, Change.put.injEq, Option.getD_some] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    exact ho hl

theorem srvOps_leased (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), leasedRecs P s → opsLeaseOk P ops →
      leasedPuts P (srvOps s₀ r s ops).1
  | _, [], _, _ => by simp [srvOps, leasedPuts]
  | s, op :: ops, hs, ho => by
    simp only [opsLeaseOk] at ho
    have h1 := srvOp_leased s₀ r s op hs ho.1
    have h2 := srvOps_leased s₀ r _ ops (leasedRecs_changes P r _ s hs h1) ho.2
    simp only [srvOps]
    intro k v l hm hl
    rcases List.mem_append.1 hm with h | h
    · exact h1 k v l h hl
    · exact h2 k v l h hl
end

mutual
theorem opLeaseOk_wire : ∀ op, opLeaseOk P op → opLeaseOk P (opWire op)
  | .txn cs ts es, h => by
    simp only [opLeaseOk] at h
    rw [opWire]
    simp only [List.attach_map_val]
    simp only [opLeaseOk]
    exact ⟨opsLeaseOk_wire ts h.1, opsLeaseOk_wire es h.2⟩
  | .get _, _ | .delete _, _ | .putKeep .., _ | .putIgnVal _ none, _ => by simp [opWire, opLeaseOk]
  | .put .., h | .putIgnVal _ (some _), h => by simpa [opWire, opLeaseOk] using h

theorem opsLeaseOk_wire : ∀ ops, opsLeaseOk P ops → opsLeaseOk P (ops.map opWire)
  | [], _ => by simp [opsLeaseOk]
  | op :: ops, h => by
    simp only [opsLeaseOk] at h
    simp only [List.map_cons, opsLeaseOk]
    exact ⟨opLeaseOk_wire op h.1, opsLeaseOk_wire ops h.2⟩
end

/-- **The operation names a lease only on keys in `P`**: the only condition is on puts, alone or in a transaction. -/
def kvLeaseOk : KVOp → Prop
  | .put o => o.ignoreLease = false → o.leaseID ≠ W64 0 → P o.key
  | .txn t => opsLeaseOk P t.thenOps ∧ opsLeaseOk P t.elseOps
  | _ => True

/-- A client's transaction, on the wire. -/
theorem kvLeaseOk_txn (t : TxnModel) (h : opsLeaseOk P t.thenOps ∧ opsLeaseOk P t.elseOps) :
    kvLeaseOk P (.txn (txnWireOf t)) :=
  ⟨opsLeaseOk_wire P _ h.1, opsLeaseOk_wire P _ h.2⟩

/-- **Every such operation keeps `LeasedUnder`**; a deletion, a grant and a revocation of any lease always do. -/
theorem leasedUnder_step (op : KVOp) (hop : kvLeaseOk P op) (σ : KVState) (hσ : KMStateOk σ)
    (h : LeasedUnder P σ.changes) : LeasedUnder P (kvOpStep op σ).changes := by
  have hs := h.kvs P hσ
  cases op with
  | range _ => exact h
  | put o =>
    simp only [kvOpStep]
    split
    · exact h
    split
    · exact h
    refine h.commit P ?_
    intro k v l hm hl
    simp only [putChangeOf, List.mem_singleton, Change.put.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    unfold putLeaseOf at hl
    split at hl
    · exact keptLease P hs _ hl
    · rename_i hi; exact hop (by simpa using hi) hl
  | deleteRange o => exact h.commit P (leasedPuts_deletes P _)
  | txn t =>
    simp only [kvOpStep]
    split
    · refine h.commit P (srvOps_leased P _ _ _ _ hs ?_)
      unfold TxnModel.branch
      split
      · exact hop.1
      · exact hop.2
    · exact h
  | leaseGrant id ttl =>
    simp only [kvOpStep]
    split <;> exact h
  | leaseRevoke id =>
    simp only [kvOpStep]
    split
    · exact h.commit P (cs := revokeChanges σ.kvs id) (leasedPuts_deletes P _)
    · exact h

/-- **A revocation deletes only keys in `P`**: the records attached to a live lease are of keys in `P`. -/
theorem revoke_deletes {σ : KVState} (hσ : KMStateOk σ) (h : LeasedUnder P σ.changes) {id : w64}
    (hid : id ∈ σ.leases.ids) : ∀ v ∈ σ.kvs, v.lease = id → P v.key :=
  fun v hv hl => h.kvs P hσ v hv (hl ▸ fun h0 => hσ.2 (h0 ▸ hid))

/-- **A revocation leaves every other key as it is**, its record included. -/
theorem revoke_other {σ : KVState} (hσ : KMStateOk σ) (h : LeasedUnder P σ.changes) (id : w64)
    {k : GoString} (hk : ¬ P k) :
    findKey k (kvOpStep (.leaseRevoke id) σ).kvs = findKey k σ.kvs := by
  rw [(hσ.step (.leaseRevoke id)).kvs, hσ.kvs]
  simp only [kvOpStep]
  split
  · rename_i hid
    show findKey k (stateAfter (σ.commit (revokeChanges σ.kvs id)).log) = _
    rw [log_commit]
    unfold commitLog
    split
    · rfl
    rw [stateAfter_append, show revokeChanges σ.kvs id =
      ((σ.kvs.filter (fun v => v.lease = id)).map EtcdKv.key).map Change.del by
        simp [revokeChanges, List.map_map, Function.comp_def]]
    refine findKey_applyChanges_dels _ _ _ _ ?_
    intro hm
    obtain ⟨v, hv, hvk⟩ := List.mem_map.1 hm
    obtain ⟨hv, hl⟩ := List.mem_filter.1 hv
    exact hk (hvk ▸ revoke_deletes P hσ h hid v hv (by simpa using hl))
  · rfl

/-! ## Each key at most once per revision -/

theorem noDupKeys_commit {σ : KVState} (h : NoDupKeysPerRev σ.changes) {cs : List Change}
    (hc : (cs.map Change.key).Nodup) : NoDupKeysPerRev (σ.commit cs).changes := by
  unfold KVState.commit
  split
  · exact h
  · exact (NoDupKeysPerRev.snoc_iff _ _).2 ⟨h, hc⟩

theorem noDupKeys_log {L l : Log} (h : NoDupKeysPerRev l) (hp : L <+: [] :: l) : NoDupKeysPerRev L := by
  intro cs hcs
  rcases List.mem_cons.1 (hp.subset hcs) with rfl | hc
  · simp
  · exact h cs hc

/-- **Every operation writes each key at most once**, a transaction by `txnKeysNodup`. -/
theorem noDupKeys_step (op : KVOp) (hop : ∀ t, op = .txn t → txnKeysNodup t) (σ : KVState)
    (h : NoDupKeysPerRev σ.changes) : NoDupKeysPerRev (kvOpStep op σ).changes := by
  cases op with
  | range _ => exact h
  | put o =>
    simp only [kvOpStep]
    split
    · exact h
    split
    · exact h
    · exact noDupKeys_commit h (by simp)
  | deleteRange o => exact noDupKeys_commit h (dels_nodup _ _ σ.kvs_sorted List.filter_sublist)
  | txn t =>
    simp only [kvOpStep]
    split
    · exact noDupKeys_commit h (hop t rfl _ _ σ.kvs_sorted)
    · exact h
  | leaseGrant id ttl =>
    simp only [kvOpStep]
    split <;> exact h
  | leaseRevoke id =>
    simp only [kvOpStep]
    split
    · exact noDupKeys_commit (cs := revokeChanges σ.kvs id) h
        (dels_nodup _ _ σ.kvs_sorted List.filter_sublist)
    · exact h

/-- The operations are gets. -/
def allGets : List TxnOp → Prop
  | [] => True
  | .get _ :: ops => allGets ops
  | _ => False

/-- The operations are gets and at most one put or delete. -/
def oneWrite : List TxnOp → Prop
  | [] => True
  | .get _ :: ops => oneWrite ops
  | .txn .. :: _ => False
  | _ :: ops => allGets ops

theorem allGets_run (s₀ : List EtcdKv) (r : w64) (ops : List TxnOp) :
    ∀ s : List EtcdKv, allGets ops → (srvOps s₀ r s ops).1 = [] := by
  induction ops with
  | nil => intro s _; simp [srvOps]
  | cons op ops ih =>
    intro s h
    cases op with
    | get o =>
      simp only [srvOps, srvOp, List.nil_append]
      exact ih _ h
    | _ => exact False.elim h

theorem oneWrite_run (s₀ : List EtcdKv) (r : w64) (ops : List TxnOp) :
    ∀ s : List EtcdKv, s.Pairwise etcdKvLess → oneWrite ops →
      ((srvOps s₀ r s ops).1.map Change.key).Nodup := by
  induction ops with
  | nil => intro s _ _; simp [srvOps]
  | cons op ops ih =>
    intro s hs h
    cases op with
    | get o =>
      simp only [srvOps, srvOp, List.nil_append]
      exact ih _ hs h
    | txn cs ts es => exact False.elim h
    | delete o =>
      have h' : allGets ops := h
      simp only [srvOps, allGets_run s₀ r ops _ h', srvOp, List.append_nil]
      exact dels_nodup s _ hs List.filter_sublist
    | _ =>
      have h' : allGets ops := h
      simp only [srvOps, allGets_run s₀ r ops _ h', srvOp, List.append_nil]
      simp

theorem allGets_wire (ops : List TxnOp) (h : allGets ops) : allGets (ops.map opWire) := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    cases op with
    | get o => rw [List.map_cons, opWire]; exact ih h
    | _ => exact False.elim h

theorem oneWrite_wire (ops : List TxnOp) (h : oneWrite ops) : oneWrite (ops.map opWire) := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    cases op with
    | get o => rw [List.map_cons, opWire]; exact ih h
    | txn cs ts es => exact False.elim h
    | _ => rw [List.map_cons]; simp only [opWire]; exact allGets_wire ops h

/-- **A client's transaction with at most one write in each branch has distinct keys**, whatever ranges it reads
or deletes. -/
theorem oneWrite_nodup (t : TxnModel) (ht : oneWrite t.thenOps) (he : oneWrite t.elseOps) :
    txnKeysNodup (txnWireOf t) := by
  intro s r hs
  refine oneWrite_run s r _ s hs ?_
  unfold TxnModel.branch
  split
  · exact oneWrite_wire _ ht
  · exact oneWrite_wire _ he

end Perennial.EtcdGrove.client
