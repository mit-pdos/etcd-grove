/-
**The naming workload's transactions** (#102 item 7, 2026-12-22), pure: each update of `naming.go` (`NmId`) is one
etcd transaction (`nmTxn`), whose changes are the update's (`nmTxn_changes`) at a state the workload's earlier
updates left, so that its commit appends the update to the service's history (`nmUps_txn`). The facts the
endpoint manager's specs ask of the transaction are `nmTxnOk`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingModel
public import Proof.go_etcd_io.etcd.client.v3.naming.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist

variable [GooseExts]

/-- The value of a registration. -/
def nmVal (x : NmAd) : GoString := internal.updateJson (W8 0) x.str

theorem nmVal_dec (x : NmAd) : epDec (nmVal x) := ⟨x.str, utf8Valid_of_ascii _ x.str_ascii, rfl⟩

theorem addrOf_nmVal (x : NmAd) : addrOf (nmVal x) = x.str :=
  addrOf_updateJson _ (utf8Valid_of_ascii _ x.str_ascii)

/-- The update's requests, as the manager takes them. -/
def NmId.upMs (d : NmId) : List UpM :=
  d.dels.map (fun x => ⟨W8 1, nmKey x, [], []⟩) ++ d.adds.map (fun x => ⟨W8 0, nmKey x, x.str, []⟩)

/-- Its transaction's operations. -/
def NmId.ops (d : NmId) : List TxnOp :=
  d.dels.map (fun x => .delete (opDeleteModel (nmKey x) [])) ++ d.adds.map (fun x => .put (nmKey x) (nmVal x) (W64 0))

abbrev nmTxn (d : NmId) : TxnModel := txnWireOf (opsTxn d.ops)

/-- Its changes, where the endpoints it removes are registered. -/
def NmId.changes (d : NmId) : List mvcc.Change :=
  d.dels.map (fun x => .del (nmKey x)) ++ d.adds.map (fun x => .put (nmKey x) (nmVal x) (W64 0))

theorem NmId.changes_ups (d : NmId) : d.changes.map chUp = d.ups := by
  cases d <;> simp [NmId.changes, NmId.ups, NmId.dels, NmId.adds, chUp, nmDelUp, nmAddUp, addrOf_nmVal]

theorem NmId.changes_ne (d : NmId) : d.changes ≠ [] := by
  cases d <;> simp [NmId.changes, NmId.dels, NmId.adds]

theorem nmKey_dir (x : NmAd) : nmDir <+: nmKey x := List.prefix_append _ _

theorem NmId.changes_dir (d : NmId) : ∀ c ∈ d.changes, nmDir <+: c.key := by
  intro c hc
  simp only [NmId.changes, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> exact nmKey_dir x

theorem delOp_wire (x : NmAd) (s : List EtcdKv) :
    rangeIn s (deleteWireOf (opDeleteModel (nmKey x) [])) = s.filter (fun v => decide (v.key = nmKey x)) := by
  have hk : (deleteWireOf (opDeleteModel (nmKey x) [])).key = nmKey x := rfl
  have he : (deleteWireOf (opDeleteModel (nmKey x) [])).base.rangeEnd = [] := rfl
  unfold rangeIn
  rw [hk, he]
  apply List.filter_congr
  intro v _
  simp [inRange]

/-- **The changes of a transaction that removes registered endpoints.** -/
theorem nmTxn_changes (d : NmId) (r : w64) (s : List EtcdKv) (hs : s.Pairwise etcdKvLess)
    (h : ∀ x ∈ d.dels, (mvcc.findKey (nmKey x) s).isSome) : (txn.srvRunTxn r s (nmTxn d)).2.1 = d.changes := by
  have hdel : ∀ x ∈ d.dels, (rangeIn s (deleteWireOf (opDeleteModel (nmKey x) []))).map
      (fun v => mvcc.Change.del v.key) = [.del (nmKey x)] := by
    intro x hx
    obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.1 (h x hx)
    rw [delOp_wire, filter_key_of_findKey _ s hs kv hkv]
    simp only [List.map_cons, List.map_nil]
    rw [mvcc.findKey_key hkv]
  unfold txn.srvRunTxn
  simp only [txn.txnOk, txnWireOf, opsTxn, List.all_nil, TxnModel.branch, ↓reduceIte]
  cases d with
  | add i => simp [NmId.ops, NmId.changes, NmId.dels, NmId.adds, opWire, txn.srvOps, txn.srvOp]
  | last => simp [NmId.ops, NmId.changes, NmId.dels, NmId.adds, opWire, txn.srvOps, txn.srvOp]
  | repl i =>
    have := hdel (.a i) (by simp [NmId.dels])
    simp only [NmId.ops, NmId.changes, NmId.dels, NmId.adds, opWire, txn.srvOps, txn.srvOp, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, this]
  | del i =>
    have := hdel (.b i) (by simp [NmId.dels])
    simp only [NmId.ops, NmId.changes, NmId.dels, NmId.adds, opWire, txn.srvOps, txn.srvOp, List.map_cons, List.map_nil,
      List.append_nil, this]

/-- **Every change of the transaction, in any state,** is of the service's keys, and a put's value a registration's. -/
theorem nmTxn_change (d : NmId) (r : w64) (s : List EtcdKv) :
    ∀ c ∈ (txn.srvRunTxn r s (nmTxn d)).2.1, nmDir <+: c.key ∧ ∀ k v l, c = .put k v l → epDec v := by
  have hdel : ∀ (x : NmAd) (s : List EtcdKv) (c : mvcc.Change),
      c ∈ (rangeIn s (deleteWireOf (opDeleteModel (nmKey x) []))).map (fun v => mvcc.Change.del v.key) →
        nmDir <+: c.key ∧ ∀ k v l, c = .put k v l → epDec v := by
    intro x s c hc
    rw [delOp_wire] at hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    have : v.key = nmKey x := by simpa using (List.mem_filter.1 hv).2
    exact ⟨by simp only [mvcc.Change.key, this]; exact nmKey_dir x, fun _ _ _ e => nomatch e⟩
  have hput : ∀ (x : NmAd) (c : mvcc.Change), c = .put (nmKey x) (nmVal x) (W64 0) →
      nmDir <+: c.key ∧ ∀ k v l, c = .put k v l → epDec v := by
    rintro x c rfl
    refine ⟨nmKey_dir x, fun k v l e => ?_⟩
    cases e; exact nmVal_dec x
  intro c hc
  unfold txn.srvRunTxn at hc
  simp only [txn.txnOk, txnWireOf, opsTxn, List.all_nil, TxnModel.branch, ↓reduceIte] at hc
  cases d <;> simp only [NmId.ops, NmId.dels, NmId.adds, opWire, txn.srvOps, txn.srvOp, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.mem_append, List.mem_singleton] at hc
  · exact hput _ c hc
  · rcases hc with hc | hc
    · exact hdel _ _ c hc
    · exact hput _ c hc
  · exact hdel _ _ c hc
  · exact hput _ c hc

/-- The transaction is never refused: no put keeps a value or names a lease. -/
theorem nmTxn_paths (d : NmId) (s : List EtcdKv) (L : List w64) :
    txn.PathsIgnOk s ((nmTxn d).branch (txn.txnOk s (nmTxn d))) ∧
      txn.PathsLeaseOk s L ((nmTxn d).branch (txn.txnOk s (nmTxn d))) := by
  simp only [txn.txnOk, txnWireOf, opsTxn, List.all_nil, TxnModel.branch, ↓reduceIte]
  cases d <;> simp [NmId.ops, NmId.dels, NmId.adds, opWire, txn.PathsIgnOk, txn.PathIgnOk, txn.PathsLeaseOk,
    txn.PathLeaseOk]

theorem nmTxn_step (d : NmId) (σ : KVState) :
    kvOpStep (.txn (nmTxn d)) σ = σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (nmTxn d)).2.1 := by
  simp only [kvOpStep]
  exact ite_eq_left (nmTxn_paths d _ _)

theorem nmTxn_local (d : NmId) : PfxLocal nmDir (kvOpStep (.txn (nmTxn d))) :=
  pfxLocal_txn nmDir fun σ c hc => (nmTxn_change d _ _ c hc).1

/-- **The service's discipline**: a put's value is a registration's. -/
def nmChOk (c : mvcc.Change) : Prop := ∀ k v l, c = .put k v l → epDec v

theorem nmTxn_chOk (d : NmId) : ∀ σ new, (kvOpStep (.txn (nmTxn d)) σ).changes = σ.changes ++ new →
    ∀ cs ∈ new, ∀ c ∈ cs, nmChOk c := by
  intro σ new h cs hcs c hc
  rw [nmTxn_step] at h
  unfold KVState.commit at h
  split at h
  · have : new = [] := by simpa using h.symm
    rw [this] at hcs; simp at hcs
  · have : new = [_] := (List.append_cancel_left h).symm
    rw [this, List.mem_singleton] at hcs
    rw [hcs] at hc
    exact (nmTxn_change d _ _ c hc).2

theorem nmTxn_rev (d : NmId) (σ : KVState) : (kvOpStep (.txn (nmTxn d)) σ).rev ≤ σ.rev + 1 := by
  rw [nmTxn_step]
  unfold KVState.commit KVState.rev
  split <;> simp <;> omega

/-- The service's history after a commit of its changes. -/
theorem nmUps_commit (σ : KVState) (cs : List mvcc.Change) (hne : cs ≠ []) (h : ∀ c ∈ cs, nmDir <+: c.key) :
    nmUps nmDir (σ.commit cs) = nmUps nmDir σ ++ [cs.map chUp] := by
  have hp : pfxOf nmDir cs = cs := List.filter_eq_self.2 fun c hc => by simpa using h c hc
  unfold nmUps pfxChs KVState.commit
  rw [ite_eq_right hne]
  simp only [chsFrom_append, List.map_append, chsFrom, hp, ite_eq_right hne, List.append_nil, List.map_cons, List.map_nil]

/-- **An update's commit appends it to the service's history**, at a state its earlier updates `is` left. -/
theorem nmUps_txn (d : NmId) (σ : KVState) (hb : σ.base.kvs = []) (is : List NmId) (hs : NmSeq (is ++ [d]))
    (hh : nmUps nmDir σ = is.map NmId.ups) :
    nmUps nmDir (kvOpStep (.txn (nmTxn d)) σ) = (is ++ [d]).map NmId.ups := by
  obtain ⟨h1, h2, h3⟩ := hs.of_snoc
  have hlive : ∀ x ∈ d.dels, (mvcc.findKey (nmKey x) σ.kvs).isSome := by
    intro x hx
    have hd := mem_dels.1 hx
    have hl : x ∈ nmLive is := (mem_nmLive is h1 x).2
      ⟨h3 _ (deleter_pre hd), fun e he => by rw [hd] at he; cases he; exact h2⟩
    have hm := (upMap_nmLive is (nmKey x) (nmAddUp x)).2 ⟨x, hl, rfl, rfl⟩
    rw [← hh, upMap_kvs nmDir σ hb _ (nmKey_dir x)] at hm
    cases hf : mvcc.findKey (nmKey x) σ.kvs with
    | none => rw [hf] at hm; simp at hm
    | some _ => rfl
  rw [nmTxn_step, nmTxn_changes d _ _ (KVState.kvs_sorted σ) hlive, nmUps_commit σ _ d.changes_ne d.changes_dir, hh,
    d.changes_ups, List.map_append]
  rfl

theorem nmKey_len (x : NmAd) : (nmKey x).length ≤ 20 := by
  cases x with
  | a i => revert i; decide +kernel
  | b i => revert i; decide +kernel
  | last => decide +kernel

theorem nmVal_len (x : NmAd) : (nmVal x).length ≤ 100 := by
  cases x with
  | a i => revert i; decide +kernel
  | b i => revert i; decide +kernel
  | last => decide +kernel

theorem nmPut_op (x : NmAd) : (⟨W8 0, nmKey x, x.str, []⟩ : UpM).ok go!"nm/svc" ∧
    OpT.txnOp (.leaf (⟨W8 0, nmKey x, x.str, []⟩ : UpM).opM) = some (.put (nmKey x) (nmVal x) (W64 0)) := by
  constructor
  · refine ⟨nmKey_dir x, Or.inl ⟨rfl, ?_⟩⟩
    simp [OpFull.putPanics, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]
  · rfl

theorem nmDel_op (x : NmAd) : (⟨W8 1, nmKey x, [], []⟩ : UpM).ok go!"nm/svc" ∧
    OpT.txnOp (.leaf (⟨W8 1, nmKey x, [], []⟩ : UpM).opM) = some (.delete (opDeleteModel (nmKey x) [])) := by
  constructor
  · refine ⟨nmKey_dir x, Or.inr ⟨rfl, ?_⟩⟩
    simp [opDeletePanics, opGetPanics, OpFull.deletePanics, opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp,
      OpModel.zero]
  · rfl

/-- A message's fixed part fits (the only fact of it these sizes need). -/
theorem nmSlack : wireSlack ≤ 256 := by decide

theorem nmDel_len (x : NmAd) : (TxnOp.delete (deleteWireOf (opDeleteModel (nmKey x) []))).wireLen ≤ 1000 := by
  have := nmKey_len x
  have := nmSlack
  have hk : (deleteWireOf (opDeleteModel (nmKey x) [])).key = nmKey x := rfl
  have he : (deleteWireOf (opDeleteModel (nmKey x) [])).base.rangeEnd = [] := rfl
  have hv : (deleteWireOf (opDeleteModel (nmKey x) [])).val = [] := rfl
  simp only [TxnOp.wireLen, opWireLen, hk, he, hv, List.length_nil]
  omega

theorem nmPut_len (x : NmAd) : (TxnOp.put (nmKey x) (nmVal x) (W64 0)).wireLen ≤ 1000 := by
  have := nmKey_len x
  have := nmVal_len x
  have := nmSlack
  simp only [TxnOp.wireLen]
  omega

/-- **The transaction is one the manager's specs take.** -/
theorem nmTxnOk (d : NmId) : upsTxnOk go!"nm/svc" d.upMs d.ops := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [NmId.upMs, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
    · exact (nmDel_op x).1
    · exact (nmPut_op x).1
  · cases d <;> simp only [NmId.upMs, NmId.ops, NmId.dels, NmId.adds, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.append_nil, OpT.txnOps, (nmDel_op _).2, (nmPut_op _).2]
  · cases d <;> (show _ ≤ (10000 : Nat); simp [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, txnModelDepth, txnOpsDepth, txnOpDepth])
  · cases d <;> simp [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, txnNestOk, txn.OpsNoCut, txn.OpNoCut,
      txnSibSafeL, txnSibSafe, sibOkT]
  · cases d <;> simp [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, txn.txnReadonly, txn.opIsGet]
  · cases d <;> simp [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, txn.txnPlainK, txn.opsPlainK, txn.opPlainK]
  · unfold txnSizeOk txnWireLen
    cases d with
    | add i => have := nmPut_len (.a i); simp only [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.sum_cons, List.sum_nil]; omega
    | last => have := nmPut_len .last; simp only [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.sum_cons, List.sum_nil]; omega
    | del i => have := nmDel_len (.b i); simp only [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.sum_cons, List.sum_nil]; omega
    | repl i => have := nmDel_len (.a i); have := nmPut_len (.b i); simp only [NmId.ops, NmId.dels, NmId.adds, txnWireOf, opsTxn, opWire, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.sum_cons, List.sum_nil]; omega

end etcd_dist_client
end EtcdGrove
end Perennial
