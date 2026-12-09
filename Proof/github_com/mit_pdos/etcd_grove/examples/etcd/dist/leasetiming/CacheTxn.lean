/-
Lean-first (no Rocq counterpart).

# The cache's transactions, pure (#90, P3)

What the cache's operations (`(*cache).get`, `put`) and the writer (`WriterOp`) need of their transactions'
models and replies (`notes/lease-timing-scw-proof.md`, Phase 5, "Session 10"):

- one-element slices of comparisons and operations (`ltCmpsAt_one`, `ltOpsAt_one`), the register keys' length,
  `OpPut(k, v)`'s model (moved here from `WriterOp.lean`, unchanged, so that the cache's proofs share them);
- `oTxn k v L`, the owner's guarded Put (`If(LeaseValue(k/own) = L).Then(Put(k, v)).Else(Get(k/own))`): plain, of
  the txn package's model, within a gRPC message (`oTxn_ok`, `oTxn_size`); its guard (`oTxn_guard`: `k/own` absent
  or carrying `L`, what `ltNode_ownPutAu` asks); and its refusal's reply (`oTxn_else`): the response at `0` is a
  range response, and `ownLost`'s verdict true means `k/own` is not at lease `L` in the state the transaction ran
  at;
- the zero output of a Put keeps the base (`baseStep_put_zero`: an entry not owned answers it).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.OwnOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RespDefs
public import Proof.go_etcd_io.etcd.client.v3.ServerKVGetDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client etcd_dist
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

/-! ## Pure part -/

section pure
variable [GooseExts]

theorem filter_getElem0 {α : Type} (p : α → Bool) : ∀ s : List α, (s.filter p)[0]? = s.find? p
  | [] => rfl
  | a :: s => by
    cases h : p a
    · simp [h, filter_getElem0 p s]
    · simp [h]

/-- **The Get's reply's first key-value is the state's of the key.** -/
theorem kvVal_of_filter (σ : KVState) (k : GoString) (kvs : List EtcdKv)
    (h : kvs = σ.kvs.filter (fun v => decide (v.key = k))) :
    kvVal σ k = (kvs[0]?.map EtcdKv.value).getD [] := by
  subst h
  unfold kvVal kvAt
  rw [filter_getElem0]
  rfl

theorem ltRegKeys_length {k : GoString} (h : k ∈ ltRegKeys) : k.length ≤ 70 := by
  unfold ltRegKeys ltKeys at h
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
  have := fmtInt_length_le (W64 (n : Int)) (W64 10)
  simp only [List.length_append]
  have h1 : (go!"lt/").length = 3 := rfl
  have h2 : (go!"k").length = 1 := rfl
  omega

theorem ltTxnOpOf_put (k v : GoString) : txnOpOf (opPutModel k v []) = some (.put k v (W64 0)) := by
  simp [txnOpOf, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]

theorem ltNot_putPanics (k v : GoString) : ¬ (opPutModel k v []).putPanics := by
  simp [OpFull.putPanics, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]

/-- The get of one key with no options is exact (`getExact`: the wire's answer is the model's). -/
theorem keyGet_exact (k : GoString) : (opGetModel k []).getExact := by
  simp [OpFull.getExact, op_simps]

/-- `OpGet(k)` in a transaction. -/
theorem keyGet_txnOpOf (k : GoString) : txnOpOf (opGetModel k []) = some (.get (opGetModel k [])) :=
  concurrency.keyOp_txnOpOf k

/-- **The owner's guarded Put's transaction** (`put`): `k/own` carries `L`, then the put of `k`, else the get of
`k/own`. -/
def oTxn (k v : GoString) (L : w64) : TxnModel :=
  { cmps := [compareM (cmpKeyM .lease (k ++ go!"/own")) .eq (.num L)],
    thenOps := [.put k v (W64 0)], elseOps := [.get (opGetModel (k ++ go!"/own") [])] }

theorem oTxn_wire (k v : GoString) (L : w64) :
    txnWireOf (oTxn k v L) =
      { cmps := [compareM (cmpKeyM .lease (k ++ go!"/own")) .eq (.num L)], thenOps := [.put k v (W64 0)],
        elseOps := [.get (rangeWireOf (opGetModel (k ++ go!"/own") []))] } := by
  simp [oTxn, txnWireOf, opWire]

theorem oTxn_getRev (k : GoString) : (rangeWireOf (opGetModel k [])).base.rev = W64 0 := by
  rw [(wire_fields _).2.2.1]
  exact (concurrency.keyOp_t k).2.2.2.1

theorem oTxn_ok (k v : GoString) (L : w64) :
    TxnModel.plain (oTxn k v L) ∧ txnModelIn (txnWireOf (oTxn k v L)) ∧
      txn.txnReadonly (txnWireOf (oTxn k v L)) = false ∧ txn.txnPlainK (txnWireOf (oTxn k v L)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro op hop; simp [oTxn] at hop; subst hop; trivial
  · intro op hop; simp [oTxn] at hop; subst hop; trivial
  · intro o ho
    rw [oTxn_wire] at ho
    simp at ho
    subst ho
    exact ⟨oTxn_getRev _, wire_not_cutEarly _ (keyGet_exact _)⟩
  · simp [oTxn_wire, txn.txnReadonly, txn.opIsGet]
  · apply txn.txnPlainK_of_plain
    rw [oTxn_wire]
    simp only [txn.txnPlain, txn.opsPlain, txn.opPlain]
    refine ⟨⟨?_, trivial⟩, ⟨oTxn_getRev _, trivial⟩⟩
    trivial

theorem oTxn_size (k v : GoString) (L : w64) (hk : k.length ≤ 70) (hv : v.length ≤ 256) :
    txnSizeOk (txnWireOf (oTxn k v L)) := by
  apply txnSizeOk_wireOf
  refine txnSizeOk_of_bounds (N := 2 ^ 20) (M := 3) ⟨?_, ?_, ?_⟩ ?_ (by decide)
  · intro c hc
    simp [oTxn] at hc
    subst hc
    simp [CmpModel.bytesLe, compareM, cmpKeyM]
    omega
  · intro o ho
    simp [oTxn] at ho
    subst ho
    simp only [TxnOp.bytesLe]
    omega
  · intro o ho
    simp [oTxn] at ho
    subst ho
    obtain ⟨hkk, hke, -⟩ := concurrency.keyOp_fields (k ++ go!"/own")
    simp only [TxnOp.bytesLe]
    refine ⟨?_, ?_, ?_⟩
    · show (concurrency.keyOp (k ++ go!"/own")).key.length ≤ _
      rw [hkk]; simp; omega
    · show (concurrency.keyOp (k ++ go!"/own")).base.rangeEnd.length ≤ _
      rw [hke]; simp
    · simp [concurrency.keyOp, op_simps]
  · simp [TxnModel.nodes, oTxn, TxnOp.nodes]

/-- `int64Cmp a b` is `0` exactly when `a = b`. -/
theorem int64Cmp_eq_zero {a b : w64} (h : int64Cmp a b = 0) : a = b := by
  unfold int64Cmp cmpSign at h
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hl : sint.Z a < sint.Z b
    · rw [decide_eq_true hl] at h; simp at h
    · rw [decide_eq_false hl, decide_eq_false hab] at h; simp at h

/-- The keys of `k` are the ones `inRange k []` selects. -/
theorem inRange_key (k : GoString) : (fun w : EtcdKv => inRange k [] w.key) = (fun w => decide (w.key = k)) := by
  funext w; simp [inRange]

/-- **The owner's guard** (`LeaseValue(k/own) = L`): when it holds, `k/own` is absent or carries `L`. -/
theorem oTxn_guard (σ : KVState) (k v : GoString) (L : w64)
    (h : txn.txnOk σ.kvs (txnWireOf (oTxn k v L)) = true) :
    kvAt σ (k ++ go!"/own") = none ∨ ∃ kv, kvAt σ (k ++ go!"/own") = some kv ∧ kv.lease = L := by
  rw [oTxn_wire] at h
  simp only [txn.txnOk, List.all_cons, List.all_nil, Bool.and_true, cmpHolds, compareM, cmpKeyM] at h
  rw [inRange_key] at h
  unfold kvAt mvcc.findKey
  cases hf : σ.kvs.find? (fun v => decide (v.key = k ++ go!"/own")) with
  | none => exact Or.inl rfl
  | some kv =>
    refine Or.inr ⟨kv, rfl, ?_⟩
    have hm : kv ∈ σ.kvs.filter (fun w => decide (w.key = k ++ go!"/own")) :=
      List.mem_filter.2 ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    rw [if_neg (List.ne_nil_of_mem hm), List.all_eq_true] at h
    have h1 := h kv hm
    simp only [cmpKv, CmpOp.holds, beq_iff_eq] at h1
    exact int64Cmp_eq_zero h1

/-- **The single-key get's selection** is the state's key-values of the key. -/
theorem keyGet_sel (s : List EtcdKv) (k : GoString) :
    rangeSel s (opGetModel k []) = s.filter (fun w => decide (w.key = k)) := by
  obtain ⟨hkk, hke, -, -, -, -, h1, h2, h3, h4⟩ := concurrency.keyOp_fields k
  unfold rangeSel rangeIn
  show (s.filter (fun v => inRange (concurrency.keyOp k).key (concurrency.keyOp k).base.rangeEnd v.key)).filter
    (kvFilterOk (concurrency.keyOp k)) = _
  rw [hkk, hke, inRange_key]
  exact List.filter_eq_self.2 (fun w _ => concurrency.kvFilterOk_zero _ w h1 h2 h3 h4)

/-- **The single-key get's answer** (`rangeKvsOk` of its selection) is its selection. -/
theorem keyGet_kvs (k : GoString) (sel kvs : List EtcdKv) (h : rangeKvsOk (opGetModel k []) sel kvs) :
    kvs = sel := by
  obtain ⟨-, -, hso, hl, hc, hko, -⟩ := concurrency.keyOp_fields k
  obtain ⟨l, -, hl0, -, -, hk⟩ := h
  have hl0' := hl0 hso
  subst hl0'
  rw [hk]
  show (if (concurrency.keyOp k).base.countOnly then [] else
    ((if 0 < sint.Z (concurrency.keyOp k).base.limit then _ else l).map
      (fun v => if (concurrency.keyOp k).keysOnly then { v with value := [] } else v))) = l
  rw [hc, hl, hko]
  simp

/-- **The refused owner's Put's reply** (its `Else`'s get of `k/own`): the response at `0` is a range response, and
`ownLost`'s verdict true means `k/own` is not at lease `L` in the state `σ` the transaction ran at. -/
theorem oTxn_else (σ : KVState) (k v : GoString) (L r : w64) (rs : List OpRespM)
    (hok : txn.txnOk σ.kvs (txnWireOf (oTxn k v L)) = false)
    (h : opRespsRel false ((txnWireOf (oTxn k v L)).branch false)
      (txn.srvRunTxn r σ.kvs (txnWireOf (oTxn k v L))).2.2 rs) :
    rangeAt rs 0 ∧ (ownLostOf rs L = true → ¬ ∃ kv, kvAt σ (k ++ go!"/own") = some kv ∧ kv.lease = L) := by
  have hb : (txnWireOf (oTxn k v L)).branch false = [.get (rangeWireOf (opGetModel (k ++ go!"/own") []))] := by
    rw [oTxn_wire]; rfl
  have hres : (txn.srvRunTxn r σ.kvs (txnWireOf (oTxn k v L))).2.2 =
      [.range (rangeSel σ.kvs (rangeWireOf (opGetModel (k ++ go!"/own") [])))
        (rangeIn σ.kvs (rangeWireOf (opGetModel (k ++ go!"/own") []))).length] := by
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]
  rw [hb, hres] at h
  rcases rs with _ | ⟨m, ms⟩
  · simp [opRespsRel] at h
  obtain ⟨hm, hms⟩ := h
  rcases ms with _ | ⟨m', ms⟩
  rotate_left
  · simp [opRespsRel] at hms
  rcases m with ⟨rev, kvs, more, count⟩ | _ | _ | _
  rotate_left
  all_goals try (simp [opRespRel] at hm; done)
  refine ⟨fun m hm' => ?_, ?_⟩
  · simp at hm'; subst hm'; exact ⟨_, _, _, _, rfl⟩
  simp only [opRespRel, Bool.false_eq_true, ↓reduceIte] at hm
  obtain ⟨-, ⟨kvs', hok', hk⟩, -⟩ := hm
  rw [wire_fastKeysOnly _ (keyGet_exact _)] at hk
  have hk' : kvs = kvs' := by
    have hz : txn.leaseZ false = id := by funext w; rfl
    rw [hk, hz, List.map_id]
  subst hk'
  have hok'' := wire_rangeKvsOk _ (keyGet_exact _) _ _ hok'
  rw [wire_rangeSel] at hok''
  have hsel := keyGet_kvs _ _ _ hok''
  rw [keyGet_sel] at hsel
  rintro hl ⟨kv, hkv, hkl⟩
  unfold kvAt mvcc.findKey at hkv
  have h0 : kvs[0]? = some kv := by rw [hsel, filter_getElem0]; exact hkv
  rcases kvs with _ | ⟨kv0, rest⟩
  · simp at h0
  · simp at h0
    subst h0
    simp [ownLostOf, hkl] at hl

/-- **A single-key get's response** (`opRespRel` of the get of `k` at the state `s`): a range response whose first
value is `s`'s of `k`. -/
theorem keyGet_resp (s : List EtcdKv) (k : GoString) (n : Nat) (m : OpRespM)
    (h : opRespRel false (.get (rangeWireOf (opGetModel k []))) (.range (rangeSel s (rangeWireOf (opGetModel k []))) n)
      m) :
    ∃ rev kvs more count, m = OpRespM.range rev kvs more count ∧
      firstVal kvs = ((mvcc.findKey k s).map EtcdKv.value).getD [] := by
  rcases m with ⟨rev, kvs, more, count⟩ | _ | _ | _
  rotate_left
  all_goals try (simp [opRespRel] at h; done)
  refine ⟨rev, kvs, more, count, rfl, ?_⟩
  simp only [opRespRel, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨-, ⟨kvs', hok', hk⟩, -⟩ := h
  rw [wire_fastKeysOnly _ (keyGet_exact _)] at hk
  have hk' : kvs = kvs' := by
    have hz : txn.leaseZ false = id := by funext w; rfl
    rw [hk, hz, List.map_id]
  subst hk'
  have hok'' := wire_rangeKvsOk _ (keyGet_exact _) _ _ hok'
  rw [wire_rangeSel] at hok''
  have hsel := keyGet_kvs _ _ _ hok''
  rw [keyGet_sel] at hsel
  have h0 : kvs[0]? = mvcc.findKey k s := by
    rw [hsel, filter_getElem0]; rfl
  rcases kvs with _ | ⟨kv0, rest⟩
  · simp only [List.getElem?_nil] at h0
    rw [← h0]; rfl
  · simp only [List.getElem?_cons_zero] at h0
    rw [← h0]; rfl

/-- **The acquisition's transaction** (`get`): `k/own` not created, then the put of `k/own` at the lease `L` and the
get of `k`, else the get of `k`. -/
def aTxn (k : GoString) (L : w64) : TxnModel :=
  { cmps := [compareM (cmpKeyM .create (k ++ go!"/own")) .eq (.num (W64 0))],
    thenOps := [.put (k ++ go!"/own") go!"" L, .get (opGetModel k [])], elseOps := [.get (opGetModel k [])] }

theorem aTxn_wire (k : GoString) (L : w64) :
    txnWireOf (aTxn k L) =
      { cmps := [compareM (cmpKeyM .create (k ++ go!"/own")) .eq (.num (W64 0))],
        thenOps := [.put (k ++ go!"/own") go!"" L, .get (rangeWireOf (opGetModel k []))],
        elseOps := [.get (rangeWireOf (opGetModel k []))] } := by
  simp [aTxn, txnWireOf, opWire]

theorem aTxn_ok (k : GoString) (L : w64) :
    TxnModel.plain (aTxn k L) ∧ txnModelIn (txnWireOf (aTxn k L)) ∧
      txn.txnReadonly (txnWireOf (aTxn k L)) = false ∧ txnPlainL (txnWireOf (aTxn k L)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro op hop; simp [aTxn] at hop; rcases hop with hop | hop <;> subst hop <;> trivial
  · intro op hop; simp [aTxn] at hop; subst hop; trivial
  · intro o ho
    rw [aTxn_wire] at ho
    simp at ho
    subst ho
    exact ⟨oTxn_getRev _, wire_not_cutEarly _ (keyGet_exact _)⟩
  · simp [aTxn_wire, txn.txnReadonly, txn.opIsGet]
  · rw [aTxn_wire]
    simp only [txnPlainL, txn.txnLeased, txn.txnNoKeep, txn.opsLeased, txn.opLeased, txn.opsNoKeep, txn.opNoKeep]
    exact ⟨⟨⟨trivial, oTxn_getRev _, trivial⟩, oTxn_getRev _, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial⟩

theorem aTxn_size (k : GoString) (L : w64) (hk : k.length ≤ 70) : txnSizeOk (txnWireOf (aTxn k L)) := by
  apply txnSizeOk_wireOf
  refine txnSizeOk_of_bounds (N := 2 ^ 20) (M := 8) ⟨?_, ?_, ?_⟩ ?_ (by decide)
  · intro c hc
    simp [aTxn] at hc
    subst hc
    simp [CmpModel.bytesLe, compareM, cmpKeyM]
    omega
  · intro o ho
    simp [aTxn] at ho
    rcases ho with ho | ho <;> subst ho
    · simp only [TxnOp.bytesLe]
      simp
      omega
    · obtain ⟨hkk, hke, -⟩ := concurrency.keyOp_fields k
      simp only [TxnOp.bytesLe]
      refine ⟨?_, ?_, ?_⟩
      · show (concurrency.keyOp k).key.length ≤ _
        rw [hkk]; omega
      · show (concurrency.keyOp k).base.rangeEnd.length ≤ _
        rw [hke]; simp
      · simp [concurrency.keyOp, op_simps]
  · intro o ho
    simp [aTxn] at ho
    subst ho
    obtain ⟨hkk, hke, -⟩ := concurrency.keyOp_fields k
    simp only [TxnOp.bytesLe]
    refine ⟨?_, ?_, ?_⟩
    · show (concurrency.keyOp k).key.length ≤ _
      rw [hkk]; omega
    · show (concurrency.keyOp k).base.rangeEnd.length ≤ _
      rw [hke]; simp
    · simp [concurrency.keyOp, op_simps]
  · simp [TxnModel.nodes, aTxn, TxnOp.nodes]

/-- **The acquisition's guard** (`CreateRevision(k/own) = 0`): when it holds, `k/own` is absent or uncreated. -/
theorem aTxn_guard (σ : KVState) (k : GoString) (L : w64) (h : txn.txnOk σ.kvs (txnWireOf (aTxn k L)) = true) :
    ∀ kv, kvAt σ (k ++ go!"/own") = some kv → kv.createRev = W64 0 := by
  intro kv hkv
  rw [aTxn_wire] at h
  unfold kvAt at hkv
  have hm : kv ∈ σ.kvs.filter (fun w => inRange (k ++ go!"/own") [] w.key) :=
    List.mem_filter.2 ⟨mvcc.findKey_mem hkv, by simp [inRange, mvcc.findKey_key hkv]⟩
  have hne : σ.kvs.filter (fun w => inRange (k ++ go!"/own") [] w.key) ≠ [] := List.ne_nil_of_mem hm
  simp only [txn.txnOk, List.all_cons, List.all_nil, Bool.and_true, cmpHolds, compareM, cmpKeyM] at h
  rw [if_neg hne, List.all_eq_true] at h
  have h1 := h kv hm
  simp only [cmpKv, CmpOp.holds, beq_iff_eq] at h1
  exact int64Cmp_eq_zero h1

/-- **The acquisition's reply, guard held**: the response at `1` (the get of `k`, after the put of `k/own`) is a range
response with `k`'s value at the state the transaction ran at. -/
theorem aTxn_then (σ : KVState) (k : GoString) (L r : w64) (rs : List OpRespM) (hk : k ∈ ltRegKeys)
    (hok : txn.txnOk σ.kvs (txnWireOf (aTxn k L)) = true)
    (h : opRespsRel false ((txnWireOf (aTxn k L)).branch true)
      (txn.srvRunTxn r σ.kvs (txnWireOf (aTxn k L))).2.2 rs) :
    rangeAt rs 1 ∧ rangeValOf rs 1 = kvVal σ k := by
  have hb : (txnWireOf (aTxn k L)).branch true =
      [.put (k ++ go!"/own") go!"" L, .get (rangeWireOf (opGetModel k []))] := by
    rw [aTxn_wire]; rfl
  have hres : (txn.srvRunTxn r σ.kvs (txnWireOf (aTxn k L))).2.2 =
      [.put, .range (rangeSel (mvcc.applyChanges r σ.kvs [.put (k ++ go!"/own") go!"" L])
          (rangeWireOf (opGetModel k [])))
        (rangeIn (mvcc.applyChanges r σ.kvs [.put (k ++ go!"/own") go!"" L])
          (rangeWireOf (opGetModel k []))).length] := by
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]
  rw [hb, hres] at h
  rcases rs with _ | ⟨m0, _ | ⟨m1, ms⟩⟩
  · simp [opRespsRel] at h
  · simp [opRespsRel] at h
  obtain ⟨-, hm1, -⟩ := h
  obtain ⟨rev, kvs, more, count, rfl, hv⟩ := keyGet_resp _ k _ m1 hm1
  have hne : k ++ go!"/own" ≠ k := fun e => own_notMem_ltRegKeys k (by rw [e]; exact hk)
  have hf : mvcc.findKey k (mvcc.applyChanges r σ.kvs [.put (k ++ go!"/own") go!"" L]) = mvcc.findKey k σ.kvs := by
    simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
    exact mvcc.findKey_putKv_other σ.kvs_sorted _ k _ _ L hne
  refine ⟨fun m hm => ?_, ?_⟩
  · simp at hm; subst hm; exact ⟨_, _, _, _, rfl⟩
  · simp only [rangeValOf, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [hv, hf]; rfl

/-- **The acquisition's reply, guard failed**: the response at `0` (the get of `k`) is a range response with `k`'s
value at the state the transaction ran at. -/
theorem aTxn_else (σ : KVState) (k : GoString) (L r : w64) (rs : List OpRespM)
    (hok : txn.txnOk σ.kvs (txnWireOf (aTxn k L)) = false)
    (h : opRespsRel false ((txnWireOf (aTxn k L)).branch false)
      (txn.srvRunTxn r σ.kvs (txnWireOf (aTxn k L))).2.2 rs) :
    rangeAt rs 0 ∧ rangeValOf rs 0 = kvVal σ k := by
  have hb : (txnWireOf (aTxn k L)).branch false = [.get (rangeWireOf (opGetModel k []))] := by
    rw [aTxn_wire]; rfl
  have hres : (txn.srvRunTxn r σ.kvs (txnWireOf (aTxn k L))).2.2 =
      [.range (rangeSel σ.kvs (rangeWireOf (opGetModel k []))) (rangeIn σ.kvs (rangeWireOf (opGetModel k []))).length] := by
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]
  rw [hb, hres] at h
  rcases rs with _ | ⟨m0, ms⟩
  · simp [opRespsRel] at h
  obtain ⟨hm0, -⟩ := h
  obtain ⟨rev, kvs, more, count, rfl, hv⟩ := keyGet_resp _ k _ m0 hm0
  refine ⟨fun m hm => ?_, ?_⟩
  · simp at hm; subst hm; exact ⟨_, _, _, _, rfl⟩
  · simp only [rangeValOf, List.getElem?_cons_zero]
    rw [hv]; rfl

/-- `OpPut(k, "", WithLease(L))`'s transaction operation. -/
theorem ltTxnOpOf_leasePut (k : GoString) (L : w64) :
    txnOpOf (opPutModel k go!"" [withLeaseM L]) = some (.put k go!"" L) := by
  simp [txnOpOf, opPutModel, opFold, withLeaseM, OpFull.putInit, OpFull.newOp, OpModel.zero]

theorem ltNot_leasePutPanics (k : GoString) (L : w64) : ¬ (opPutModel k go!"" [withLeaseM L]).putPanics := by
  simp [OpFull.putPanics, opPutModel, opFold, withLeaseM, OpFull.putInit, OpFull.newOp, OpModel.zero]

/-- **A Put's zero output keeps the base** (an entry not owned answers it). -/
theorem baseStep_put_zero (st : Base) (i : Input) (hk1 : i.Kind' = W64 1) :
    baseStep st i (zero_val Output) st := by
  have hz : (zero_val Output).Val'.length = 0 := rfl
  have he : (zero_val Output).Ev' = W64 0 := rfl
  refine ⟨by simp [outputBytes, encBool, encU64_length, encStr, hz], ?_⟩
  rw [if_neg (by rw [hk1]; decide), if_neg (by rw [he]; rintro ⟨-, h⟩; exact absurd h (by decide))]

end pure

/-! ## One-element slices -/

section slices
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **One comparison** (an `If(c)`'s variadic slice). -/
theorem ltCmpsAt_one (sl : GoSlice) (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel) :
    sl ↦*□ [c] ∗ cmpAt (GF := GF) c m ⊢ cmpsAt sl [m] := by
  iintro ⟨#Hsl, #H1⟩
  iunfold cmpsAt
  iexists [c]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %c' %m' %Hc %Hm
  rcases i with _ | i
  · cases Hc; cases Hm; iexact H1
  · simp at Hc

/-- **One operation** (a `Then(op)`'s variadic slice). -/
theorem ltOpsAt_one (sl : GoSlice) (v1 : go_etcd_io.etcd.client.v3.Op) (o1 : OpFull) :
    sl ↦*□ [v1] ∗ opFullAt (GF := GF) v1 o1 ⊢ opsAt sl [o1] := by
  iintro ⟨#Hsl, #H1⟩
  iunfold opsAt
  iexists [v1]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %v %o %Hv %Ho
  rcases i with _ | i
  · cases Hv; cases Ho; iexact H1
  · simp at Hv

/-- **Two operations** (a `Then(op1, op2)`'s variadic slice). -/
theorem ltOpsAt_two (sl : GoSlice) (vs : List go_etcd_io.etcd.client.v3.Op) (v1 v2 : go_etcd_io.etcd.client.v3.Op)
    (o1 o2 : OpFull) (hvs : vs = [v1, v2]) :
    sl ↦*□ vs ∗ opFullAt (GF := GF) v1 o1 ∗ opFullAt v2 o2 ⊢ opsAt sl [o1, o2] := by
  subst hvs
  iintro ⟨#Hsl, #H1, #H2⟩
  iunfold opsAt
  iexists [v1, v2]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %v %o %Hv %Ho
  rcases i with _ | _ | i
  · cases Hv; cases Ho; iexact H1
  · cases Hv; cases Ho; iexact H2
  · simp at Hv

/-- **One option** (an `OpPut(k, v, opt)`'s variadic slice). -/
theorem ltOptsAt_one (sl : GoSlice) (f : GoFunc) (g : OpFull → OpFull) :
    sl ↦*□ [f] ∗ optSpec (GF := GF) f g ⊢ optsAt sl [g] := by
  iintro ⟨#Hsl, #Hf⟩
  iunfold optsAt
  iexists [f]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %f' %g' %Hf' %Hg'
  rcases i with _ | i
  · cases Hf'; cases Hg'; iexact Hf
  · simp at Hf'

end slices

end leasetiming
end EtcdGrove
end Perennial
