/-
**What etcd's handler refuses of a transaction, on the model** (kvscw P4, #84; T3 of
`/shared/tmp/zeldovich-coordinator/kvscw/post-s1.md`): the wire operations of a transaction model as
the client's builder sends them (`txnReqOp`), the deployments' `--max-txn-ops` (`etcdMaxTxnOps`),
the handler's check on them (`txnRefusal`); the depth bound and the nested shape the view's `Txn`
spec takes (`txnDepthOk`, `txnNestOk`); and the tie to the check the handler runs on a decoded
request (`txnAllCheck_refusal`: the same error, or a put's value/lease error the client's builder
never sends). Heap-free; the view spec's vocabulary (a defs module).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.CheckLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WorkloadDefs
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcd

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace client

open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ### Nested transactions' shape (`notes/txn-nested.md`, N2-N4) -/

mutual
/-- The keys an operation puts, at any depth, both branches. -/
def opPutKeys : TxnOp → List GoString
  | .put k _ _ => [k]
  | .putKeep k _ => [k]
  | .putIgnVal k _ => [k]
  | .txn _ ts es => opsPutKeys ts ++ opsPutKeys es
  | _ => []

/-- The keys a list of operations puts, at any depth. -/
def opsPutKeys : List TxnOp → List GoString
  | [] => []
  | op :: ops => opPutKeys op ++ opsPutKeys ops
end

mutual
/-- The deletes of an operation, at any depth, both branches. -/
def opDelOps : TxnOp → List OpFull
  | .delete o => [o]
  | .txn _ ts es => opsDelOps ts ++ opsDelOps es
  | _ => []

/-- The deletes of a list of operations, at any depth. -/
def opsDelOps : List TxnOp → List OpFull
  | [] => []
  | op :: ops => opDelOps op ++ opsDelOps ops
end

/-- A nested transaction `u` puts no key (at any depth) that a delete of `v` (at any depth)
covers, in the model's sense of a range (`inRange`: the key alone, from the key on for `[0]`,
`[key, rangeEnd)` otherwise). Constrains nothing unless `u` is a nested transaction. -/
def sibOkT (u v : TxnOp) : Prop :=
  match u with
  | .txn _ _ _ => ∀ k ∈ opPutKeys u, ∀ o ∈ opDelOps v, inRange o.key o.base.rangeEnd k = false
  | _ => True

mutual
/-- **No nested transaction puts a key a later sibling deletes**, at every level (the model's
reading of the server's `ReqOp.siblingSafe`; `issues/etcd-txn-check-intervals-sibling.md`: the case
`checkIntervals` does not check). -/
def txnSibSafe : TxnOp → Prop
  | .txn _ ts es => txnSibSafeL ts ∧ txnSibSafeL es
  | _ => True

/-- `txnSibSafe` of each operation, and `sibOkT` of each with every later sibling. -/
def txnSibSafeL : List TxnOp → Prop
  | [] => True
  | u :: us => (∀ v ∈ us, sibOkT u v) ∧ txnSibSafe u ∧ txnSibSafeL us
end

/-- **A writing transaction's nested shape** (a premise; what the server's handler needs of a
writing transaction beyond `txn.txnPlain`, inherited from its `kvDepPre`, D19c):
no get at any depth a sort cut early by a limit (`txn.OpsNoCut`,
`issues/etcd-range-sort-none-limit.md`), and no nested transaction putting a key a later sibling
deletes (`txnSibSafeL`). A transaction of plain operations within the model has it
(`txnNestOk_of_plain`). -/
def txnNestOk (t : TxnModel) : Prop :=
  txn.OpsNoCut t.thenOps ∧ txn.OpsNoCut t.elseOps ∧ txnSibSafeL t.thenOps ∧ txnSibSafeL t.elseOps

/-! ### The handler's check on the model -/

/-- **The examples' `--max-txn-ops`** (`MaxTxnOps`, `dist/DeploymentDefs.lean`; every deployment
runs etcd at `128`). -/
def etcdMaxTxnOps : Nat := 128

/-- A server budget of `W64 128` (`etcdstart.grpcUp`'s `C.n`) is `etcdMaxTxnOps`. -/
theorem sint_etcdMaxTxnOps {n : w64} (h : n = W64 128) : sint.Z n = (etcdMaxTxnOps : Int) := by
  subst h; unfold etcdMaxTxnOps; decide

mutual
/-- **A transaction operation as the client's builder puts it on the wire** (the handler's check's
reading, `v3rpc.ReqOp`): a get's and a delete's request, a put's (`putOfOp`: a keep-lease put at
lease `0`, a keep-value put with no value), a nested transaction's operations likewise. -/
def txnReqOp : TxnOp → v3rpc.ReqOp
  | .get o => .range o
  | .delete o => .delete o
  | .txn cs ts es => .txn cs (txnReqOps ts) (txnReqOps es)
  | .put k v l => .put (putOfOp (.put k v l))
  | .putKeep k v => .put (putOfOp (.putKeep k v))
  | .putIgnVal k l => .put (putOfOp (.putIgnVal k l))

/-- `txnReqOp` of each operation (`txnReqOps_eq`: `List.map txnReqOp`). -/
def txnReqOps : List TxnOp → List v3rpc.ReqOp
  | [] => []
  | op :: ops => txnReqOp op :: txnReqOps ops
end

theorem txnReqOps_eq : ∀ ops : List TxnOp, txnReqOps ops = ops.map txnReqOp
  | [] => rfl
  | op :: ops => by simp only [txnReqOps, List.map_cons, txnReqOps_eq ops]

/-- **etcd's handler check of a transaction** (`kvServer.Txn`: `checkTxnRequest` at the deployment's
`--max-txn-ops`, then `checkIntervals`; `v3rpc.txnAllCheck`) on its wire operations (`txnReqOp`: a
keep-lease put at lease 0, as the client's builder makes it). -/
def txnRefusal (t : TxnModel) : Option v3rpc.CheckErr :=
  v3rpc.txnAllCheck etcdMaxTxnOps t.cmps (t.thenOps.map txnReqOp) (t.elseOps.map txnReqOp)

/-- **A transaction's nesting within protobuf's recursion limit** (what `txn.Commit.specG` takes:
`txnModelDepth t ≤ pbRecursionLimit`). -/
def txnDepthOk (t : TxnModel) : Prop :=
  txnModelDepth t ≤ EtcdPb.pbRecursionLimit

/-! ### The check on a decoded request -/

/-- **Two check outcomes agree but for a put's value or lease error**: the first is the second, or
`ErrGRPCValueProvided`/`ErrGRPCLeaseProvided` (a put whose flag the builder never sets with a value
or a lease). -/
def txnCheckRel (a b : Option v3rpc.CheckErr) : Prop :=
  a = b ∨ a = some .valueProvided ∨ a = some .leaseProvided

/-- The first error of two checks in order. -/
def firstErr (a b : Option v3rpc.CheckErr) : Option v3rpc.CheckErr :=
  match a with
  | some e => some e
  | none => b

theorem txnCheckRel_seq {a a' b b' : Option v3rpc.CheckErr} (ha : txnCheckRel a a')
    (hb : txnCheckRel b b') : txnCheckRel (firstErr a b) (firstErr a' b') := by
  rcases ha with rfl | rfl | rfl
  · cases a with
    | some e => left; rfl
    | none => exact hb
  · right; left; rfl
  · right; right; rfl

theorem putCheck_rel (o : OpFull) :
    txnCheckRel (v3rpc.putCheck o) (v3rpc.putCheck (putOfOp (txn.putTxnOp o))) := by
  have hc : v3rpc.putCheck (putOfOp (txn.putTxnOp o)) =
      if o.key = [] then some .emptyKey else none := by
    unfold txn.putTxnOp
    by_cases h1 : o.ignoreValue = true <;> by_cases h2 : o.ignoreLease = true <;>
      simp [h1, h2, putOfOp, v3rpc.putCheck, txn.putOpOf]
  rw [hc]
  unfold v3rpc.putCheck txnCheckRel
  by_cases hk : o.key = []
  · simp [hk]
  · rw [if_neg hk, if_neg hk]
    by_cases h1 : o.ignoreValue = true ∧ o.val ≠ []
    · rw [if_pos h1]; right; left; rfl
    rw [if_neg h1]
    by_cases h2 : o.ignoreLease = true ∧ o.leaseID ≠ W64 0
    · rw [if_pos h2]; right; right; rfl
    rw [if_neg h2]; left; rfl

theorem txnReqOp_putTxnOp (o : OpFull) :
    txnReqOp (txn.putTxnOp o) = .put (putOfOp (txn.putTxnOp o)) := by
  unfold txn.putTxnOp
  cases o.ignoreValue <;> cases o.ignoreLease <;> rfl

theorem opCheck_txn_eq (n : Int) (cs : List CmpModel) (ts es : List v3rpc.ReqOp) :
    v3rpc.opCheck n (.txn cs ts es) =
      if n < v3rpc.txnWidth cs ts es then some .tooManyOps
      else if cs.any (fun c => decide (c.key = [])) then some .emptyKey
      else match v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) ts with
        | some e => some e
        | none => v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) es := by
  cases h : v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) ts <;> simp [v3rpc.opCheck, h]

theorem toTxnOps_length : ∀ (us : List v3rpc.ReqOp) (ops : List TxnOp),
    v3rpc.ReqOp.toTxnOps us = some ops → ops.length = us.length
  | [], ops, h => by simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h; subst h; rfl
  | u :: us, ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    split at h
    · rename_i t ts' _ h2
      simp only [Option.some.injEq] at h; subst h
      simp only [List.length_cons, toTxnOps_length us ts' h2]
    · cases h

theorem txnReqOps_length (ops : List TxnOp) : (txnReqOps ops).length = ops.length := by
  rw [txnReqOps_eq, List.length_map]

mutual
theorem opCheck_rel : ∀ (n : Int) (u : v3rpc.ReqOp) (op : TxnOp), v3rpc.ReqOp.toTxnOp u = some op →
    txnCheckRel (v3rpc.opCheck n u) (v3rpc.opCheck n (txnReqOp op))
  | n, .range o, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h; subst h
    left; simp only [txnReqOp, v3rpc.opCheck]
  | n, .put o, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h; subst h
    rw [txnReqOp_putTxnOp]
    simp only [v3rpc.opCheck]
    exact putCheck_rel o
  | n, .delete o, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h; subst h
    left; simp only [txnReqOp, v3rpc.opCheck]
  | n, .txn cs ts es, op, h => by
    simp only [v3rpc.ReqOp.toTxnOp] at h
    split at h
    · rename_i ts' es' h1 h2
      simp only [Option.some.injEq] at h; subst h
      have hw : v3rpc.txnWidth cs (txnReqOps ts') (txnReqOps es') = v3rpc.txnWidth cs ts es := by
        simp only [v3rpc.txnWidth, txnReqOps_length, toTxnOps_length ts ts' h1,
          toTxnOps_length es es' h2]
      simp only [txnReqOp]
      rw [opCheck_txn_eq, opCheck_txn_eq, hw]
      by_cases hw1 : n < v3rpc.txnWidth cs ts es
      · simp only [hw1, ↓reduceIte]; left; rfl
      by_cases hc1 : (cs.any fun c => decide (c.key = [])) = true
      · simp only [hw1, hc1, ↓reduceIte]; left; rfl
      simp only [hw1, hc1, ↓reduceIte, Bool.false_eq_true]
      exact txnCheckRel_seq (a := v3rpc.opsCheck _ ts) (b := v3rpc.opsCheck _ es)
        (opsCheck_rel _ ts ts' h1) (opsCheck_rel _ es es' h2)
    · cases h
  | n, .empty, op, h => by simp only [v3rpc.ReqOp.toTxnOp, reduceCtorEq] at h

theorem opsCheck_rel : ∀ (n : Int) (us : List v3rpc.ReqOp) (ops : List TxnOp),
    v3rpc.ReqOp.toTxnOps us = some ops →
    txnCheckRel (v3rpc.opsCheck n us) (v3rpc.opsCheck n (txnReqOps ops))
  | n, [], ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h; subst h
    left; rfl
  | n, u :: us, ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    split at h
    · rename_i op ops' h1 h2
      simp only [Option.some.injEq] at h; subst h
      simp only [txnReqOps]
      rw [v3rpc.opsCheck_cons, v3rpc.opsCheck_cons]
      exact txnCheckRel_seq (a := v3rpc.opCheck n u) (b := v3rpc.opsCheck n us)
        (opCheck_rel n u op h1) (opsCheck_rel n us ops' h2)
    · cases h
end

theorem putOfOp_putTxnOp_key (o : OpFull) : (putOfOp (txn.putTxnOp o)).key = o.key := by
  unfold txn.putTxnOp
  cases o.ignoreValue <;> cases o.ignoreLease <;> rfl

/-- The checked levels' puts and deletes of the wire operations are those of the decoded ones. -/
theorem levelPutsDels_eq : ∀ (us : List v3rpc.ReqOp) (ops : List TxnOp),
    v3rpc.ReqOp.toTxnOps us = some ops →
    v3rpc.levelPuts (txnReqOps ops) = v3rpc.levelPuts us ∧
      v3rpc.levelDels (txnReqOps ops) = v3rpc.levelDels us
  | [], ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl⟩
  | u :: us, ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    split at h
    · rename_i op ops' h1 h2
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ih1, ih2⟩ := levelPutsDels_eq us ops' h2
      cases u with
      | range o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        refine ⟨?_, ?_⟩ <;> simp only [txnReqOps, txnReqOp, v3rpc.levelPuts, v3rpc.levelDels, ih1, ih2]
      | put o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        refine ⟨?_, ?_⟩ <;> simp only [txnReqOps, txnReqOp_putTxnOp, v3rpc.levelPuts,
          v3rpc.levelDels, ih1, ih2, putOfOp_putTxnOp_key]
      | delete o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        refine ⟨?_, ?_⟩ <;> simp only [txnReqOps, txnReqOp, v3rpc.levelPuts, v3rpc.levelDels, ih1, ih2]
      | txn cs ts es =>
        simp only [v3rpc.ReqOp.toTxnOp] at h1
        split at h1
        · simp only [Option.some.injEq] at h1; subst h1
          refine ⟨?_, ?_⟩ <;> simp only [txnReqOps, txnReqOp, v3rpc.levelPuts, v3rpc.levelDels, ih1, ih2]
        · cases h1
      | empty => simp only [v3rpc.ReqOp.toTxnOp, reduceCtorEq] at h1
    · cases h

theorem ivFinish_eq (us : List v3rpc.ReqOp) (ops : List TxnOp)
    (h : v3rpc.ReqOp.toTxnOps us = some ops) :
    v3rpc.ivFinish (txnReqOps ops) = v3rpc.ivFinish us := by
  obtain ⟨hp, hd⟩ := levelPutsDels_eq us ops h
  funext nest
  simp only [v3rpc.ivFinish, hp, hd]

/-- **`checkIntervals` reads the same of the wire operations as of the decoded ones** (put keys,
delete intervals, nesting). -/
theorem ivNest_eq : ∀ (us : List v3rpc.ReqOp) (ops : List TxnOp),
    v3rpc.ReqOp.toTxnOps us = some ops →
    v3rpc.ivNest (txnReqOps ops) = v3rpc.ivNest us
  | [], ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h; subst h
    rfl
  | u :: us, ops, h => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    split at h
    · rename_i op ops' h1 h2
      simp only [Option.some.injEq] at h; subst h
      have ih := ivNest_eq us ops' h2
      cases u with
      | range o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        simp only [txnReqOps, txnReqOp, v3rpc.ivNest, ih]
      | put o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        simp only [txnReqOps, txnReqOp_putTxnOp, v3rpc.ivNest, ih]
      | delete o =>
        simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h1; subst h1
        simp only [txnReqOps, txnReqOp, v3rpc.ivNest, ih]
      | txn cs ts es =>
        simp only [v3rpc.ReqOp.toTxnOp] at h1
        split at h1
        · rename_i ts' es' g1 g2
          simp only [Option.some.injEq] at h1; subst h1
          have it := ivNest_eq ts ts' g1
          have ie := ivNest_eq es es' g2
          simp only [txnReqOps, txnReqOp, v3rpc.ivNest, ih, it, ie, ivFinish_eq ts ts' g1,
            ivFinish_eq es es' g2]
        · cases h1
      | empty => simp only [v3rpc.ReqOp.toTxnOp, reduceCtorEq] at h1
    · cases h
termination_by us => sizeOf us

theorem ivCheck_eq (us : List v3rpc.ReqOp) (ops : List TxnOp)
    (h : v3rpc.ReqOp.toTxnOps us = some ops) :
    v3rpc.ivCheck (txnReqOps ops) = v3rpc.ivCheck us := by
  simp only [v3rpc.ivCheck, ivNest_eq us ops h, ivFinish_eq us ops h]

/-- **The handler's check of a decoded transaction request is the model's refusal** (`txnRefusal`),
but for a put's value or lease error (`txnCheckRel`): at the deployment's budget, of a request whose
model is `t`. -/
theorem txnAllCheck_refusal {n : Int} {t : TxnModel} {ts es : List v3rpc.ReqOp}
    (hn : n = (etcdMaxTxnOps : Int)) (h : v3rpc.txnModelOf t.cmps ts es = some t) :
    txnCheckRel (v3rpc.txnAllCheck n t.cmps ts es) (txnRefusal t) := by
  have h12 : v3rpc.ReqOp.toTxnOps ts = some t.thenOps ∧ v3rpc.ReqOp.toTxnOps es = some t.elseOps := by
    unfold v3rpc.txnModelOf at h
    split at h
    · rename_i ts' es' h1 h2
      simp only [Option.some.injEq] at h
      rw [← h]; exact ⟨h1, h2⟩
    · cases h
  obtain ⟨h1, h2⟩ := h12
  subst hn
  unfold txnRefusal v3rpc.txnAllCheck v3rpc.txnCheck
  rw [← txnReqOps_eq, ← txnReqOps_eq, ivCheck_eq ts _ h1, ivCheck_eq es _ h2]
  have hop : v3rpc.ReqOp.toTxnOp (.txn t.cmps ts es) = some (.txn t.cmps t.thenOps t.elseOps) := by
    simp only [v3rpc.ReqOp.toTxnOp, h1, h2]
  have hc := opCheck_rel (etcdMaxTxnOps : Int) _ _ hop
  simp only [txnReqOp] at hc
  exact txnCheckRel_seq (a := v3rpc.opCheck _ (.txn t.cmps ts es)) hc (Or.inl rfl)

/-- A put's value or lease error has no KV refusal's description. -/
theorem checkRel_desc {a : v3rpc.CheckErr} {b : Option v3rpc.CheckErr} (h : txnCheckRel (some a) b) :
    some a = b ∨ a.desc ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs := by
  rcases h with h | h | h
  · exact Or.inl h
  · simp only [Option.some.injEq] at h; subst h
    right; unfold v3rpc.CheckErr.desc go_etcd_io.etcd.cache.v3.kvRefusalDescs
      go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
      go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide
  · simp only [Option.some.injEq] at h; subst h
    right; unfold v3rpc.CheckErr.desc go_etcd_io.etcd.cache.v3.kvRefusalDescs
      go_etcd_io.etcd.cache.v3.keyNotFoundDesc go_etcd_io.etcd.cache.v3.dupKeyDesc
      go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide

/-! ### The handler's refusal of a model transaction is never key-not-found's (kvscw, #84) -/

mutual
/-- The check of a model operation's wire form (`txnReqOp`) never answers `ErrGRPCKeyNotFound`: that
is the check's answer to an empty operation only, which the client's builder never sends. -/
theorem opCheck_txnReqOp_ne : ∀ (n : Int) (op : TxnOp),
    v3rpc.opCheck n (txnReqOp op) ≠ some .keyNotFound
  | n, .get o => by
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.rangeCheck]; (repeat' split) <;> simp
  | n, .delete o => by
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.deleteCheck]; (repeat' split) <;> simp
  | n, .put k v l => by
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.putCheck]; (repeat' split) <;> simp
  | n, .putKeep k v => by
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.putCheck]; (repeat' split) <;> simp
  | n, .putIgnVal k l => by
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.putCheck]; (repeat' split) <;> simp
  | n, .txn cs ts es => by
    simp only [txnReqOp]
    rw [opCheck_txn_eq]
    have h1 := opsCheck_txnReqOps_ne (n - v3rpc.txnWidth cs (txnReqOps ts) (txnReqOps es)) ts
    have h2 := opsCheck_txnReqOps_ne (n - v3rpc.txnWidth cs (txnReqOps ts) (txnReqOps es)) es
    (repeat' split) <;> simp_all

/-- `opCheck_txnReqOp_ne` of each operation. -/
theorem opsCheck_txnReqOps_ne : ∀ (n : Int) (ops : List TxnOp),
    v3rpc.opsCheck n (txnReqOps ops) ≠ some .keyNotFound
  | n, [] => by simp [txnReqOps, v3rpc.opsCheck]
  | n, op :: ops => by
    simp only [txnReqOps]
    rw [v3rpc.opsCheck_cons]
    have h1 := opCheck_txnReqOp_ne n op
    have h2 := opsCheck_txnReqOps_ne n ops
    split <;> simp_all
end

/-- **The handler never refuses a model transaction with key-not-found** (`txnRefusal`): its
key-not-found refusal is the apply's (`txnRefusedAt`). -/
theorem txnRefusal_ne_keyNotFound (t : TxnModel) : txnRefusal t ≠ some .keyNotFound := by
  unfold txnRefusal v3rpc.txnAllCheck v3rpc.txnCheck
  rw [← txnReqOps_eq, ← txnReqOps_eq]
  have h := opCheck_txnReqOp_ne (etcdMaxTxnOps : Int) (.txn t.cmps t.thenOps t.elseOps)
  simp only [txnReqOp] at h
  split
  · simp_all
  · split <;> simp

/-- A refusal's description is not key-not-found's. -/
theorem txnRefusal_desc_ne {t : TxnModel} {e : v3rpc.CheckErr} (h : txnRefusal t = some e) :
    e.desc ≠ go_etcd_io.etcd.cache.v3.keyNotFoundDesc := by
  intro hd
  apply txnRefusal_ne_keyNotFound t
  rw [h]
  cases e <;> first
    | rfl
    | (exfalso; revert hd; unfold v3rpc.CheckErr.desc go_etcd_io.etcd.cache.v3.keyNotFoundDesc; decide)

end client
end EtcdGrove
end Perennial
