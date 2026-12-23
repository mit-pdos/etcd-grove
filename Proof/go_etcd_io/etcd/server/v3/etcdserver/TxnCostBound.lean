/-
**A decoded transaction's quota cost is bounded by its bytes** (#89 step 3, ported 2026-12-23): `BackendQuota.Cost`
of a transaction (`storage.txnCost`; `server/storage/quota.go`: `256` and the lengths per put) is at most `128` per
byte of the request it was decoded from (`irrDecode_txnCost_le`), so a request of fewer than `2 ^ 56` bytes fits
Go's `int` (`irrDecode_rqTxnFits`), which is what makes the capped applier's refusal exact. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.CappedRefuse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section txnCostBound
open EtcdPb

mutual
/-- A `RequestOp`'s cost (`costTxnReq`) is at most `64` per byte of its record (its size and the `2` bytes, at
least, of its tag and length): a put's `256 + k + v` against at least `4 + k + v` bytes. -/
theorem reqOpCost_le : ∀ o : ReqOpC, storage.opCost (apply.reqOpOfC o) ≤ 64 * (2 + reqOpSize o)
  | ⟨none, _⟩ => by simp [apply.reqOpOfC, storage.opCost, storage.opsCost]
  | ⟨some (.range _), _⟩ => by simp [apply.reqOpOfC, storage.opCost]
  | ⟨some (.delRange _), _⟩ => by simp [apply.reqOpOfC, storage.opCost]
  | ⟨some (.put r), uf⟩ => by
    have h1 := length_le_lenSize r.key
    have h2 := length_le_lenSize r.value
    have h3 := varintSize_pos1 (putReqSize r)
    have hp : r.key.length + r.value.length ≤ putReqSize r := by unfold putReqSize; omega
    simp only [apply.reqOpOfC, storage.opCost, storage.putCost, apply.putOfC, txn.putOpOf, reqOpSize, msgLen]
    omega
  | ⟨some (.txn t), uf⟩ => by
    have h := txnReqCost_le t
    have h3 := varintSize_pos1 (txnReqSize t)
    simp only [apply.reqOpOfC, storage.opCost, reqOpSize, msgLen]
    unfold storage.txnCost at h
    omega
/-- **A `TxnRequest`'s cost (`costTxn`) is at most `64` per byte of its encoding.** -/
theorem txnReqCost_le : ∀ t : TxnReqC, storage.txnCost (apply.txnOfC t) ≤ 64 * txnReqSize t
  | .mk cs ss fs uf => by
    have h1 := reqOpsCost_le ss
    have h2 := reqOpsCost_le fs
    simp only [storage.txnCost, apply.txnOfC, txnReqSize]
    exact Nat.max_le.2 ⟨by omega, by omega⟩
/-- A branch's sum. -/
theorem reqOpsCost_le : ∀ os : List ReqOpC, storage.opsCost (apply.reqOpsOfC os) ≤ 64 * reqOpsSize os
  | [] => by simp [apply.reqOpsOfC, storage.opsCost, reqOpsSize]
  | o :: os => by
    have h1 := reqOpCost_le o
    have h2 := reqOpsCost_le os
    have h3 := varintSize_pos1 (reqOpSize o)
    simp only [apply.reqOpsOfC, storage.opsCost, reqOpsSize, msgLen]
    omega
end

/-- **A decoded transaction costs at most `128` per byte of its encoding** (#89 step 3, STEP2.md §3.2): `64` per
byte of the decoded content's size (`txnReqCost_le`), which is at most twice the bytes' (`irrDecodeC_size`). -/
theorem irrDecode_txnCost_le [GooseExts] {bs : List w8} {rq : apply.IRRModel} (h : apply.irrDecode bs = some rq)
    {tw : txn.TxnModelW} (hw : rq.txnW = some tw) : storage.txnCost tw ≤ 128 * bs.length := by
  obtain ⟨c, hc, -, rfl⟩ := apply.irrDecode_eq_some h
  have hs := irrDecodeC_size hc
  simp only [apply.irrOfC] at hw
  cases ht : c.txn with
  | none => rw [ht] at hw; cases hw
  | some t =>
    rw [ht] at hw
    cases hw
    have h1 := txnReqCost_le t
    have h2 : txnReqSize t ≤ irrSize c := by
      simp only [irrSize, ht, Option.map_some, optLenSizeT]
      have : irrWTxn.size t = txnReqSize t := rfl
      omega
    omega

end txnCostBound

/-- **A request decoded from fewer than `2 ^ 56` bytes fits the quota's `int`** (`rqOk .txn`'s `txnCostFits`,
#89 step 3: the producer, beside `irrPutsLe`'s, at `processInternalRaftRequestOnce`'s `MaxRequestBytes` check). -/
theorem irrDecode_rqTxnFits [GooseExts] {bs : List w8} {rq : apply.IRRModel} (h : apply.irrDecode bs = some rq)
    (hb : bs.length < 2 ^ 56) : apply.rqTxnFits rq :=
  fun _ hw => by have := irrDecode_txnCost_le h hw; unfold storage.txnCostFits; omega

end EtcdGrove
end Perennial
