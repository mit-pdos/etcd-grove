/-
**The nesting of the client's transactions and of their replies** (#81, option (1), 2026-12-05): the facts
the Txn models' strict send clause needs of the client and of the server. The client's `txn.Commit` builds
only plain transactions (`TxnModel.plain`), nested three levels (`txnModelDepth_wire_plain`); a reply that
answers a transaction (`opRespsRel`, as `txn.Commit.spec`'s post states it) is at most one level deeper
than the transaction (`txnRespMDepth_le_of_rel`), so a reply to a plain transaction is nested four levels
(`txnRespDepth_le_of_answer`, on its content). Heap-free.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth
public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec
public import Proof.go_etcd_io.etcd.client.v3.KVService

@[expose] public section

namespace Perennial
namespace EtcdGrove

open client EtcdPb

/-! ## The client's transactions -/

theorem txnOpsDepth_plain {os : List TxnOp} (h : ∀ o ∈ os, TxnOp.plain o) : txnOpsDepth os ≤ 2 :=
  txnOpsDepth_le fun o ho => by
    have := h o ho
    cases o <;> simp_all [TxnOp.plain, txnOpDepth]

/-- **A plain transaction is nested three levels.** -/
theorem txnModelDepth_plain (t : TxnModel) (h : TxnModel.plain t) : txnModelDepth t ≤ 3 := by
  have h1 := txnOpsDepth_plain h.1
  have h2 := txnOpsDepth_plain h.2
  unfold txnModelDepth
  split <;> omega

/-- **A plain transaction is nested three levels** on the wire (`txnWireOf`): the request, its
comparisons, a `RequestOp` and its member. -/
theorem txnModelDepth_wire_plain (t : TxnModel) (h : TxnModel.plain t) : txnModelDepth (txnWireOf t) ≤ 3 := by
  have hp := txnWireOf_plain t h
  have h1 := txnOpsDepth_plain hp.1
  have h2 := txnOpsDepth_plain hp.2
  unfold txnModelDepth
  split <;> omega

/-- **A plain transaction is within protobuf-go's recursion limit** (`kVClient.Txn.spec`'s premise). -/
theorem txnModelDepth_wire_plain_limit (t : TxnModel) (h : TxnModel.plain t) :
    txnModelDepth (txnWireOf t) ≤ pbRecursionLimit := by
  have := txnModelDepth_wire_plain t h
  unfold pbRecursionLimit; omega

/-! ## A reply's nesting is bounded by its request's -/

mutual
/-- An operation's response answering it is at most one level deeper. -/
theorem opRespMDepth_le_of_rel (skip : Bool) :
    ∀ (op : TxnOp) (r : TxnOpResult) (m : OpRespM), opRespRel skip op r m → opRespMDepth m ≤ txnOpDepth op + 1
  | .txn cs ts es, r, m, h => by
    have iht := opRespsMDepth_le_of_rel skip ts
    have ihe := opRespsMDepth_le_of_rel skip es
    rcases r with _ | _ | _ | ⟨ok, rs⟩ <;> rcases m with _ | _ | _ | ⟨rev, ok', ms⟩ <;>
      simp only [opRespRel] at h
    obtain ⟨-, h⟩ := h
    simp only [opRespMDepth, txnOpDepth]
    cases ok
    · have := ihe rs ms (by simpa using h)
      split <;> omega
    · have := iht rs ms (by simpa using h)
      split <;> omega
  | .get _, r, m, h => by
    rcases m with _ | _ | _ | ⟨rev, ok', ms⟩
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · rcases r <;> simp only [opRespRel] at h
  | .put .., r, m, h => by
    rcases m with _ | _ | _ | ⟨rev, ok', ms⟩
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · rcases r <;> simp only [opRespRel] at h
  | .delete _, r, m, h => by
    rcases m with _ | _ | _ | ⟨rev, ok', ms⟩
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · rcases r <;> simp only [opRespRel] at h
  | .putKeep .., r, m, h => by
    rcases m with _ | _ | _ | ⟨rev, ok', ms⟩
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · rcases r <;> simp only [opRespRel] at h
  | .putIgnVal .., r, m, h => by
    rcases m with _ | _ | _ | ⟨rev, ok', ms⟩
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · simp only [opRespMDepth, txnOpDepth]; omega
    · rcases r <;> simp only [opRespRel] at h
/-- The responses answering operations are at most one level deeper than the deepest of them. -/
theorem opRespsMDepth_le_of_rel (skip : Bool) :
    ∀ (ops : List TxnOp) (rs : List TxnOpResult) (ms : List OpRespM), opRespsRel skip ops rs ms →
      opRespsMDepth ms ≤ txnOpsDepth ops + 1
  | [], rs, ms, h => by
    rcases rs with _ | ⟨r, rs⟩ <;> rcases ms with _ | ⟨m, ms⟩ <;> simp only [opRespsRel] at h
    simp only [opRespsMDepth]; omega
  | op :: ops, rs, ms, h => by
    have ih1 := opRespMDepth_le_of_rel skip op
    have ih2 := opRespsMDepth_le_of_rel skip ops
    rcases rs with _ | ⟨r, rs⟩ <;> rcases ms with _ | ⟨m, ms⟩ <;> simp only [opRespsRel] at h
    have h1 := ih1 r m h.1
    have h2 := ih2 rs ms h.2
    simp only [opRespsMDepth, txnOpsDepth]; omega
end

/-- **A reply answering a transaction is at most one level deeper than it** (its responses `opRespsRel` to
the taken branch's operations, as `txn.Commit.spec`'s post states it). -/
theorem txnRespMDepth_le_of_rel {skip : Bool} (t : TxnModel) (ok : Bool) (rs : List TxnOpResult)
    (m : TxnRespM) (h : opRespsRel skip (t.branch ok) rs m.resps) : txnRespMDepth m ≤ txnModelDepth t + 1 := by
  have h1 := opRespsMDepth_le_of_rel skip _ rs m.resps h
  have h2 : txnOpsDepth (t.branch ok) ≤ max (txnOpsDepth t.thenOps) (txnOpsDepth t.elseOps) := by
    unfold TxnModel.branch; split <;> omega
  unfold txnRespMDepth txnModelDepth
  split <;> omega

/-- **A reply to a plain transaction is within protobuf-go's recursion limit** (on its content: nested at most
four levels). -/
theorem txnRespDepth_le_of_answer {skip : Bool} (t : TxnModel) (hp : TxnModel.plain t) (ok : Bool)
    (rs : List TxnOpResult) (c : TxnRespC) (h : opRespsRel skip ((txnWireOf t).branch ok) rs (txnRespToM c).resps) :
    txnRespDepth c ≤ pbRecursionLimit := by
  have h1 := txnRespDepth_le_model c
  have h2 := txnRespMDepth_le_of_rel _ ok rs _ h
  have h3 := txnModelDepth_wire_plain t hp
  unfold pbRecursionLimit; omega

end EtcdGrove
end Perennial
