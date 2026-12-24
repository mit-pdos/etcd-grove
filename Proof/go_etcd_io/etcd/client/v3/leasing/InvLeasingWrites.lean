/-
The leasing KV's transactions (`leasingTxn`, `InvLeasingShapes.lean`) at a KV whose history keeps an
invariant `γ.W` (`KMNames`, `EtcdModelKV.lean`): which facts such a KV needs to accept them. Lean-first
(no Rocq counterpart). See `decisions.md`, "Leasing: the KV premise by transaction shape".

* `LeasingWrites γ pfx U`: every transaction a leasing KV of prefix `pfx` sends keeps `γ.W`, the
  user's admitted by `U` (as `ContenderWrites` for the lock and election recipes). True for a KV that
  accepts everything (`of_writable`) and, for a real invariant, `of_onePut`: each revision puts at most
  one key of a set `P`, if the user's transactions do.
* `leasingTxn_mode`, `leasingTxn_commitMode`: each is a writing transaction in one of the two classes
  the deployed `Commit` serves (`kmCommitMode`): only `acquire` names a lease, so if the user's
  transactions name none, every other one is plain but for puts that keep the key's lease
  (`txnPlainK`), and `acquire` needs a KV that grants leases.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingShapes
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMTxn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode mvcc client concurrency go_etcd_io.etcd.server.v3.etcdserver

/-! ## The invariant -/

/-- **A leasing KV's transactions keep `γ.W`**: those of the prefix `pfx`, the user's admitted by `U`. -/
structure LeasingWrites (γ : KMNames) (pfx : GoString) (U : TxnModel → Prop) : Prop where
  txn : ∀ t : TxnModel, leasingTxn pfx U t → ∀ σ : KVState, γ.W σ.changes →
    γ.W (kvOpStep (.txn (txnWireOf t)) σ).changes

theorem LeasingWrites.of_writable (γ : KMNames) [KMWritable γ] (pfx : GoString)
    (U : TxnModel → Prop) : LeasingWrites γ pfx U where
  txn _ _ := KMWritable.keep _

/-- The transaction puts at most one key of `P`, whichever branches run. -/
def putsOne (P : GoString → Prop) (t : TxnModel) : Prop :=
  ∃ k, ∀ k' ∈ opsPutKeys t.thenOps ++ opsPutKeys t.elseOps, P k' → k' = k

theorem opsPutKeys_gets (fs : List OpFull) : opsPutKeys (fs.map TxnOp.get) = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [opsPutKeys, opPutKeys, ih]

/-- **Leasing keeps "each revision puts at most one key of `P`"** if its user's transactions do. -/
theorem LeasingWrites.of_onePut (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (pfx : GoString) (U : TxnModel → Prop) (hU : ∀ t, U t → putsOne P t) : LeasingWrites γ pfx U where
  txn t ht σ h := by
    rw [hW] at h ⊢
    refine onePutLog_step P (.txn (txnWireOf t)) ?_ σ h
    have hb : ∀ b, ∃ k, ∀ k' ∈ opsPutKeys (t.branch b), P k' → k' = k := by
      have hs : ∀ top, putsOne P (singleTxn top) → ∃ k, ∀ k' ∈ opPutKeys top, P k' → k' = k := by
        rintro top ⟨k, hk⟩
        exact ⟨k, fun k' h' => hk k' (by simpa [singleTxn, opsPutKeys] using h')⟩
      intro b
      cases ht with
      | acquire k id o _ _ =>
        exact ⟨pfx ++ k, by cases b <;> simp [TxnModel.branch, acquireTxn, opsPutKeys, opPutKeys]⟩
      | modify k top g _ hu =>
        obtain ⟨k', hk'⟩ := hs top (hU _ hu)
        exact ⟨k', by cases b <;> simpa [TxnModel.branch, opsPutKeys] using hk'⟩
      | revoke k top g hr =>
        cases b with
        | false => exact ⟨pfx ++ k, by simp [TxnModel.branch, opsPutKeys, opPutKeys]⟩
        | true =>
          rcases hr with ⟨o, rfl, _⟩ | ⟨_, hu⟩
          · exact ⟨k, by simp [TxnModel.branch, opsPutKeys, opPutKeys]⟩
          · obtain ⟨k', hk'⟩ := hs top (hU _ hu)
            exact ⟨k', by simpa [TxnModel.branch, opsPutKeys] using hk'⟩
      | deleteRange k e m _ _ =>
        exact ⟨k, by cases b <;> simp [TxnModel.branch, drpcTxn, opsPutKeys, opPutKeys]⟩
      | rescind k g =>
        exact ⟨k, by cases b <;> simp [TxnModel.branch, opsPutKeys, opPutKeys]⟩
      | user u gs fs hu _ _ =>
        obtain ⟨k, hk⟩ := hU u hu
        cases b with
        | false => exact ⟨k, by simp [TxnModel.branch, opsPutKeys_gets]⟩
        | true => exact ⟨k, by simpa [TxnModel.branch, opsPutKeys, opPutKeys] using hk⟩
    intro b
    obtain ⟨k, hk⟩ := hb b
    refine ⟨k, ?_⟩
    have he : opsPutKeys ((txnWireOf t).branch b) = opsPutKeys (t.branch b) := by
      cases b <;> simp only [TxnModel.branch, txnWireOf, Bool.false_eq_true, ↓reduceIte] <;>
        exact opsPutKeys_wire _
    rw [he]
    exact hk

/-! ## What the deployed `Commit` serves -/

theorem opsPlainK_gets (fs : List OpFull) (h : ∀ f ∈ fs, f.base.rev = W64 0) :
    txn.opsPlainK ((fs.map TxnOp.get).map opWire) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    simp only [List.map_cons, txn.opsPlainK, opWire, txn.opPlainK, (wire_fields _).2.2.1]
    exact ⟨h f List.mem_cons_self, ih fun f' hf => h f' (List.mem_cons_of_mem _ hf)⟩

/-- **Every transaction of leasing writes, in a class the deployed `Commit` serves**, if the user's
transactions name no lease (`txnPlainK`): only `acquire` is a leased one. -/
theorem leasingTxn_mode {pfx : GoString} {U : TxnModel → Prop}
    (hU : ∀ t, U t → txn.txnPlainK (txnWireOf t)) {t : TxnModel} (ht : leasingTxn pfx U t) :
    txn.txnReadonly (txnWireOf t) = false ∧
      (txn.txnPlainK (txnWireOf t) ∨ txnPlainL (txnWireOf t)) := by
  have hrev (o : OpFull) (h : o.base.rev = W64 0) : (rangeWireOf o).base.rev = W64 0 := by
    rw [(wire_fields _).2.2.1]; exact h
  have hs : ∀ top, U (singleTxn top) → txn.opPlainK (opWire top) := by
    intro top hu
    have := (hU _ hu).1
    simpa [singleTxn, txnWireOf, txn.opsPlainK] using this
  have hw : ∀ k top, writesKey k top → txn.opIsGet (opWire top) = false := by
    intro k top h
    cases top <;> first | (simp [opWire, txn.opIsGet]; done) | (simp [writesKey, opTarget] at h; done)
  cases ht with
  | acquire k id o _ ho =>
    refine ⟨by simp [txn.txnReadonly, txn.opIsGet, txnWireOf, opWire, acquireTxn], Or.inr ?_⟩
    have h2 := hrev (opGetModel (pfx ++ k) []) (by simp [op_simps])
    simp [txnPlainL, txn.txnLeased, txn.txnNoKeep, txn.opsLeased, txn.opsNoKeep, txn.opLeased,
      txn.opNoKeep, txnWireOf, opWire, acquireTxn, hrev o ho.2.2.1, h2]
  | modify k top g hk hu =>
    refine ⟨by simp [txn.txnReadonly, txnWireOf, hw k top hk], Or.inl ?_⟩
    simp [txn.txnPlainK, txn.opsPlainK, txnWireOf, hs top hu]
  | revoke k top g hr =>
    refine ⟨by simp [txn.txnReadonly, txnWireOf, opWire, txn.opIsGet], Or.inl ?_⟩
    have ht : txn.opPlainK (opWire top) := by
      rcases hr with ⟨o, rfl, ho⟩ | ⟨_, hu⟩
      · simpa [opWire, txn.opPlainK] using hrev o ho.2.2.1
      · exact hs top hu
    simp [txn.txnPlainK, txn.opsPlainK, txnWireOf, ht, opWire, txn.opPlainK]
  | deleteRange k e m _ _ =>
    refine ⟨by simp [txn.txnReadonly, txn.opIsGet, txnWireOf, opWire, drpcTxn], Or.inl ?_⟩
    have h := hrev (opGetModel k [withRangeM e, withKeysOnlyM]) (by simp [op_simps])
    simp [txn.txnPlainK, txn.opsPlainK, txnWireOf, opWire, txn.opPlainK, drpcTxn, h]
  | rescind k g =>
    refine ⟨by simp [txn.txnReadonly, txn.opIsGet, txnWireOf, opWire], Or.inl ?_⟩
    simp [txn.txnPlainK, txn.opsPlainK, txnWireOf, opWire, txn.opPlainK]
  | user u gs fs hu _ hf =>
    refine ⟨by simp [txn.txnReadonly, txn.opIsGet, txnWireOf, opWire], Or.inl ⟨?_, ?_⟩⟩
    · have h := hU u hu
      simp only [txn.txnPlainK, txnWireOf] at h
      simpa [txnWireOf, opWire, txn.opsPlainK, txn.opPlainK] using h
    · refine opsPlainK_gets fs fun f hf' => ?_
      obtain ⟨k, e, rfl⟩ := hf f hf'
      simp [leaseKeysGet, op_simps]

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `leasingTxn_mode` as the deployed `Commit`'s premise (`kv_txn_commit_km_mode`), at a KV that
grants leases. -/
theorem leasingTxn_commitMode (api : Loc) (γ : KMNames) (hl : γ.kv.lm = .revocable)
    {pfx : GoString} {U : TxnModel → Prop} (hU : ∀ t, U t → txn.txnPlainK (txnWireOf t))
    {t : TxnModel} (ht : leasingTxn pfx U t) :
    isKvL (GF := GF) api γ.kv none false ⊢ kmCommitMode api γ t := by
  obtain ⟨hro, hm⟩ := leasingTxn_mode hU ht
  iintro #Hw
  unfold kmCommitMode
  iright
  isplitl []
  · ipureintro; exact hro
  rcases hm with h | h
  · ileft; ipureintro; exact h
  · iright
    iframe Hw
    ipureintro; exact ⟨hl, h⟩

end leasing
end EtcdGrove
end Perennial
