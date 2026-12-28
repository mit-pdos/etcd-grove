/-
**A right to commit, at the adapter's model** (#102 item 14). Lean-first (no Rocq counterpart).

`isEtcdTxnKVR kv pfx R` (InvEtcdTxnOwn.lean) is a KV whose `Commit()` takes a right `R t Φ` for its transaction `t`.
`kmTxnRight γ pfx R` is what makes such a KV of a client of etcd's KV `γ.kv` (`isEtcdTxnKVR_of_right`,
KMTxnRightLinked.lean). From the right for a writing `t`: that `t` is one the client can send (`kmTxnOk`), and the one
update of etcd's KV the transaction makes, which turns into the caller's `Φ` when the reply says what the transaction
met. From the right for one that only reads (`kmTxnReads`): an update that reads the KV, and `Φ`.
`kmTxnRight_reads`: anyone who can read the KV may send transactions that only read.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMRes
public import Proof.go_etcd_io.etcd.client.v3.TxnReplyOwn
public import Proof.go_etcd_io.raft.v3.TracedCap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A writing transaction a client of `γ.kv` can send**, whose reply says what the model's run does: its gets exact and
a nested transaction only first (`txnServed`), nested no deeper than protobuf decodes, and in one of the two classes
etcd's contract covers (no lease named, or, over a KV whose leases can be revoked, leases that must exist). -/
def kmTxnOk (γ : KMNames) (t : TxnModel) : Prop :=
  txn.txnReadonly (txnWireOf t) = false ∧ txnServed t ∧ txnDepthOk (txnWireOf t) ∧
    (txn.txnPlainK (txnWireOf t) ∨ (γ.kv.lm = .revocable ∧ txnPlainL (txnWireOf t)))

/-- **A transaction that only reads**, at the revision it runs at and after the caller's last (linearizable), whose reply
says what the model's run does. -/
def kmTxnReads (t : TxnModel) : Prop :=
  txn.txnReadonly (txnWireOf t) = true ∧ t.linearizable = true ∧
    ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → o.base.rev = W64 0 ∧ o.getExact

/-- **What the reply says of the state `σ` that the transaction `t` met**: a state of etcd's KV, whose revision `t` moved
by one exactly if its results, by the model's run on the state under `pfx`, say it wrote. -/
def kmTxnMet (pfx : GoString) (t : TxnModel) (σ : KVState) : Prop :=
  kvLogOk σ ∧ 1 ≤ σ.rev ∧ kvRevFits σ.rev ∧
    (kvOpStep (.txn (txnWireOf t)) σ).rev =
      if txnWrote (runTxn (W64 ((kvOpStep (.txn (txnWireOf t)) σ).rev : Int))
        (txn.underPfx pfx (mvcc.stateAfter σ.log)) t).2.2 then σ.rev + 1 else σ.rev

/-- **`R` is a right to commit at the adapter's model** (see the file header). The update runs after any changes `l0` the
client has seen. -/
def kmTxnRight (γ : KMNames) (pfx : GoString) (R : TxnRight GF) : IProp GF :=
  iprop(□ ∀ (t : TxnModel) (Φ : w64 → List EtcdKv → IProp GF) (l0 : List (List mvcc.Change)),
    R t Φ -∗ monoListLbOwn γ.ch l0 -∗
      (⌜kmTxnOk γ t⌝ ∗
        kvOpAu1 γ.kv (.txn (txnWireOf t)) (fun σ => iprop(kmWriteQ γ l0 (.txn (txnWireOf t)) σ ∗
          (⌜kmTxnMet pfx t σ⌝ -∗ Φ (W64 ((kvOpStep (.txn (txnWireOf t)) σ).rev : Int))
            (txn.underPfx pfx (mvcc.stateAfter σ.log)))))) ∨
      (⌜kmTxnReads t⌝ ∗ kvReadAu γ.kv (kmSeenQ γ l0) ∗
        ∀ (r : w64) (s : List EtcdKv), ⌜txnWrote (runTxn r s t).2.2 = false⌝ -∗ Φ r s))

instance kmTxnRight_persistent (γ : KMNames) (pfx : GoString) (R : TxnRight GF) :
    Persistent (kmTxnRight γ pfx R) := by
  unfold kmTxnRight; infer_instance

/-- An update fired at most once, its result turned into another. -/
theorem kvOpAu1_wand (γk : KVNames) (op : KVOp) (Q Q' : KVState → IProp GF) :
    kvOpAu1 γk op Q ∗ (∀ σ, Q σ -∗ Q' σ) ⊢ kvOpAu1 γk op Q' := by
  unfold kvOpAu1 kvAu1
  iintro ⟨H, HW⟩
  iapply aupd_wand_post
  iframe H
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexact HW

/-- **Who can read the KV may send transactions that only read it**, with nothing of their own. -/
theorem kmTxnRight_reads (γ : KMNames) (pfx : GoString) (P : TxnModel → Prop) (hP : ∀ t, P t → kmTxnReads t) :
    kmReads γ ⊢ kmTxnRight (GF := GF) γ pfx (shapeRight P) := by
  iintro #H
  unfold kmTxnRight
  iintro !> %t %Φ %l0 HR #Hl
  iunfold shapeRight at HR
  icases HR with ⟨%ht, HΦ⟩
  iright
  isplitl []
  · ipureintro; exact hP t ht
  isplitl []
  · iapply kmReads_seen γ l0 $$ [$H $Hl]
  iintro %r %s -
  iapply HΦ

end defs

end client
end EtcdGrove
end Perennial
