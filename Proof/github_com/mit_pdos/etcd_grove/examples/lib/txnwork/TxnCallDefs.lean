/-
Lean-first (no Rocq counterpart).

# txnwork: what `callTxn`'s spec is written in (kvscw, #84, 2026-12-06)

`callTxn(cli, in)` builds `cli.Txn(ctx).If(..).Then(..).Else(..)` for `in`'s top transaction, every
depth (`opsOf`), so the builder holds `txnOfIn x` and the wire request is `txW x` (`txnWireOf`).
Its spec is stated at that wire level, as `txn.Commit.spec`'s for a client that sends a write once:

- `txnUpd`: the update the caller passes (`Commit`'s, at `dup = false`): none if the handler's check
  refuses the request (`txnRefusal`); for a read-only one, none or a persistent read; for a writing
  one, the transaction's step (`kvOpStep`);
- `txnResAt`: the result it gives at the state `σ` the update fired at;
- `txnOkAt`: the reply's verdict, responses and revision as the server's run at `σ`.

The comparison with the Go model's output (`mrunL`, `outEqualL`) is the caller's (`RunRefine.lean`'s
`mrunL_txn_state`/`_dup`/`_knf`, `IvRefine.lean`'s `txnRefusal_iff`, `IgnRefine.lean`'s
`txnRefusedAt_iff`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RunRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI client

/-- **The wire transaction of `x`**: what `callTxn`'s builder sends. -/
abbrev txW [GooseExts] (x : InM) : TxnModel := txnWireOf (txnOfIn x)

section pure
variable [GooseExts]

/-- **A committed transaction's reply** at the state `σ` (`txn.Commit.spec`'s post): the verdict `ok`,
the responses `ms` and the revision `rv` the server's run of `t` at `σ` gives; `σ` a small log's state,
and the state after a writing one's; `t` refused neither at `σ` nor by the handler's check. -/
def txnOkAt (t : TxnModel) (σ : KVState) (ok : Bool) (ms : List OpRespM) (rv : w64) : Prop :=
  ok = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
  opRespsRel false (t.branch ok) (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 ms ∧
  rv = W64 ((if txn.txnReadonly t then σ.rev else
    (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
  kvRevFits σ.rev ∧ kvLogOk σ ∧
  (txn.txnReadonly t = false →
    kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1)) ∧
  ¬ txnRefusedAt t σ ∧ txnRefusal t = none

/-- **A committed transaction's reply, read at `σ`** (`txnOkAt` without its facts about `σ`'s log):
the verdict, the responses and the revision of the server's run of `t` at `σ`, `t` refused neither at
`σ` nor by the handler's check. What `txn_outEqualW` reads; it holds at a view of the store, whose log
`txnOkAt`'s `kvLogOk` does not describe (the namespace wrapper, etcd-grove#100). -/
def txnOkAtW (t : TxnModel) (σ : KVState) (ok : Bool) (ms : List OpRespM) (rv : w64) : Prop :=
  ok = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
  opRespsRel false (t.branch ok) (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 ms ∧
  rv = W64 ((if txn.txnReadonly t then σ.rev else
    (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
  ¬ txnRefusedAt t σ ∧ txnRefusal t = none

theorem txnOkAt.weak {t : TxnModel} {σ : KVState} {ok : Bool} {ms : List OpRespM} {rv : w64}
    (h : txnOkAt t σ ok ms rv) : txnOkAtW t σ ok ms rv :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `txnWireOf (txnOfIn x)`'s branch `ok` is the top transaction's branch, on the wire. -/
theorem txW_branch (x : InM) (ok : Bool) :
    (txW x).branch ok = (txnOpsL x (-1) (branchL (topTxL x) ok)).map opWire := by
  cases ok <;> rfl

/-- The top transaction's branches are the input's operations. -/
theorem branchL_top_ops (x : InM) (ok : Bool) : ∀ op ∈ branchL (topTxL x) ok, op ∈ allOpsL x := by
  intro op hop
  cases ok <;> simp_all [branchL, topTxL, allOpsL]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The update `callTxn` takes** for `t` (`txn.Commit.spec`'s, a write sent once): none if the
handler's check refuses `t`; for a read-only `t`, none or a persistent linearizable read; for a writing
(plain) one, the atomic update by its step. -/
def txnUpd (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(⌜txnRefusal t ≠ none⌝ ∨
    (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
      (⌜txn.txnReadonly t = true ∧ txn.txnServedLocally t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ txn.txnPlainK t⌝ ∗
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)))

/-- **The result a committed `t` gives** at the state `σ` its update fired at. -/
def txnResAt (t : TxnModel) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  if txn.txnReadonly t then (if txn.txnServedLocally t then iprop(True) else iprop(□ Q σ)) else Q σ

/-- `txn.Commit.spec`'s result gives `txnResAt`, which leaves out what a serializable read-only transaction's
reply says of its state (`client.kvPast`). -/
theorem txnResAt_of_commit (γ : KVNames) (t : TxnModel) (Q : KVState → IProp GF) (σ : KVState) :
    (if txn.txnReadonly t then
      (if txn.txnServedLocally t then iprop(client.kvPast γ σ) else iprop(□ Q σ)) else Q σ) ⊢
      txnResAt t Q σ := by
  unfold txnResAt
  cases txn.txnReadonly t <;> cases txn.txnServedLocally t <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> iintro H <;> first | iexact H | itrivial

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
