/-
**The KV refusals at a state** (kvscw, #84; T2's `putRefusedAt`, T3's `txnRefusedAt`): the states at
which the apply refuses a flagged put or a writing transaction with `ErrKeyNotFound`. Moved here from
`ReqOn.lean` (2026-12-06, srv9; names and statements unchanged) so that the client's view
(`client/v3/KVService.lean`, below `ReqOn` in the import order) can name them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-- **A put refused at the state `σ`** (kvscw, #84; T2's `putRefusedAt`): a flagged put
(`IgnoreValue`/`IgnoreLease`) of a key missing at `σ` (etcd's `checkAndGetPrevKV`: `ErrKeyNotFound`,
at the apply; `kvOpStep` leaves `σ`). -/
def putRefusedAt (o : OpFull) (σ : KVState) : Prop :=
  txn.needsPrev o = true ∧ (mvcc.findKey o.key σ.kvs).isNone

/-- **A transaction refused at the state `σ`** (kvscw, #84; T3's `txnRefusedAt`): a writing
transaction whose taken branch has a flagged put of a key missing at `σ` (`checkTxn`:
`ErrKeyNotFound`). -/
def txnRefusedAt (t : TxnModel) (σ : KVState) : Prop :=
  txn.txnReadonly t = false ∧ ¬ txn.PathsIgnOk σ.kvs (t.branch (txn.txnOk σ.kvs t))

end EtcdGrove
end Perennial
