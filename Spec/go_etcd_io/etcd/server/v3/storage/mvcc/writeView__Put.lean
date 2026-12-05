/-
`writeView.Put` (kv_view.go). Lean-first (no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.TxnSteps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `wv.Put(key, value, lease)`: a write transaction of one put, committed: the new revision
(`ilog`'s length, for the committed log `ilog` the transaction found) is certified. Under the
batch lock, by the critical-section contract (`csContract`: the store's hook on `Pre`, the
caller's update to `Post` before `Unlock`). For a store without watchers (`γ.watchQ = false`, unit
W-K: the watchable store replaces the views). (Unit T3, L2b, 2026-10-25) The lease owner's item
map `I` is that of every log the store certifies (the caller does not know which log the
transaction finds: satisfiable by a store whose keys never had a lease, `I = ∅`); after, the
committed state's. (M4, track B, 2026-11-06) The commit's ghost step is the caller's
(`endCb`, at the committed log the transaction found and its compaction revision), the frozen
state excluded by the caller's `G` (`storeTxnWrite.End`'s). ((T), 2026-12-05) The step without
the open write's ticket (`endCbN`): the ticket stays inside, from `Write` to `End`. -/
abbrev mvcc.writeView.Put.spec : Prop :=
  ∀ (wv s : Loc) (γ : mvcc.StoreNames) (P Pre Q Post : IProp GF) (f : val)
    (key value : GoSlice) (k v : GoString) (leaseID : w64) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (G R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isWriteView wv s γ ∗ mvcc.storeReader s γ ∗ mvcc.storeWT γ ∗
      mvcc.hookIs γ P f ∗ mvcc.csContract P f Pre Q Post ∗ mvcc.certFree γ ∗ key ↦*□ k ∗
      value ↦*□ v ∗ ⌜(k.length : Int) < 2 ^ 63 - 1⌝ ∗ ⌜k.length ≤ etcdKeyMax ∧ v.length ≤ etcdKeyMax⌝ ∗
      lease.leaseOwn γ.leases L I ∗
      □ (∀ ilog : mvcc.Log, mvcc.idxCert γ.idx ilog -∗ ⌜mvcc.pendItems ilog [] = I⌝) ∗
      ⌜leaseID = W64 0 ∨ leaseID ∈ L⌝ ∗
      ⌜γ.watchQ = false⌝ ∗
      G ∗ □ (mvcc.slotF γ ∗ G -∗ False) ∗
      (∀ (ilog : mvcc.Log) (crev : Int),
        mvcc.endCbN γ ilog [.put k v leaseID] crev (mvcc.slotY γ ilog) R) }}
    (App (App (App (Val (wv @!! go.GoType.PointerType writeView.ty @!! go!"Put")) (Val #key))
      (Val #value)) (Val #leaseID))
  {{ (rev : w64), RET #rev; mvcc.storeReader s γ ∗ Post ∗ G ∗ R ∗
      ∃ ilog : mvcc.Log, mvcc.idxCert γ.idx (ilog ++ [[.put k v leaseID]]) ∗
        lease.leaseOwn γ.leases L (mvcc.pendItems ilog [.put k v leaseID]) ∗
        ⌜rev = W64 (ilog.length : Int)⌝ }}

end spec

end EtcdGrove
end Perennial
