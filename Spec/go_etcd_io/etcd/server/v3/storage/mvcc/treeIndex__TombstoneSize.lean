/-
`treeIndex.TombstoneSize` (`index.go`; added by etcd-io/etcd#22096). Lean-first (no Rocq counterpart);
see `InvIndex.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvIndex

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
variable [go_etcd_io.etcd.cache.v3.Assumptions]

/-- `ti.TombstoneSize(key, rev)` by the writer, for the next change of the pending revision (a
delete of `key`, which the well-formed log says is present): `treeIndex.Tombstone`'s spec (`nil`,
the key's index gets the tombstone, and the writer's log has the change), with some previous live
size (the key index's `liveSize`, which the PR's store subtracts from its `logicalBytes` metric; no
spec reads its value). -/
abbrev mvcc.treeIndex.TombstoneSize.spec : Prop :=
  ∀ (ti : Loc) (γ : mvcc.IdxNames) (ilog : mvcc.Log) (pend : List mvcc.Change) (key : GoSlice)
    (k : GoString) (rev : Revision),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTreeIndex ti γ ∗ mvcc.idxWriter γ ilog pend ∗ key ↦*□ k ∗
      ⌜mvcc.revOf rev = ⟨W64 ilog.length, W64 pend.length⟩ ∧ 1 ≤ ilog.length ∧
        pend.length + 1 < 2 ^ 63 ∧ mvcc.LogWf' (ilog ++ [pend ++ [.del k]])⌝ }}
    (App (App (Val (ti @!! go.GoType.PointerType treeIndex.ty @!! go!"TombstoneSize")) (Val #key))
      (Val #rev))
  {{ (prev : w64), RET (PairV #prev #(GoInterface.nil)); mvcc.idxWriter γ ilog (pend ++ [.del k]) }}

end spec

end EtcdGrove
end Perennial

