/-
`treeIndex.Range` (`index.go`). Lean-first (no Rocq counterpart); see `InvIndex.lean`.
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

/-- The `keys` of a range read: a slice of the keys' slices (`ki.key`, read-only), each
holding its key. -/
def mvcc.ownKeys (keys : GoSlice) (ks : List GoString) : IProp GF :=
  iprop(∃ kss : List GoSlice, keys ↦* kss ∗ ownSliceCap GoSlice keys (DFrac.own 1) ∗
    ⌜kss.length = ks.length⌝ ∗ [∗list] p ∈ kss.zip ks, p.1 ↦*□ p.2)

/-- `ti.Range(key, end, atRev, limit, withTotalCount)`, for a reader with the knowledge `kn` of the
index (`idxKnows`: a committed log's certificate, or the writer's handle; its log `kn.log`) and
`atRev` below its length: the keys of `[key, end)` (the one `key` if
`end == nil`) with a revision at `atRev` in `log`, in key order, with their modified and
created revisions (their main revisions: the model leaves the sub-revisions out, `Gen`) and
versions, at most `limit` of them if positive (`rangeTaken`), each with a lease (since
etcd-io/etcd#22550: the lease of an event of a log `L'` holding the reader's events, at the
answer's revision, `idxLeaseOk`), and the
count (`rangeTotal`: all of them if `withTotalCount`, else at most `limit`). The reader holds a part of the compaction revision `c`'s authority (`crevUB`, given back),
at or below `atRev`: every key's compaction level is at most `c` (`idxLockInv`). -/
abbrev mvcc.treeIndex.Range.spec : Prop :=
  ∀ (ti : Loc) (γ : mvcc.IdxNames) (kn : mvcc.IdxKnow) (key endk : GoSlice) (k e : GoString)
    (atRev limit : w64) (withTotal : Bool) (e0 : GoInterfaceOk) (q : Qp) (c : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTreeIndex ti γ ∗ mvcc.idxReader ti γ ∗ mvcc.idxKnows γ kn ∗
      mvcc.crevUB γ q c ∗ ⌜-1 ≤ c ∧ c ≤ sint.Z atRev⌝ ∗
      ⌜0 ≤ sint.Z atRev ∧ sint.Z atRev < kn.log.length⌝ ∗ key ↦*□ k ∗ endk ↦*□ e ∗
      globalAddr ErrRevisionNotFound ↦□ GoInterface.ok e0 }}
    (App (App (App (App (App (Val (ti @!! go.GoType.PointerType treeIndex.ty @!! go!"Range"))
      (Val #key)) (Val #endk)) (Val #atRev)) (Val #limit)) (Val #withTotal))
  {{ (keys leases modifies creates vers : GoSlice) (total : w64) (cl : List Revision)
      (ls : List w64),
      RET (PairV (PairV (PairV (PairV (PairV #keys #leases) #modifies) #creates) #vers) #total);
      mvcc.idxReader ti γ ∗ mvcc.idxKnows γ kn ∗ mvcc.crevUB γ q c ∗
      mvcc.ownKeys keys ((mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit).map
        Prod.fst) ∗
      leases ↦* ls ∗ ownSliceCap w64 leases (DFrac.own 1) ∗
      ⌜ls.length = (mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit).length ∧
        ∃ L' : mvcc.Log, mvcc.LogB L' ∧ (∀ ev ∈ mvcc.evsOf kn.log, ev ∈ mvcc.evsOf L') ∧
          ∀ (j : Nat) x l, (mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit)[j]? = some x →
            ls[j]? = some l → mvcc.idxLeaseOk (mvcc.evsOf L') (mvcc.revVal x.2.1) l⌝ ∗
      modifies ↦* ((mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit).map
        fun x => mvcc.revVal x.2.1) ∗
      ownSliceCap Revision modifies (DFrac.own 1) ∗
      creates ↦* cl ∗
      ownSliceCap Revision creates (DFrac.own 1) ∗
      vers ↦* ((mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit).map
        fun x => x.2.2.2) ∗
      ownSliceCap w64 vers (DFrac.own 1) ∗
      ⌜total = W64 (mvcc.rangeTotal kn.log (decide (endk = slice.nil)) k e atRev limit withTotal) ∧
        cl.map Revision.Main' =
          (mvcc.rangeTaken kn.log (decide (endk = slice.nil)) k e atRev limit).map fun x => x.2.2.1⌝ }}

end spec

end EtcdGrove
end Perennial
