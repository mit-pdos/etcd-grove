/-
`store.scheduleCompaction` (`kvstore_compaction.go`): the compaction job's pass (2026-10-13, unit 5a).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact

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

/-- `s.scheduleCompaction(rev, prev)` (`compactJobPre`), with the index compactor's token at or
below `rev` (`compactTok`: the job's, handed on by the previous job; 2026-10-13, unit 5c): the
index compacted at `rev` (`treeIndex.Compact`: the map of the kept revisions; the token at `rev`
after it, whatever follows), then the bucket's revisions up to `rev` not kept deleted in batches
of `CompactionBatchLimit` (positive: `isStore`) under the batch lock (`UnsafeRange` limited,
`UnsafeDelete` of keys compaction may delete, `delKey`), each committed, `finishedCompactRev = rev`
written in the last batch: `nil` and the compaction finished (`compactedAt γ rev`); or the store
stopped between two batches (its stop channel closed): `fmt.Errorf`'s error. The hash
(`kvHasher`, crc32: an axiom) is any. The job's budgets (`compactJobResM`, in the token: question
5's core stage, part (1)) are given back, for the next job. The fields are read through a share at
the objects `o` (the running job's lease, `storeStopR_lease`; M2, the storage side, item 17),
given back. (The snapshot image's tracking, the job, 2026-11-06) The batch lock's tracked
compaction kept through the batches (its cut at the records' compaction revision, the job's deletes
moving its cursor, `snap.cmpOk`; at the last batch its finished record), the job's half of the
cursor (`jobCur`, in the token) given back at its revision. (defrag-proof, 2026-12-17) Its key to its
slot of the index's lock (`jobSlotKey`, in the token: the fork's `3677461a6` makes it call `Keep`) given back. -/
abbrev mvcc.store.scheduleCompaction.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev prev : w64) (q : Qp) (o : mvcc.StoreObjs),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ mvcc.compactJobPre s γ rev ∗
      mvcc.fieldShareAt s γ q o ∗ mvcc.isStopChan o.sstop ∗ mvcc.compactTok γ (sint.Z rev) }}
    (App (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"scheduleCompaction")) (Val #rev))
      (Val #prev))
  {{ (h : KeyValueHash) (err : GoInterface), RET (PairV #h #err);
      mvcc.fieldShareAt s γ q o ∗ mvcc.idxCompactor γ.idx (sint.Z rev) ∗ mvcc.compactJobResM γ.kb ∗
      (∃ jc : Int × mvcc.Rev, mvcc.jobCur γ jc ∗ ⌜jc.1 ≤ sint.Z rev⌝) ∗ mvcc.jobSlotKey γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ mvcc.compactedAt γ (sint.Z rev)) ∨
        (mvcc.errorfIs err ∗ mvcc.storeStopped γ)) }}

end spec

end EtcdGrove
end Perennial
