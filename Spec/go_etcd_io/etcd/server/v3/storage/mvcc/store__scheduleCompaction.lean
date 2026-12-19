/-
`store.scheduleCompaction` (`kvstore_compaction.go`): the compaction job's pass (2026-10-13, unit 5a).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StoredHash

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

/-- Each pair read belongs to the job's history below the upper bound.
This does not assert that the walk covered every required pair. -/
def mvcc.compactionReads (log : mvcc.Log) (r : Int) (seen : List (GoString × GoString)) : Prop :=
  ∀ p ∈ seen, ∃ e ∈ mvcc.logEnts log 0 log.length, e.pair = p ∧ sint.Z e.rev.main ≤ r

/-- A successful cacheable job on a tracked backend returns the canonical
hash. All jobs record the actual bytes digested, even on resume. -/
def mvcc.compactionDigest (γ : mvcc.StoreNames) (prev rev : w64) (cache : Bool)
    (out : KeyValueHash) : IProp GF :=
  iprop(∃ log : mvcc.Log, mvcc.idxCert γ.idx log ∗
    ⌜out.CompactRevision' = prev ∧ out.Revision' = rev ∧ sint.Z rev < log.length ∧
      (∀ d, γ.kb = some d → d.cm = true → cache = true →
        -1 ≤ sint.Z prev ∧ sint.Z prev < sint.Z rev ∧
        out.Hash' = mvcc.hashOfLog log (sint.Z prev) (sint.Z rev)) ∧
      ∃ (seen : List (GoString × GoString)) (hv : kvHasher) (A : GMap Revision Unit),
        mvcc.compactionReads log (sint.Z rev) seen ∧
        hv.compactRevision' = prev ∧ hv.revision' = rev ∧
        (cache = true → mvcc.kvHashParams hv A (sint.Z prev) (sint.Z rev)
          (mvcc.hashKeep log (sint.Z prev) (sint.Z rev)) (mvcc.hashFilt log (sint.Z prev) (sint.Z rev))) ∧
        out.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
          ((go!"key" : List w8) ++ mvcc.kvHashBytes hv A seen)⌝)

/-- `s.scheduleCompaction(rev, prev)` (`compactJobPre`), with the index compactor's token at or
below the incoming queue bound `cq` (`compactTok`, handed on by the previous job). The
job compacts the index at `rev` (`treeIndex.Compact`: the map of the kept revisions; the token at `rev`
after it, whatever follows), then the bucket's revisions up to `rev` not kept deleted in batches
of `CompactionBatchLimit` (positive: `isStore`) under the batch lock (`UnsafeRange` limited,
`UnsafeDelete` of keys compaction may delete, `delKey`), each committed, `finishedCompactRev = rev`
written in the last batch: `nil` and the compaction finished (`compactedAt γ rev`); or the store
stopped between two batches (its stop channel closed): `fmt.Errorf`'s error. On success
`compactionDigest` records the hash of the visited pairs. The job's budgets (`compactJobResM`, in the token: question
5's core stage, part (1)) are given back, for the next job. The fields are read through a share at
the objects `o` (the running job's lease, `storeStopR_lease`; M2, the storage side, item 17),
given back. (The snapshot image's tracking, the job, 2026-11-06) The batch lock's tracked
compaction kept through the batches (its cut at the records' compaction revision, the job's deletes
moving its cursor, `snap.cmpOk`; at the last batch its finished record), the job's half of the
cursor (`jobCur`, in the token) given back at its revision. (defrag-proof, 2026-12-17) Its key to its
slot of the index's lock (`jobSlotKey`, in the token: the fork's `3677461a6` makes it call `Keep`) given back. -/
abbrev mvcc.store.scheduleCompaction.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (rev prev : w64) (q : Qp) (o : mvcc.StoreObjs)
    (cq : Int) (cache : Bool), cq ≤ sint.Z rev → (cache = true → cq = sint.Z prev ∧ cq < sint.Z rev) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ mvcc.compactJobPre s γ rev cq ∗
      mvcc.fieldShareAt s γ q o ∗ mvcc.isStopChan o.sstop ∗ mvcc.compactTok γ cq }}
    (App (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"scheduleCompaction")) (Val #rev))
      (Val #prev))
  {{ (h : KeyValueHash) (err : GoInterface), RET (PairV #h #err);
      mvcc.fieldShareAt s γ q o ∗ mvcc.idxCompactor γ.idx (sint.Z rev) ∗ mvcc.compactJobResM γ.kb ∗
      (∃ jc : Int × mvcc.Rev, mvcc.jobCur γ jc ∗ ⌜jc.1 ≤ sint.Z rev⌝) ∗ mvcc.jobSlotKey γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ mvcc.compactedAt γ (sint.Z rev) ∗
        mvcc.compactionDigest γ prev rev cache h ∗
        (if cache = true ∧ γ.kb.isSome = true then mvcc.api.storedHash γ.api h else iprop(True))) ∨
        (mvcc.errorfIs err ∗ mvcc.storeStopped γ)) }}

end spec

end EtcdGrove
end Perennial
