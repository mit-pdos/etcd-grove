/-
`store.compact` (`kvstore.go`): the compaction job scheduled (2026-10-13, unit 5a).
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

/-- `s.compact` schedules the job using the queue at its incoming bound `cq`.
When the job may publish the hash, `cq` is the previous compaction revision.
A resumed job can have a higher incoming bound and skips publication.
The job runs `scheduleCompaction` or, on cancellation, the barrier. A failed
pass also takes the barrier. All paths pass the token on at `rev`. The
returned queue ends with the new job's postcondition. The returned channel
gives the receive right for `compactDone s γ rev`.

The caller lends a share of the fields to read the scheduler. The job leases
its own share from `storeStopR`. A publishing job runs on a tracked backend
and gives `hashStorage.Store` the resulting certificate. -/
abbrev mvcc.store.compact.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (trace : Loc) (rev prev : w64) (pcc : Bool) (te : Bool) (q : Qp)
    (o : mvcc.StoreObjs) (cq : Int),
  trace ≠ null → cq ≤ sint.Z rev → (pcc = true → cq = sint.Z prev ∧ cq < sint.Z rev ∧ γ.kb.isSome = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ mvcc.compactJobPre s γ rev cq ∗
      mvcc.compactQueue γ cq ∗ traceutil.ownTrace trace te ∗ mvcc.fieldShareAt s γ q o }}
    (App (App (App (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"compact")) (Val #trace))
      (Val #rev)) (Val #prev)) (Val #pcc))
  {{ (ch : GoChan), RET #ch; mvcc.compactChan ch (mvcc.compactDone s γ (sint.Z rev)) ∗
      mvcc.compactQueue γ (sint.Z rev) ∗ traceutil.ownTrace trace te ∗ mvcc.fieldShareAt s γ q o }}

end spec

end EtcdGrove
end Perennial
