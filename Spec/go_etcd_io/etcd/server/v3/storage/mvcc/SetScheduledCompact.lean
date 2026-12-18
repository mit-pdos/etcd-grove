/-
`SetScheduledCompact` (`store.go`) (2026-10-13, unit 5a).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LockArm

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `SetScheduledCompact(tx, value)`, `value ≥ 0`: its own critical section of the batch lock
(`LockInsideApply`), `UnsafeSetScheduledCompact`, `Unlock`. By the post-lock hook's state (`lockArmS`;
M2, the storage side, item 31, 2026-10-30): set to `f`, `LockInsideApply` runs it on the caller's
`Pre` (`{P ∗ Pre} f() {Q}`) and the caller's update, with the lock's resource `W` (the store updates
its record of the meta key there), comes before the `Unlock`: `Q ∗ W ={⊤}=∗ P ∗ W ∗ Post`; unset
(the new backend `restore()` resumes a compaction on, inside `kv.Restore`), `LockInsideApply` runs
nothing (`lockNilSpec`, with the unset hook `HN`): the batch lock's invariant `P` passes through to
the `Unlock`, and the caller's update is `P ∗ Pre ∗ HN ={⊤}=∗ P ∗ Post` (`P` seen since 2026-11-06). Over the batch transaction in full
generality (question 5's Draft, review round 14's F6, R9-3; the core stage, part (1)): its read and
write tokens `RT`/`WT` (lent to `LockInsideApply`, the read token given back), put condition, tracked
buckets' right and the compaction keys' write right `MW` are the caller's, and the caller's loan of
the right at its values from the lock's resource, for the put (`mwLend W MW`, the snapshot image's
(a), 2026-11-05: until then a swap of the whole resource, `mwSwap`, which a resource pinning the
values cannot give back), gives the right for the `Meta` put and takes it back at the put's values
(`fkPutV`), with the loan's `Ql` (the store's lower bound of its records' compaction revision, for
the job: 2026-11-06), returned. -/
abbrev mvcc.SetScheduledCompact.plain : Prop :=
  ∀ (bt : GoInterfaceOk) (View : Qp → mvcc.Bucket → IProp GF) (RT WT : IProp GF)
    (PutOk : mvcc.Bucket → mvcc.Puts → GoString → GoString → Prop) (Del : GoString → IProp GF)
    (W Dep : IProp GF) (Locked : mvcc.Puts → IProp GF) (P : IProp GF) (HF : val → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (MW : backend.FkVals → backend.VData → IProp GF) (HN : IProp GF) (hk : Option val)
    (value : w64) (Pre Q Post Ql : IProp GF) (BL : Loc → backend.RView → IProp GF) (SD : IProp GF),
  0 ≤ sint.Z value →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.batchTxSpecG bt View RT WT PutOk Del W Dep True Locked P HF Rb MW (BL := BL) (SD := SD) ∗
      mvcc.mwLend W MW (fun w => mvcc.fkPutV w mvcc.schedKeyBytes (mvcc.revBytes ⟨value, W64 0⟩ false)) Ql ∗
      RT ∗ WT ∗ Pre ∗ mvcc.lockArmS bt RT WT W P HF Locked HN hk Pre Q Post BL }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.SetScheduledCompact)) (Val #(GoInterface.ok bt)))
      (Val #value))
  {{ RET #(); RT ∗ Post ∗ Ql }}

/-- The hook can lend a resource to the successful metadata write.
The lock invariant must be returned after the write and before Unlock. -/
abbrev mvcc.SetScheduledCompact.loan : Prop :=
  ∀ (bt : GoInterfaceOk) (View : Qp → mvcc.Bucket → IProp GF) (RT WT : IProp GF)
    (PutOk : mvcc.Bucket → mvcc.Puts → GoString → GoString → Prop) (Del : GoString → IProp GF)
    (W Dep : IProp GF) (Locked : mvcc.Puts → IProp GF) (P : IProp GF) (HF : val → IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (MW : backend.FkVals → backend.VData → IProp GF) (HN : IProp GF) (hk : Option val)
    (value : w64) (Pre Q Post Qi Ql : IProp GF) (BL : Loc → backend.RView → IProp GF) (SD : IProp GF),
  0 ≤ sint.Z value →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.batchTxSpecG bt View RT WT PutOk Del W Dep True Locked P HF Rb MW (BL := BL) (SD := SD) ∗
      (Q -∗ mvcc.mwLend W MW (fun w => mvcc.fkPutV w mvcc.schedKeyBytes (mvcc.revBytes ⟨value, W64 0⟩ false)) Qi) ∗
      RT ∗ WT ∗ Pre ∗ mvcc.lockArmLoan bt RT WT W P HF Locked HN hk Pre Q Post Qi Ql BL }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.SetScheduledCompact)) (Val #(GoInterface.ok bt)))
      (Val #value))
  {{ RET #(); RT ∗ Post ∗ Ql }}

abbrev mvcc.SetScheduledCompact.spec : Prop :=
  mvcc.SetScheduledCompact.plain (GF := GF) (hG := hG) ∧
  mvcc.SetScheduledCompact.loan (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
