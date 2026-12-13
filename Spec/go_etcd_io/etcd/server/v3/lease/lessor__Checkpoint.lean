/-
`(*lessor).Checkpoint` (`server/lease/lessor.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean` and `LessorBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `le.Checkpoint(id, remainingTTL)` under the batch lock's critical-section contract (over mvcc's
API's `hookRun`, strict M1, 2026-11-05, as `Grant`'s): sets the
lease's remaining TTL if it is granted, writes its record to the backend if the lessor persists
checkpoints (`Post`, the record, `leaseEnc` of the id, the lease's TTL and `remainingTTL`, put into
the tracked buckets `Rb` holds under the id's 8 big-endian bytes: leases T3, L3c, 2026-10-27;
otherwise `Pre` back, the buckets left), schedules the next checkpoint if primary; `nil`. (#90 r35, H4) Only at `rem = 0`: a live lease's
`remainingTTL` is `0` (`leaseMeta`); the deployments have no checkpointer (ledger 2026-12-09 r34, H4). (D11 (b) slice 4, 2026-12-12: the put also takes the caller's put right `RbP` at the record it
puts, the batch lock's client resource's update at the real backend, `lessorApplyOk`; `True` for a
caller that claims nothing.) The record's TTL is the lease's, which the spec does not name: the right is for any. (I-B → I-L; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook is lent the caller's `BL`, the
batch-lock read of the backend `lessorBackend` locks (`rtHeldBL` on the server's path, `lessorApplyOk`). -/
abbrev lease.lessor.Checkpoint.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (id rem : w64) (P : IProp GF) (f : GoFunc) (T Ln R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF)
    (rb : GMap GoString backend.BktData)
    (Pre Q Post : IProp GF) (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗
      lessorCfg lp ∗ lessorBackend lp P #f T Ln R Rb RbP BL ∗ srvApi.csContractA P f Pre Q Post BL ∗ T ∗ Ln ∗
      R ∗
      Rb rb ∗ (∀ t : w64, RbP rb (u64Le id).reverse (leaseEnc id t rem)) ∗ ⌜rem = W64 0⌝ }}
    (App (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"Checkpoint")) (Val #id))
      (Val #rem))
  {{ (err : GoInterface), RET #err; R ∗ Ln ∗ ⌜err = GoInterface.nil⌝ ∗
      ((Post ∗ ∃ t : w64,
          Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id t rem))) ∨
        (Pre ∗ Rb rb)) }}

end spec

end EtcdGrove
end Perennial
