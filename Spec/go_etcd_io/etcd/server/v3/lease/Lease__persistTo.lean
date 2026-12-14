/-
`(*Lease).persistTo` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/LessorBackend.lean`.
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

/-- `l.persistTo(b)`: writes the lease's record (`ID`, `ttl`, `remainingTTL`, read) into the
backend's `Lease` bucket under the batch lock, the critical-section contract's `Pre` to `Post`
(over mvcc's API's `hookRun`, strict M1, 2026-11-05):
the tracked buckets `Rb` holds get the record (`lease.leaseEnc`) under the id's 8 big-endian bytes
(leases T3, L3c, 2026-10-27). (D11 (b) slice 4, 2026-12-12: the put also takes the caller's put right `RbP` at the record it
puts, the batch lock's client resource's update at the real backend, `lessorApplyOk`; `True` for a
caller that claims nothing.) (I-B → I-L; D67 step 3b, ledger 4ca16693ab7/5b4bcc60623) The contract's hook is lent the caller's `BL`, the
batch-lock read of the backend `lessorBackend` locks (`rtHeldBL` on the server's path, `lessorApplyOk`). -/
abbrev lease.Lease.persistTo.spec : Prop :=
  ∀ (l : Loc) (b : GoInterface) (P : IProp GF) (f : GoFunc) (T R : IProp GF)
    (Rb : GMap GoString backend.BktData → IProp GF) (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF)
    (rb : GMap GoString backend.BktData)
    (Pre Q Post : IProp GF) (id t r : w64) (dq1 dq2 dq3 : DFrac)
    (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ leaseBackend b P #f T R Rb RbP BL ∗
      srvApi.csContractA P f Pre Q Post BL ∗ T ∗ R ∗ Rb rb ∗
      RbP rb (u64Le id).reverse (leaseEnc id t r) ∗
      lsF go!"ID" l ↦{dq1} id ∗ lsF go!"ttl" l ↦{dq2} t ∗ lsF go!"remainingTTL" l ↦{dq3} r }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"persistTo")) (Val #b))
  {{ RET #(); Post ∗ R ∗ Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse (leaseEnc id t r)) ∗
      lsF go!"ID" l ↦{dq1} id ∗ lsF go!"ttl" l ↦{dq2} t ∗ lsF go!"remainingTTL" l ↦{dq3} r }}

end spec

end EtcdGrove
end Perennial
