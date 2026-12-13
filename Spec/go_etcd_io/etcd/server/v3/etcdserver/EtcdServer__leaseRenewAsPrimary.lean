/-
`s.leaseRenewAsPrimary(ctx, id)`: the lessor's `Renew` (after a fresh read if not found), acknowledged
only within the window (`waitLeaseAckWindow`).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.lease.RdPoolB

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.leaseRenewAsPrimary(ctx, id)`** (`LeaseRenew` on the leader, the lease handler's `renew`), any
goroutine, at the reader's view of the server, the configuration's tick fields, the server's lessor of
`γl` with its reader handle (`lessorRdPoolB`: the pool and its bound) and level token (`Renew`'s), the caller's context and a reader slot of the read
loop's lock: a TTL and an error, the resources given back; the error `nil`, the lessor's `ErrNotPrimary`
or its `ErrLeaseNotFound` (`lessor.Renew`'s errors: what `LeaseRenew` and the handler classify).
(#90 pg81, S8b: ledger pg46 (A), approved #84 7604536531; route pg78 (A), pg80 (A)) With the caller's optional send
time `oτ0` (`realTimeLbX`), on `nil`, in a revocable deployment under S3, the renewal's promise: for the send time
`τ0`, the lease `id` is promised valid until `promiseUntilK τ0 ttl` under some claim (`validUntilUnderK`; minted
from `Renew`'s token at the own claim's lessor, read through the claim tie's pins, and the window's stamp).
(#90 keepAliveOnce R (4), ledger Sessions 39 and 41) With the caller's optional grant witness `oPg` (in a revocable
deployment, a committed prefix `Pg` granting `id`), on `ErrLeaseNotFound` the lease is revoked with its evidence
(`revokedK`), or auth is on: the second `Renew` runs past LT's mark at the fresh read's applied index `ai0 + |Pg|`. -/
abbrev EtcdServer.leaseRenewAsPrimary.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γl : GName) (et tm : w64) (w : Bool)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (oτ0 : Option Nat) (au : Bool)
    (oPg : Option (List EntryModel)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ srvLessorRd s γl ∗ lease.lessorRdPoolB γl ∗ levelTok lease.lessorLvl ∗
      leaseCtx w ctx cd ∗ srvReadReader s γr ∗ lease.realTimeLbX oτ0 ∗
      (∀ Pg : List EntryModel, ⌜oPg = some Pg⌝ -∗ ⌜γr.kv.lm = .revocable⌝ -∗
        srvRLogLb γr.raft Pg ∗ ⌜id ∈ logRevGrantIds γr.kv.lm Pg⌝) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseRenewAsPrimary")) (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); leaseCtx w ctx cd ∗ srvReadReader s γr ∗
      levelTok lease.lessorLvl ∗
      ((⌜err = GoInterface.nil⌝ ∗ ⌜0 < sint.Z ttl⌝ ∗ (⌜γr.kv.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
          ∃ e : w64, validUntilUnderK γr.kv id e (promiseUntilK (τ0 : Rat) ttl))) ∨
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ↦□ GoInterface.ok e ∗
        ⌜err = GoInterface.ok e⌝) ∨
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e ∗
        ⌜err = GoInterface.ok e⌝ ∗ (⌜oPg.isSome⌝ -∗ ⌜γr.kv.lm = .revocable⌝ -∗
          ⌜γr.kv.au = true⌝ ∨ revokedK γr.kv id))) }}

end spec

end EtcdGrove
end Perennial
