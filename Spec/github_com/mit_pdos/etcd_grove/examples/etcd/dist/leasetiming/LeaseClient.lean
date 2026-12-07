/-
**The client-level lease spec of the lease-timing workload** (#90 S5 stage C, `notes/lease-timing-scw-proof.md`;
ledger 2026-12-06, "no client-level spec says how long a lease's keys stay", decision pending). A lease granted
or renewed by a request sent after real time `τ0` (the caller holds `realTimeLb τ0`) answering TTL `t` keeps its
keys until real time `τ0 + t·10⁹/(1+ρ)` unless a client revokes it: `validUntil L X`, persistent.

The spec is a record of predicates `LtLease` and the triples of `(*Client).Grant`, `KeepAliveOnce` and `Revoke`
over them (`LtLease.spec`), at a client `cliOk cli` of the lease-timing cluster. The KV side (the `Txn`s guarded
by `CreateRevision`/`LeaseValue` and puts `WithLease`, at the cluster's `etcdKV`, and the expiry law tying
`validUntil` to the KV's lease table) is the next step: it is stated with the shares of class T. Interim: an
axiom (`Proof/.../dist/leasetiming/LeaseClientInterim.lean`) until S5 stage B (the server's lessor promises,
`Renew`'s wait for a pending revoke, the fork's stale-leader fixes) proves it. Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import GooseLang.Ext.Clock.RealTime

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Clock

/-- The promise's real-time bound: a request sent at `τ0` answering TTL `t` seconds. -/
def promiseUntil (τ0 : Rat) (t : w64) : Rat := τ0 + (sint.Z t : Rat) * 1000000000 / (1 + rho)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The lease-timing cluster's lease interface: a client of the cluster, and the promises. -/
structure LtLease (GF : BundledGFunctors) where
  /-- `cli` is a client of the lease-timing cluster (persistent). -/
  cliOk : Loc → IProp GF
  /-- Lease `L`'s keys stay until real time `X`, unless a client revokes `L` (persistent). -/
  validUntil : w64 → Rat → IProp GF
  cliOk_persistent : ∀ cli, Persistent (cliOk cli)
  validUntil_persistent : ∀ L X, Persistent (validUntil L X)

/-- `(*Client).Grant(ctx, ttl)`: a lease `L ≠ 0` with a TTL `t > 0` promised until `promiseUntil τ0 t`, or an
error (`resp = nil`). -/
def LtLease.grantSpec (I : LtLease GF) : Prop :=
  ∀ (cli : Loc) (ctx : GoInterfaceOk) (ttl : w64) (τ0 : Rat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ I.cliOk cli ∗ realTimeLb τ0 }}
    (App (App (Val (cli @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"Grant"))
      (Val #(GoInterface.ok ctx))) (Val #ttl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ L t : w64,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" resp ↦□ L ∗
        structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"TTL" resp ↦□ t ∗
        ⌜L ≠ W64 0 ∧ 0 < sint.Z t⌝ ∗ I.validUntil L (promiseUntil τ0 t)) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝ }}

/-- `(*Client).KeepAliveOnce(ctx, L)`: a TTL `t > 0` with the promise until `promiseUntil τ0 t`; or an error, and
then, if it is the value of `rpctypes.ErrLeaseNotFound` (a TTL `≤ 0`), every promise of `L` has passed (`realTimeLb X`). -/
def LtLease.keepAliveOnceSpec (I : LtLease GF) : Prop :=
  ∀ (cli : Loc) (ctx : GoInterfaceOk) (L : w64) (τ0 : Rat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ I.cliOk cli ∗ realTimeLb τ0 }}
    (App (App (Val (cli @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"KeepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #L))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ t : w64,
        structFieldRef go_etcd_io.etcd.client.v3.LeaseKeepAliveResponse go!"TTL" resp ↦□ t ∗
        ⌜0 < sint.Z t⌝ ∗ I.validUntil L (promiseUntil τ0 t)) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗
        (∀ e : GoInterface, globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrLeaseNotFound ↦□ e -∗ ⌜err = e⌝ -∗
          □ ∀ X, I.validUntil L X -∗ realTimeLb X)) }}

/-- `(*Client).Revoke(ctx, L)`: safe; the reply says nothing the workload relies on. -/
def LtLease.revokeSpec (I : LtLease GF) : Prop :=
  ∀ (cli : Loc) (ctx : GoInterfaceOk) (L : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ I.cliOk cli }}
    (App (App (Val (cli @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"Revoke"))
      (Val #(GoInterface.ok ctx))) (Val #L))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); True }}

/-- **The client-level lease spec** (see the file header). -/
def LtLease.spec (I : LtLease GF) : Prop :=
  I.grantSpec ∧ I.keepAliveOnceSpec ∧ I.revokeSpec

end spec

end leasetiming
end EtcdGrove
end Perennial
