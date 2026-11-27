/-
`storage.NewBackendQuota`: the trust boundary (`server/v3/storage` is names-only). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- `NewBackendQuota(lg, cfg, be, name)` (`newQuotaApplierV3`, v3rpc's `newBackendQuota`): a
`Quota` (`isQuotaR R`: a `passthroughQuota` for a negative `cfg`, else a `BackendQuota` over the
backend getter `be`; it sets a gauge and logs once). Its `Available` answers true only under the
named workload premise `apply.backendUnderQuota` (audit phase B3, D19h, 2026-10-18: until then
unconditional, false of Go once the backend reaches the quota).

(etcd-io/etcd#22927, 2026-11-27) `be` is a `func() backend.Backend`, called once by each
`Available` of a `BackendQuota` (`b.be().Size()`), so that the quota checks the backend current at
the check: the getter's triple (`apply.quotaBackendFn R be`) takes the caller's `R` and gives it
back with a backend `quotaBackend`, and `Available` takes and gives back `R`. Until then `be` was
the backend itself (`apply.quotaBackend be`), and the triple, so stated, is false of the PR's code
(`Available` would apply an interface value).

The backend's metrics invariant justifies the atomic size read even after a snapshot
replaces and closes this backend. The quota methods require the request data Cost reads. -/
abbrev storage.NewBackendQuota.spec : Prop :=
  ∀ (lg : Loc) (cfg : w64) (be : GoFunc) (name : GoString) (R : IProp GF),
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk lg ∗
      apply.quotaBackendFn R be }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.NewBackendQuota)) (Val #lg))
      (Val #cfg)) (Val #be)) (Val #name))
  {{ (q : GoInterface), RET #q; apply.isQuotaR R q }}

end spec

end EtcdGrove
end Perennial
