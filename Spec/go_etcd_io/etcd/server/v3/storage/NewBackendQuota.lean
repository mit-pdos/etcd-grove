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

/-- `NewBackendQuota(lg, cfg, be, name)` (`newQuotaApplierV3`): a `Quota` (`isQuota`: a
`passthroughQuota` for a negative `cfg`, else a `BackendQuota` over `be`; it sets a gauge and
logs once). Its `Available` answers true only under the named workload premise
`apply.backendUnderQuota` (audit phase B3, D19h, 2026-10-18: until then unconditional, false of
Go once the backend reaches the quota).

(#94 `dyn`, 2026-12-15) The post pins the `Quota`'s dynamic type: `&passthroughQuota{}` for a negative
`cfg` (etcd `server/storage/quota.go:86`), else `&BackendQuota{be, ...}` (`:102`, `:123`), so that
`isQuota`'s `Available` and `Cost` are the translated `passthroughQuota.Available`/`Cost` and
`BackendQuota.Available`/`Cost` (pinned by `storage.Assumptions`, which the axiom takes); until then the
`Quota`'s dynamic type was unconstrained and its methods any table entries.

The backend's metrics invariant justifies the atomic size read even after a snapshot
replaces and closes this backend. The quota methods require the request data Cost reads. -/
abbrev storage.NewBackendQuota.spec : Prop :=
  ∀ (lg : Loc) (cfg : w64) (be : GoInterface) (name : GoString),
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ zapLoggerOk lg ∗ apply.quotaBackend be }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.NewBackendQuota)) (Val #lg))
      (Val #cfg)) (Val #be)) (Val #name))
  {{ (q : GoInterface), RET #q; ∃ l : Loc,
      (⌜q = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.passthroughQuota.ty) #l⌝ ∗
        apply.isQuota
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.passthroughQuota.ty) #l)) ∨
      (⌜q = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty) #l⌝ ∗
        apply.isQuota
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendQuota.ty) #l)) }}

end spec

end EtcdGrove
end Perennial
