/-
`storage.NewBackendQuota`: the quota of `quota.go`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.QuotaReqOk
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

/-- `NewBackendQuota(lg, cfg, be, name)` (`server/storage/quota.go:75-124`): a `Quota` (`apply.isQuota`): `&passthroughQuota{}` for
a negative `cfg` (`:86`), else `&BackendQuota{be, ...}` (`:102`, `:123`), whose dynamic type the post pins (#94 `dyn`, 2026-12-15). It sets a
gauge and logs once.

The backend's metrics invariant justifies the atomic size read even after a snapshot
replaces and closes this backend. (#89 piece H, 2026-12-24: proved over its body, without the premise that the run stays below its quota.) -/
abbrev storage.NewBackendQuota.spec : Prop :=
  ∀ (lg : Loc) (cfg : w64) (be : GoInterface) (name : GoString),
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
