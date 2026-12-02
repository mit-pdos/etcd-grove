/-
`DefaultBackendConfig(lg)` (`server/storage/backend/backend.go`): the backend configuration with the
package's defaults (`defaultBatchInterval`, `defaultBatchLimit`, `InitialMmapSize`, `backendInit`'s
constants) and the logger `lg`, every other field zero: no path, no hooks, no timeout, `Mlock`,
`UnsafeNoFsync` and `NonBlockingDefrag` off. Lean-first (no Rocq counterpart); KC-16, 2026-12-02, for
storage's `newBackend` (the fields `SpecPlan`'s spec names, plus the defaults and `Timeout`, which
`backend.New`'s spec reads).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `DefaultBackendConfig(lg)`: the defaults, the logger `lg`, every other field zero. -/
abbrev backend.DefaultBackendConfig.spec : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.DefaultBackendConfig)) (Val #lg))
  {{ (c : BackendConfig), RET #c;
      ⌜c.BatchInterval' = W64 100000000 ∧ c.BatchLimit' = W64 10000 ∧
        c.MmapSize' = W64 10737418240 ∧ c.Logger' = lg ∧ c.Path' = [] ∧ c.Hooks' = GoInterface.nil ∧
        c.Mlock' = false ∧ c.UnsafeNoFsync' = false ∧ c.NonBlockingDefrag' = false ∧
        c.Timeout' = W64 0⌝ }}

end spec

end EtcdGrove
end Perennial
