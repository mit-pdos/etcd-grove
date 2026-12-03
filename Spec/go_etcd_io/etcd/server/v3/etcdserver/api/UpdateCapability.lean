/-
`api.UpdateCapability(lg, v)` (`etcdserver/api/capability.go:63-83`): translated with its body since
2026-12-03 (recover-proof, `notes/recover-proof.md` R-B4), proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/UpdateCapability.lean`. `RaftCluster.Recover` calls it
(as `onSet`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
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

/-- **`api.UpdateCapability(lg, v)`** of a logger `lg` (nil, or a good logger) and a version `v` (nil,
or pointing to a version, read-only) returns, without panicking. Go: nothing if `v` is nil; else, under
the package's `enableMapMu` write lock (its guard is the package fact, `capInit`), if the current
version `curVersion` is set and `IsValidClusterVersionChange(curVersion, v)` is false, nothing; else
`curVersion = v` and `enabledMap = capabilityMaps[v.String()]` (a read-only map or `nil`); then, if `lg`
is not nil, a log line. The capability state it updates is not described: no spec reads it but
`IsCapabilityEnabled`, which returns some boolean. -/
abbrev api.UpdateCapability.spec : Prop :=
  ∀ (lg v : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api ∗
      (⌜lg = null⌝ ∨ zapLoggerOk lg) ∗
      (⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability)) (Val #lg))
      (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
