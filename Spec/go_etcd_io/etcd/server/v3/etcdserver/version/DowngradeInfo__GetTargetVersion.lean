/-
`version.DowngradeInfo.GetTargetVersion` (`server/etcdserver/version/`): #102 item 11, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **`d.GetTargetVersion()`** (`downgrade.go:32`) of a record whose target parses to `x`: a read-only `x`, not nil. -/
abbrev version.DowngradeInfo.GetTargetVersion.spec : Prop :=
  ∀ (d : Loc) (tv : GoString) (en : Bool) (x : github_com.Masterminds.semver.v3.Version), semver.parse tv = some x →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗
      d ↦□ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en }}
    (App (Val (d @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.ty @!!
      go!"GetTargetVersion")) (Val #()))
  {{ (v : Loc), RET #v; ⌜v ≠ null⌝ ∗ v ↦□ x }}

end spec

end EtcdGrove
end Perennial
