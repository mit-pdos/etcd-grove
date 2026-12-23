/-
`version.parseServerVersion` (`server/etcdserver/version/`): #102 item 11, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`parseServerVersion(s)`** (`monitor.go:224`): `StrictNewVersion` of `s` without a leading `v`. -/
abbrev version.parseServerVersion.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.parseServerVersion)) (Val #s))
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parseStrict (strings.trimPrefix s go!"v") = some x⌝) ∨
      ⌜semver.parseStrict (strings.trimPrefix s go!"v") = none ∧ v = null ∧ err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial
