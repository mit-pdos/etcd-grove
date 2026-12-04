/-
`localBinaryVersion()` (`schema.go`): `semver.MustParse(version.Version)` trimmed to its minor.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.schema

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `localBinaryVersion()`: a version (`version.Version`, `"3.8.0-alpha.0"`, parses: `apply.semverValid`, by `decide`). -/
abbrev schema.localBinaryVersion.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (Val (@! localBinaryVersion)) (Val #()))
  {{ (v : github_com.Masterminds.semver.v3.Version), RET #v; True }}

end spec

end EtcdGrove
end Perennial
