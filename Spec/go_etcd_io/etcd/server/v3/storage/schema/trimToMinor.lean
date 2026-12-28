/-
`trimToMinor(ver)` (`migration.go`): `*semver.New(ver.Major(), ver.Minor(), 0, "", "")`.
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

/-- `trimToMinor(ver)`: `ver`'s `major.minor.0` (`semver.New`'s; #102 item 11 stage 2, 2026-12-22: until then some
version). -/
abbrev schema.trimToMinor.spec : Prop :=
  ∀ (ver : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (Val (@! trimToMinor)) (Val #ver))
  {{ (v : github_com.Masterminds.semver.v3.Version), RET #v; ⌜∃ o, v = go_etcd_io.etcd.api.v3.version.verOf ver.major' ver.minor' o⌝ }}

end spec

end EtcdGrove
end Perennial
