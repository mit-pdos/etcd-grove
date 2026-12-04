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

/-- `trimToMinor(ver)`: a version (`semver.New`'s, of `ver`'s major and minor). -/
abbrev schema.trimToMinor.spec : Prop :=
  ∀ (ver : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema }}
    (App (Val (@! trimToMinor)) (Val #ver))
  {{ (v : github_com.Masterminds.semver.v3.Version), RET #v; True }}

end spec

end EtcdGrove
end Perennial
