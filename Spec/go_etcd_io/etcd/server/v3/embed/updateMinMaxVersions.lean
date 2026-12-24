/-
`embed.updateMinMaxVersions(info, min, max)` (`server/embed/config.go:914`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/updateMinMaxVersions.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Spec.go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`embed.updateMinMaxVersions(info, min, max)`** of two version names (`tlsutil.versionOf`: `Validate` checked them, and
any other string panics): the TLS configuration with the two versions set. -/
abbrev embed.updateMinMaxVersions.spec : Prop :=
  ∀ (info : Loc) (t : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (mn mx : GoString) (vn vx : w16),
  tlsutil.versionOf mn = some vn → tlsutil.versionOf mx = some vx →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗ info ↦ t }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.updateMinMaxVersions)) (Val #info)) (Val #mn)) (Val #mx))
  {{ RET #(); info ↦ { t with MinVersion' := vn, MaxVersion' := vx } }}

end spec

end EtcdGrove
end Perennial
