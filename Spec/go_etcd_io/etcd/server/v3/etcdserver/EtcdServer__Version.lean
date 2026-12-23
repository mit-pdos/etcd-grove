/-
`EtcdServer.Version` (`server/etcdserver/server.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Version()`** (`server.go:2513`): a new manager of downgrades over a new version adapter of `s`; it lends `Logger()` a
reader slot of the logger's lock. -/
abbrev EtcdServer.Version.spec : Prop :=
  ∀ (s l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLgAddr s ↦□ l ∗ zapLoggerOk l ∗ srvLgReader s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Version")) (Val #()))
  {{ (m : Loc), RET #m; srvLgReader s ∗ ∃ sv : GoInterface, version.isManager m sv ∗ srvVersionAdapter s sv }}

end spec

end EtcdGrove
end Perennial
