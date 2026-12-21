/-
`s.Config()` (`server.go:466`): `return s.Cfg`, a load of the whole configuration struct. Lean-first
(d4-status-srv, 2026-12-21: the maintenance server's `Status` reads `Config().QuotaBackendBytes`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Config()`**, with `s.Cfg` at `cfg` (at any fraction, given back): `cfg`. -/
abbrev EtcdServer.Config.spec : Prop :=
  ∀ (s : Loc) (dq : DFrac) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvCfgAddr s ↦{dq} cfg }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Config")) (Val #()))
  {{ RET #cfg; srvCfgAddr s ↦{dq} cfg }}

end spec

end EtcdGrove
end Perennial
