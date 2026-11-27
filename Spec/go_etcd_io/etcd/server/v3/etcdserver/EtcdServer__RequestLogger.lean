/-
`EtcdServer.RequestLogger` (`server.go`: it reads `s.requestLogger`; etcd-io/etcd#21764, the request
log). Lean-first (no Rocq counterpart).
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

/-- `s.RequestLogger()` returns the server's request logger `s.requestLogger`, read-only (`NewServer`
never writes it after the construction). -/
abbrev EtcdServer.RequestLogger.spec : Prop :=
  ∀ (s l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvReqLoggerAddr s ↦□ l }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"RequestLogger")) (Val #()))
  {{ RET #l; True }}

end spec

end EtcdGrove
end Perennial
