/-
`hasherAdapter.ReqTimeout()` (`corrupt.go:75-77`): the server configuration's request timeout.
Lean-first (#99).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver CorruptionCheck

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `h.ReqTimeout()` returns some duration: `h.EtcdServer.Cfg.ReqTimeout()`, which reads the
configuration's `ElectionTicks` and `TickMs` (read-only). -/
abbrev hasherAdapter.ReqTimeout.spec : Prop :=
  ∀ (h : hasherAdapter) (et tm : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvCfgFieldAddr h.EtcdServer' go!"ElectionTicks" ↦□ et ∗
      srvCfgFieldAddr h.EtcdServer' go!"TickMs" ↦□ tm }}
    (App (Val (#h @!! hasherAdapter.ty @!! go!"ReqTimeout")) (Val #()))
  {{ (d : time.Duration), RET #d; True }}

end spec

end EtcdGrove
end Perennial
