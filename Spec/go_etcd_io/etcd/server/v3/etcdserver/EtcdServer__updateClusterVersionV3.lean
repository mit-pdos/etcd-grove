/-
`(*EtcdServer).updateClusterVersionV3` (`server/etcdserver/server.go`): one proposal of the cluster's version, in a goroutine of
its own (`serverVersionAdapter.UpdateClusterVersion`; #102 item 11, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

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

/-- `s.updateClusterVersionV3(ver)`, of a version the monitors may propose (`monitorReq`: it parses, and is not above the
server's), returns once its `ClusterVersionSet` request is applied or has failed; either way it only logs. With the monitors'
permission (`srvMonitorPermitM`), the read side's view (`isServerReadM`: the server's context, a floor of its log), the
reader slots `raftRequest` takes (`srvLeadTimeReader`, `E.RD`, given back), one credit of the ids' generator, and a level-1
token (given back), with which `Logger()` borrows its slot. -/
abbrev EtcdServer.updateClusterVersionV3.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (ver : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜ρ.kv.au = on⌝ ∗
      ⌜apply.semverValid ver ∧ apply.semverAtMostServer ver⌝ ∗
      srvMonitorPermitM on s E ρ ∗ isServerReadM on s E γr ∗ raftPool (srvLgReader s) ∗ levelTok 1 ∗
      srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"updateClusterVersionV3")) (Val #ver))
  {{ RET #(); levelTok 1 ∗ srvLeadTimeReader s ∗ E.RD }}

end spec

end EtcdGrove
end Perennial
