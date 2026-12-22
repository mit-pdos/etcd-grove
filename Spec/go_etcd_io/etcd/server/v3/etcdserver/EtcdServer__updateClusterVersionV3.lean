/-
`(*EtcdServer).updateClusterVersionV3` (`server/etcdserver/server.go`): one proposal of the cluster's version, in a goroutine of
its own (`serverVersionAdapter.UpdateClusterVersion`; #102 item 11, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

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
permission (`srvMonitorPermitM`), the read side's view (`isServerReadM`: the server's context, a floor of its log), one
credit of the ids' generator, and its goroutine's levels (`threadTokFrom 1`, given back), with which it borrows `Logger()`'s
reader slot and then `raftRequest`'s from the pools `NewServer` built (`srvRevokeBuilt`). -/
abbrev EtcdServer.updateClusterVersionV3.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (ver : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜ρ.kv.au = on⌝ ∗
      ⌜apply.semverValid ver ∧ apply.semverAtMostServer ver⌝ ∗
      srvMonitorPermitM on s E ρ ∗ isServerReadM on s E γr ∗ srvRevokeBuilt s E ∗
      ⌜1 < threadBound GF⌝ ∗ threadTokFrom 1 ∗ idCred ρ.ids 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"updateClusterVersionV3")) (Val #ver))
  {{ RET #(); threadTokFrom 1 }}

end spec

end EtcdGrove
end Perennial
