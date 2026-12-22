/-
`(*EtcdServer).monitorClusterVersions()` (`server.go`), one of the goroutines `Start` attaches, with its body
(#102 item 11, 2026-12-22; until then names-only, a trust-boundary axiom). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MonitorsOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Defs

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

/-- **What the cluster version's monitor takes besides its permission** (`NewServer`'s, `srvMonitorRes`): the server's peer
round tripper, with which it asks the members for their versions, and a reader slot of the first-commit-in-term notifier. -/
def srvVersionMonitorRes (s : Loc) : IProp GF :=
  iprop(srvPeerRt s ∗ ∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n)

/-- `s.monitorClusterVersions()` returns once `stopping` is closed: the leader's cluster version monitor. Each round it asks
the members for their versions over the raft network, whose `/version` answers are a member's (`raftProto_resp_version`),
decides the cluster's version (`Major.Minor.0` of the members' minimum with the local member's among them, or `3.0.0`; or an
enabled downgrade's target) and proposes it, `s.GoAttach` of `s.updateClusterVersionV3`: only `ClusterVersionSet` requests of
a version that parses and is not above the server's (`monitorReq lid`), with the permission `srvMonitorPermitM` gives (in
either auth mode, `MonitorsOn.lean`, E3zb).
(#102 item 11, 2026-12-22, the body proved: until then names-only, a trust-boundary axiom whose precondition did not hold
what the body reads.) With the read side's view (`isServerReadM`: the stop channel, the server's context, a floor of its
log), the pools `NewServer` built for the goroutines' reader slots (`srvRevokeBuilt`, `raftPool` among them, with which
`Logger()` borrows a slot by the level-1 token `levelTok 1`, given back), the ids' credits, the peers' round tripper and a
slot of the first-commit notifier (`srvVersionMonitorRes`), and `GoAttach`'s reader slot of `wgMu`. The members' peer URLs
come with `isServerReqM` (`srvPeerUrlsOk`): plain, so `/version` stays the request's path. -/
abbrev EtcdServer.monitorClusterVersions.spec : Prop :=
  ∀ (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γg : GoNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜ρ.kv.au = on⌝ ∗
      srvMonitorPermitM on s E ρ ∗ isServerReadM on s E γr ∗ srvRevokeBuilt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      srvVersionMonitorRes s ∗ srvWgReaderAt s γg ∗ levelTok 1 }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"monitorClusterVersions")) (Val #()))
  {{ RET #(); levelTok 1 }}

end spec

end EtcdGrove
end Perennial
