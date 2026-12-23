/-
`getMembersVersions(lg, cl, local, rt, timeout)` (`server/etcdserver/cluster_util.go`): the versions of the cluster's
members, the local one's this build's, the others' asked of them (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.VersionPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- `getMembersVersions(lg, cl, local, rt, timeout)`: of a cluster whose every member's peer URLs answer `/version`
(`verPeersOk`), through the server's peer round tripper, the members' versions (`verMembers`). -/
abbrev getMembersVersions.spec : Prop :=
  ∀ (lg cl : Loc) (U : w64 → Option (List GoString)) (lid : w64) (rt : GoInterface) (tmo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      membership.isRaftClusterU cl U ∗ verPeersOk U ∗ transport.peerRtOk rt }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.getMembersVersions)) (Val #lg))
      (Val #cl)) (Val #lid)) (Val #rt)) (Val #tmo))
  {{ (m : Loc), RET #m; verMembers m }}

end spec

end EtcdGrove
end Perennial
