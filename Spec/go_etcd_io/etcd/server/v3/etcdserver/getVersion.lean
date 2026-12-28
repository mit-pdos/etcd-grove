/-
`getVersion(lg, m, rt, timeout)` (`server/etcdserver/cluster_util.go`): a member's `/version` answer, asked at each of
its peer URLs in turn (#102 item 11, 2026-12-22). Lean-first.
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

/-- `getVersion(lg, m, rt, timeout)`: at a member `m` whose every peer URL answers `/version` (`verPeerOk`), through the
server's peer round tripper, the versions it answered, or `nil` (`verAnswer`); the member's id, which the callers log
and index by, stays readable. -/
abbrev getVersion.spec : Prop :=
  ∀ (lg m : Loc) (M : apply.MemberM) (rt : GoInterface) (tmo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      membership.memberOwnV m M ∗ transport.peerRtOk rt ∗ (□ ∀ u, ⌜u ∈ M.peerURLs⌝ -∗ verPeerOk u) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.getVersion)) (Val #lg)) (Val #m)) (Val #rt))
      (Val #tmo))
  {{ (vp : Loc) (err : GoInterface), RET (PairV #vp #err); verAnswer vp ∗ membership.mIDAddr m ↦□ M.id }}

end spec

end EtcdGrove
end Perennial
