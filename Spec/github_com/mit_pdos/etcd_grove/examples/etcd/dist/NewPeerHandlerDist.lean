/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler(lg, s)` returns a handler at the member's peer address.
`NewPeerHandlerDistLinked.lean` proves this contract and `PeerServe_dist.wp_proofG` serves the handler.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Spec.go_uber_org.zap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvPeerHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerServeOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **`NewPeerHandler`'s restated statement** (#84 track A, 2026-12-04, `notes/net-http-multimachine-axioms.md`
§1.7, approved by Upamanyu, #84 7396694380): on a started member `id` of the network `γn` (`srvNetMember`,
`isServerReqM`) whose peer address is `pa` (its directory entry), the handler returned is a handler of `pa` over the
raft network's protocol (`http.handlerOk (raftHttpNet (netRh γn))`), lending each request `peerReqRes γn τ` and the
thread token of the goroutine `http.Serve` runs it on (#85 S2, 2026-12-05, coordinator-E #85 7429507165: S1 made
`http.Serve_spec` pass it; the lease and hashKV routes need a `levelTok 0` of it). Its precondition also takes what
the routes' constructors read once, at `NewPeerHandler` time (`notes/newpeerhandler-assembly.md` §2): `etcdhttp`'s
package initialization (which gives `etcdserver`'s and `leasehttp`'s), the server's persistent footprint
`srvPeerServeOk s E ρ` (the member's request pools, `srvReqPools`, the
lessor `leasehttp.NewHandler` takes, the read view `ApplyWaitCommit` takes, the cluster and KV fields of the hashKV and
downgrade handlers, and, #85 h36, the `/version` handler's cluster field and its `Version()` contract,
`etcdhttp.verSrvOk`), and a reader slot of `s.lgMu` (`srvLgReader s`, which `HashKVHandler` and
`DowngradeEnabledHandler` borrow for `s.Logger()`), given back. It also takes
`net.http.godebugHttpmuxgo121 ≠ go!"1"` (the mux's axioms and `RaftHandler.spec` do; #85 S4, 2026-12-05, approved by
Upamanyu, 7436961410: deferred until the top-level statements carry the launch condition, #85 7430678351). Stronger
than the statement it replaced (#84 S4 track B, 2026-12-04: whose post was the opaque `peerHandlerOf`, which only
`PeerServe_dist`'s axiom read; both deleted):
it says every answer of etcd's peer handler keeps `raftProto`, and that serving every request `raftProto` admits
keeps the member's invariants. The answers keep `raftProto` in Go: its `200` clause is only for stream `GET`s (#84
O-4); the `/members` clause (O-2) is met by `peerMembersHandler`'s JSON of `cluster.Members()` (never a nil element)
and, at any other path, by Go's `404` body (the mux's `/` pattern is `http.NotFound`); no peer handler answers `410`;
the raft paths' answers are rafthttp's, proved. The peer request predicate excludes the
`/members/promote/` subtree (#85 7398355843). A promote proposal could otherwise violate
`entryShape` and `entryWaitOk` by registering a waiter at a nonzero configuration-change id.
`etcdhttp.promoteRouteOk_raft` derives the mux obligation from that exclusion.

**Premises of the proof's routes** (#85 h39, 2026-12-05, coordinator-E #85 7432141209; ledger 2026-12-05;
`NewPeerHandler_dist.wp_proofG`, proves this statement under the GODEBUG premise from its callees' specs
and h36's `verSrvOk`):
* `[ThreadBoundLe GF (2 ^ 29)]`: the lease route (`EtcdServer.LeaseHandler.spec`) needs `ThreadBoundLe GF (2 ^ 29)`,
  the hashKV route (`EtcdServer.HashKVHandler.spec`) `2 ^ 30`; `2 ^ 29` implies `2 ^ 30` (`ThreadBoundLe.pow_succ`),
  and the dist line's `2 ^ 28` (`Serve_dist.spec`'s) implies both;
* `srvLevels`: a request borrows at levels 3 and 4 of its goroutine token from the member's request pools, and attaches
  with level 5 (`hashByRev`, `StorageVersion`);
* (#99, helper "http", 2026-12-19) an answer contract `Hk` with `hkvBodyOk Hk ⊢ γn.hkv` and `hkvAnsSrc E.γ Hk`: the
  hashKV route (`EtcdServer.HashKVHandler.spec`, strengthened to `hkvProtoOkC`) answers a `200` with `Hk`'s content,
  which `raftProto`'s `hkv` clause then admits (`hkvProtoOkC_raft`);
* `dirHostsDistinct γn.dir`: the raft route (`EtcdServer.RaftHandler.spec`) is at the member as the owner of `pa`
  (`(netRh γn).owner pa = id`), which follows from `pa`'s URL in `γn.dir id` only when no two members share a host
  (part of `netDirOk`, which the dist callers hold by `dirD_ok`). -/
abbrev NewPeerHandler_dist.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)], srvLevels (GF := GF) →
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString),
  dirHostsDistinct γn.dir → go!"http://" ++ pa ∈ γn.dir id →
  -- (2026-12-28) the network's claims allow a member's `/leases/internal` answers, which this handler gives
  γn.N.lans →
  -- the launch's `httpmuxgo121` GODEBUG setting not `1` (#85 S4, approved 7436961410)
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  -- (#99) the hashKV route's answer contract `Hk`: the network's `hkv` claim of a `200` at `/members/hashkv` follows
  -- from `Hk`'s content, and the store's reads give `Hk`'s answers
  ∀ (Hk : HkvAns GF), (∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ ∗ srvPeerServeOk s E ρ ∗
      srvLgReader s ∗ hkvAnsSrc E.γ Hk }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h;
      http.handlerOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h ∗ srvLgReader s }}

end spec

end etcd_dist
end EtcdGrove
end Perennial

end
