/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler(lg, s)` on a member machine of a distributed deployment (interim trust boundary until
phase 7 S5 and the translation of `etcdhttp`; `notes/etcd-dist-plan.md`, "Interim transport"): on a started member
(`isServerReqM`, `Start`'s post) of its network (`srvNetMember`, `NewServer_dist`'s post), it returns a handler of
its peer address over the raft network's protocol (`http.handlerOk`), what `PeerServe_dist` serves. The axiom is
`Proof/.../etcd/dist/NewPeerHandlerDist.lean`. (#85 S2, 2026-12-05: the handler lends each request `Serve`'s goroutine
token too, and the precondition takes what the routes' constructors read, `srvPeerServeOk`.)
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
`srvPeerServeOk s E ρ` (the gRPC run pool the hashKV, downgrade and version routes borrow from per request, the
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
the raft paths' answers are rafthttp's, proved. **Known gap** (#85 7397578144,
`notes/axiom-review/peerserve-promote-confid.md`): the promote handler's conf-change proposal (a nonzero id, a
waiter) is not admitted by the KV invariant's `entryShape`/`entryWaitOk`, so this statement is not yet true of Go for
a promote request (`POST /members/promote/<voter id>`, which any program may send: `promoteHTTPOk`) reaching the
leader; Upamanyu decides between proving it (membership M7) and keeping promotions off peer addresses. The axiom
`NewPeerHandler_dist.wp_proof` states it (since #84 S4 track B, whose callers serve the handler by
`PeerServe_dist.wp_proofG`); #85 proves it. `s` is passed as etcd's `ServerPeerV2` interface (the `*EtcdServer`).

**Premises of the proof's routes** (#85 h39, 2026-12-05, coordinator-E #85 7432141209; ledger 2026-12-05;
`NewPeerHandler_dist.wp_proofG`, unlinked, proves this statement under the GODEBUG premise from its callees' specs
and h36's `verSrvOk`):
* `[ThreadBoundLe GF (2 ^ 29)]`: the lease route (`EtcdServer.LeaseHandler.spec`) needs `ThreadBoundLe GF (2 ^ 29)`,
  the hashKV route (`EtcdServer.HashKVHandler.spec`) `2 ^ 30`; `2 ^ 29` implies `2 ^ 30` (`ThreadBoundLe.pow_succ`),
  and the dist line's `2 ^ 28` (`Serve_dist.spec`'s) implies both;
* `srvLevels`: a request to the hashKV, downgrade or `/version` route borrows the gRPC run pool's item with level 3
  of its goroutine token (as `Serve_dist.spec` takes it);
* `dirHostsDistinct γn.dir`: the raft route (`EtcdServer.RaftHandler.spec`) is at the member as the owner of `pa`
  (`(netRh γn).owner pa = id`), which follows from `pa`'s URL in `γn.dir id` only when no two members share a host
  (part of `netDirOk`, which the dist callers hold by `dirD_ok`);
* `γn.N = srvNet ρ.raft.raft` (#90 R2, 2026-12-12, coordinator-E #84 7648678642): the lease route answers a renewal's
  `200` with the network's promise `γn.N.renewP` (`raftProto`'s), from the server's at `ρ.kv` (`srvNet_renewP_intro`
  at the tie `isServerReqM_kvTie`), so the network must be the one at the request names' raft names; the dist callers
  hold it from their `NewServer` step (`MainLogger.nsStepC`'s post). -/
abbrev NewPeerHandler_dist.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)], srvLevels (GF := GF) →
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString),
  dirHostsDistinct γn.dir → go!"http://" ++ pa ∈ γn.dir id →
  -- the launch's `httpmuxgo121` GODEBUG setting not `1` (#85 S4, approved 7436961410)
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  γn.N = srvNet ρ.raft.raft →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ ∗ srvPeerServeOk s E ρ ∗
      srvLgReader s }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h;
      http.handlerOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h ∗ srvLgReader s }}

end spec

end etcd_dist
end EtcdGrove
end Perennial

end
