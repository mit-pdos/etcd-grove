/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler` on a member machine: an interim trust-boundary axiom (`notes/etcd-dist-plan.md`,
"Interim transport").
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **`etcdhttp.NewPeerHandler(lg, s)` on a started member** (interim trust boundary). What it asserts of etcd
v3.6's `NewPeerHandler` (`etcdhttp/peer.go`): it returns (no panic, no stuck thread, no thread started) an
`http.Handler` `h` of the member's peer address `pa` over the raft network's protocol (`http.handlerOk (raftHttpNet
(netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h`; #84 S4 track B, 2026-12-04: until then the opaque `peerHandlerOf
h s`; #85 S2, 2026-12-05: each request also lent the thread token of the goroutine `http.Serve` runs it on, which Go
forks per connection, `http.Serve_spec` since S1): every answer it writes keeps `raftProto`, and serving every request
`raftProto` admits keeps the member's invariants (the spec's docstring says why each path does). It takes (#85 S2) what
the routes' constructors read: `etcdhttp`'s initialization, the server's footprint `srvPeerServeOk` (the gRPC run
pool the hashKV, downgrade and version routes borrow from per request, the lessor `leasehttp.NewHandler` takes, the
read view `ApplyWaitCommit` takes, the hashKV and downgrade handlers' cluster and KV fields, and (#85 h36) the
`/version` handler's, `etcdhttp.verSrvOk`), and `s.Logger()`'s reader
slot (`srvLgReader s`, borrowed by `HashKVHandler` and `DowngradeEnabledHandler`, given back). The approved premise
`net.http.godebugHttpmuxgo121 ≠ go!"1"` (`ServeMux`'s Go 1.22 patterns; the mux's axioms take it) is deferred until
the top level assumes it (S4, #85 7430678351). **Known gap** (#85 7397578144, `notes/axiom-review/peerserve-promote-confid.md`):
the promote handler's conf-change proposal (a nonzero id, a waiter) is not admitted by the KV invariant's
`entryShape`/`entryWaitOk`, so this statement is not yet true of Go for a promote request (`POST
/members/promote/<voter id>`, which any program may send: `promoteHTTPOk`) reaching the leader; Upamanyu decides
between proving it (membership M7) and keeping promotions off peer addresses (the gap `PeerServe_dist.wp_proof`'s
axiom carried until then). (#85 h39, 2026-12-05, coordinator-E #85 7432141209: it also takes three premises of its
routes' proofs, the spec's docstring says why each: the thread bound `ThreadBoundLe GF (2 ^ 29)` (the lease route's;
the hashKV route needs `2 ^ 30`, which `2 ^ 29` implies, and the dist line's `2 ^ 28` implies both), `srvLevels`
(level 3 of a request's goroutine token, for the gRPC run pool), and `dirHostsDistinct γn.dir` (the member is the
owner of `pa`, which the raft route takes). `NewPeerHandler_dist.wp_proofG` (unlinked) proves the statement under the
deferred GODEBUG premise from its callees' specs and `srvPeerServeOk`'s `/version` fact `verSrvOk` (h36).)

Why it is true: `NewPeerHandler` is `newPeerHandler(lg, s, s.RaftHandler(), s.LeaseHandler(), s.HashKVHandler(),
s.DowngradeEnabledHandler())`, which reads fields `NewServer` set and no thread writes afterwards (the transport's,
`srvNetMember`; the lessor, the KV, the cluster: `isServerReqM`'s server, `srvPeerServeOk`), reads `s.lg` under a
read lock of `s.lgMu` (`srvLgReader s`), allocates the handlers and an
`http.ServeMux`, and registers fixed patterns (`/`, `/raft`, `/raft/`, `/members`, `/members/promote/`,
`/leases`, `/leases/internal`, `/members/hashkv`, `/downgrade/enabled`, `/version`): distinct patterns, so
`ServeMux.Handle` does not panic. Nothing is served yet.
(keepfix (c) step 2, amendment 3, E #84 7586153844) The network's snapshot certificate (`srvNet`'s `img`,
`srvImageOn`) now also certifies the db's raft-term key (`rkCert`): the snapshot route saves the received bytes as
sent (`snapshotHandler.ServeHTTP`, `Snapshotter.SaveDBFrom`), so a saved `.snap.db` carries its sender's key.

Retired by the translation of `etcdhttp` (names only today) and its proof over S5's mux. -/
axiom NewPeerHandler_dist.wp_proof : NewPeerHandler_dist.spec (GF := GF) (hG := hG)

end proof

end etcd_dist
end EtcdGrove
end Perennial

end
