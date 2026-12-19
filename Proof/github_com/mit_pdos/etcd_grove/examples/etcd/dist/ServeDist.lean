/-
`etcdstart.Serve` on a member machine of a distributed deployment: a trust-boundary axiom until
#24's S2 (`notes/putget-dist-plan.md` §12). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`etcdstart.Serve` on a member machine** (trust boundary until #24's S2;
`notes/putget-dist-plan.md` §12). With auth on, `Γ.cl = some ρ.rd.raft.raft.cl` ties
the table to the member's committed log. Apply reads the preceding physical index for
a simple token (`server/etcdserver/apply/backend.go:158`, `server/auth/simple_token.go:215–225`).
Even empty entries advance that index (`server/etcdserver/server.go:2012–2025`).
See #84 7731793575 for the replay and configuration change paths.

What it asserts of etcd v3.6's `v3rpc.Server` and grpc-go
v1.84's `Server.Serve` (the model, `models/grpc`), over the net extension: `Serve` builds the gRPC
server from the started member (`v3rpc.Server`), listens at `a` (`net.Listen`), starts
`gs.Serve(l)` on its own goroutine and returns, and no thread it starts gets stuck or panics on
the connections to `a`, each of which carries the calls a client deposits under `a`'s protocol for
etcd's table `etcdSvc Γ mid` (`etcdAddrAt`): with auth off, etcd's KV methods at their view entries
(`etcdKvSvc Γ.kv`; the client's `kv.Put.spec`, ... through `isKv_of_kvClientAt`); with auth on, the calls
of `KV_PutOn_dist`, `KV_DeleteOn_dist`, `KV_GetOn_dist`, `Txn_CommitOn_dist`, `New_user_dist`'s
`Authenticate`, the five `Auth_*_dist` admin calls and the `Lease_*On_dist`/F2 lease calls, whose handlers
are the `etcd*SpecOn` ones at `T := False` (`f9-auth-combined-review.md` D4); in both, the watch streams of
`Watch_dist`/`RequestProgress_dist`/`WatchOn_dist` (the clientv3 watcher's create, cancel and progress
requests, under `watcher.Watch.spec`'s preconditions; with auth on, the stream carries the client's own token
or none, and metadata meeting `outTokOkS`; the handler's refusal path is `isWatchPermitted`'s, proved in
process: `watchon-dist.md` F5, `f9-auth-combined-review.md` D1), which the member's watch handler meets as in
its in-process proof (`watchUp`; with auth off, since #84 part 2 W (c), 2026-12-05, at the table's defined entry
`etcdWatchSvc Γ.kv mid`: each response the handler's `watchDn` at its own watch server and facts, which
`watchSrvAtV` binds to `mid`, the member's auth mode `.on γa` (no-mode N3 m5a: every member runs its auth store, kept
disabled with the deployment's setting `ρ.kv.au = false`; until then auth mode `off`) and `Γ.kv`'s history and compaction permits, with its certified logs
persistent, what the member's `srvKVFacts` at KV names `kvSame` to `Γ.kv` and `srvWOk` give: `srvKVFacts_fire`,
`srvKVFacts_cmp`, `srvWOk`'s persistence law; and (#92 watchdist, 2026-12-10) the laws of `W` the client's cursor reads:
certified logs prefix-closed, their model facts, `crevOk` persistent, every certified log a lower bound of the list
`W.nlog` the stream publishes through `v3rpc.auxOf`, true because Go's `watchServer.Watch` serves a stream from one
`watchStream` of one store (`watch.go:164,178` at the etcd pin), `srvWOf_entryLaws`;
`notes/axiom-review/p2-watch-c.md`), and raw writes, which establish no protocol (grpc-go closes a connection
on a bad preface). `etcdAddrAt`'s `addrProto` lets another program dial, listen and accept at `a` or serve an
empty grpc server there, none of which answers a call successfully (not an HTTP server: `http.register`
needs the `addrUnset` the start spent; not a bridge: `bridge.New` also consumes `netAddrLeft a`).

**The member is the view's.** Its KV names agree with the view's (`kvCongr ρ.rd.kv Γ.kv`: one KV state,
model and requested log for the cluster, what the view specs' conversions `etcdPutSpecV_M`, ... need, through
`kvSame`), its auth mode, auth names, lessor name and lease mode are the view's (`memberUpL`/`memberUpOnL` at
`Γ.kv.lm`, `Γ.ls mid` and, with auth on, `Γ.au mid`; F7 and F2's P-L1, `notes/axiom-review/f7-combined.md`), and
it is `mid` (`memberUpL`'s id), so every call meets the spec the member's handlers are proved against.

**The KV entries never refuse** (stage B′, 2026-11-28; `notes/etcdsvc-b.md`). With auth off, serving a flagged
entry (`grpcServesEnt`) means the member's KV handler, through etcd's unary chain, meets `grpcRunNRMd`: no error
it returns has a description among `refusalDescs`. True of etcd at the pin (the argument of the members' no-refusal axiom,
retired 2026-12-17):
* the three auth refusals (`togRPCError`'s `ErrUserEmpty`, `ErrInvalidAuthToken`, `ErrAuthOldRevision`) come
  only from checks that return them with authentication enabled. The member's auth store (at `.on γa`) starts
  disabled (`memberUpL`: the deployment's setting `ρ.kv.au = false`, whose KV invariant keeps `noAdminAbove` (hence `noAuthEnable`); until
  no-mode N3 m5a, `E.authOn = false`) and stays so: enabling it is an `AuthEnable` call, an Auth entry of the
  table, which an auth-off view does not have (`none` since #84 part 2 W (c), 2026-12-05; before, `etcdSvcRest`'s,
  with no law: either way no proof calls it);
* the learner refusal (`interceptor.go:54`, under `IsMemberExist(MemberID()) && IsLearner()`): the member is a
  voter for its whole life. `NewServer` built it under `bootCfgFresh` (`NewCluster`, no discovery): a member
  of a new cluster's initial membership, all voters (`NewClusterFromURLsMap`, `NewMember`). etcd has no
  voter-to-learner change: at apply, `ValidateConfigurationChange` refuses an add of an existing id
  (`ErrIDExists`) or a removed one (`ErrIDRemoved`), and the entry becomes a no-op; a promotion only clears
  `IsLearner`; `MemberUpdate`'s attributes have `IsLearner` false. A removed member fails `IsMemberExist`;
* the old balancer's two strings occur only in the client (`retry.go`); grpc's own errors (`dec`'s,
  `grpcDecOk`; unknown method, transport) carry grpc's messages.

Why it is true: today's `etcdstart.Serve.wp_proof` proves the same body in one process, through
`grpc.start`/`grpc.serve` and the handlers' run contracts (`grpcRunOkMd`, on the member's own
heap; since F4, 2026-12-04, at the run's token without its top level, which etcd's adapters split
below the top under `srvLevels` at `srvLevelK = 6`). What differs across machines is how a call's deposit reaches the run, `a`'s protocol in place of
`Invoke`'s and `acceptRun`'s pairing in one heap (the opaque `grpcCliPI Svc`/`grpcSrvPI Svc`, whose intended
reading is the defined `grpcCliP`/`grpcSrvP`), and, for the KV entries, the no-refusal conjunct above. The post
is `True`: the member's proof only branches on the error.

**The member hands over the gRPC run pool, not the stocks** (#85 S3, 2026-12-05, coordinator-E 7429684748;
ledger 2026-12-05). `memberUpL`/`memberUpOnL` hold the run pool and the revocation's built part (`srvRunPool s E
ρ.rd ∗ srvRevokeBuilt s E`), built by `srvRunPool_init` in the `Start` wrappers, where until S3 they held the raw
stocks it is built from (`srvServeStock s E ∗ srvRunReadStock s ρ.rd`). This statement's text did not change; its
meaning did, through `memberUpL*`: it takes what the stocks give, so it asks less of its caller and claims more.
Still true of Go: the in-process proof (`etcdstart.Serve.wp_proof`) uses the stocks only through
`kvServeStocks_pools` (`etcdstart/Served.lean`), which is `srvRunPool_init` and builds exactly this pool, so it
proves the same body from the pool. (The pool is built outside so that the peer server's routes, which Go starts
after `s.Start()` beside the client server, borrow from the same pool.)

The `Range` entry's error case (GAP-1's future half, 2026-11-28, `notes/axiom-review/k8s-rangeerr-packet.md`,
reviewed in `notes/axiom-review/k8s-rangeerr-review.md`): the view's `etcdRangeSpecV` owes the future-revision
description only with the read's update fired at a state below the revision asked. The member's handler meets
the in-process `etcdRangeSpecM`, whose future arm gives the read's facts at the error (`rangeErrReply`), and
`etcdRangeSpecV_M` converts them (`rangeErrReply_futureV`); across machines the claim is the success arm's, that
the remote member fires the caller's read update at the cluster's state (the Go: `etcdRangeSpecV`'s docstring).
The compacted half (form C1, 2026-11-30, same packet §7 and review): the compacted description only with the
update fired at a state `σ` and a compaction revision `crev ≤ σ.rev` above the revision read (so never at
revision `0` or below only when `σ.rev < 2^63`, e.g. when `Q` carries `kvRoom σ`: `W64 σ.rev` wraps above, and
then the premise holds for every request, review finding F1, packet §7.9); the member's compacted arm gives the read's facts with `crev` at most the log's revision
(proved from mvcc's reachable states, `txn.reach_crev`), and `etcdRangeSpecV_M` converts them
(`rangeErrReply_compactedV`); the cross-machine content is again only the success arm's.

The stop right (`cmp` removal Stage A, 2026-12-06, `notes/axiom-review/stop-scope-retention.md`): `memberUpL`
holds `srvStopRight`, whose stop request now carries `srvStop.scope` (auth off; M6b-1, 2026-12-10: until then
also `AutoCompactionRetention ↦□ 0`, and before Stage A auth off and `E.cmp = false`). This statement's text did not change; it stays true of Go only because
`Serve` never sends on `s.stop` (no route from `Serve`'s services to `HardStop`/`Stop`, fork `a86c6b486`). A new
pin, a changed `Serve`, or a new admin RPC reaching `HardStop` reopens that review.

Retired by S2's etcd side: `grpcServes (etcdSvc Γ mid)` from the handlers' contracts (`phase7-plan.md` §2.4,
§3, "`etcdstart`"), with `grpcRunNRMd` of etcd's KV handlers and chain (a voter fact and the auth store's
disabled state carried by the server's invariants), and the remaining entries defined. **Obligation for S2's
proof (review F5):** today's `Serve.spec` returns the served member's id existentially (`grpcUpM`), while this
statement fixes the table's `mid` to `memberUpL`'s (`memberUpOnL`'s) id; S2's proof must show the id the server
registers is the member's (`mid = id`), or the statement changes at retirement.

(etcd-grove#94 pinH interp-reach, 2026-12-16; ledger of that date) Stated as `Serve_dist.specN`: the member's process fact
`∃ γd, srvProcOk γn s mid γd` in place of its peer control `srvPeerCtl γn s mid` (whose transport state reached
net/http's `respWriterOpq` through definitions); `Serve_dist.spec`, its statement until then, is the theorem
`Serve_dist.wp_proof_lit` (`ServeDistLinked.lean`). The statement is written out (`Serve_dist.spec` at that `PC`)
rather than as the abbreviation `Serve_dist.specN`, so that the axiom-tok walk reaches `Serve_dist.spec`'s
definitions at the depth it did before (one abbreviation more shifts every `--depth` cut by one).
The narrowed precondition claims more (coordinator-E #94 7789025684 accepts it on this evidence): `Serve` builds
the client gRPC server, whose handlers never call the raft transport (the peer routes are `PeerServe_dist`'s); the
proved `Serve_dist.servesOff_law_holds` reads only the member id from the peer control; and the old statement follows by
`memberUpL_PC_mono`/`memberUpOnL_PC_mono` from `srvPeerCtl_procOk`.

(etcd-grove#94 interp-reach servedist, 2026-12-19; ledger of that date, "`Serve_dist`: the lease reader side without the
peers' round tripper") Also at the lease slot `LR := etcdstart.srvLeaseRdN`: the member's lease part without the server's
peer round tripper `srvPeerRt` (`peerRt ↦□ rt ∗ transport.peerRtOk rt`, whose `http.roundTripperOk` reached net/http's
seven sealed client predicates `transportOkRaw`, `reqStreamRaw`, `netErrRaw`, `respReaderOpq`, `respCloserRaw`,
`reqRestRaw`, `reqCtxRaw` through definitions, the pin gate's last `interp-reach` rows of this axiom). The narrowed
precondition claims more, and is true of Go: the round tripper is used by `Serve`'s handlers only to forward a follower's
lease renewal (`LeaseKeepAlive` → `EtcdServer.LeaseRenew` → `leasehttp.RenewHTTP(…, s.peerRt)`, etcd at the pin
`a49521940` `server/etcdserver/api/v3rpc/lease.go:136`, `server/etcdserver/v3_server.go:489, 554`; in the proofs
`raftLeaseRenew_of_server`), and the table has no `LeaseKeepAlive` entry; a follower's `LeaseTimeToLive` forwards over it
too (`v3_server.go:653`), but its contract, the axiom `EtcdServer.leaseTimeToLive.implOk`, takes no round-tripper fact.
The old statement follows by `memberUpL_LR_mono`/`memberUpOnL_LR_mono` from `srvLeaseRd_N` (`Serve_dist.wp_proof_lit`). -/
axiom Serve_dist.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.lease.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [_root_.Perennial.os.Assumptions] : Serve_dist.spec (GF := GF) (hG := hG)
    (PC := fun s γn id => iprop(∃ γd, srvProcOk γn s id γd)) (LR := fun s E m => etcdstart.srvLeaseRdN s E m)

end proof

end etcd_dist
end EtcdGrove
end Perennial
