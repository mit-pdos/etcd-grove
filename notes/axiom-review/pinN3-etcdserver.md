# #94 N3: etcdserver's names-only functions and methods over `opaque` bodies (2026-12-15, zeldovich-proving-2)

Same design as N1/N2 (coordinator-E 7742304004, 7742502006; option (a) 7742572960). The five
names-only entries of `go.etcd.io/etcd/server/v3/etcdserver` whose trust-boundary axioms named the
table entry are goose `trusted` (`Code/go_etcd_io/etcd/server/v3/etcdserver.toml`): `etcdserver.Assumptions`
pin each entry to an `opaque X.impl` (`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver.lean`;
`FuncUnfold` for `NewRaftLoggerZap`, `MethodUnfold (ptr EtcdServer)` for the four methods). Each axiom
is restated as `X.implOk : X.implSpec X.impl` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean`),
with `X.implSpec impl` the old `X.spec` with `impl` in place of the entry, and the same instance
arguments as the old axiom. `X.wp_proof : X.spec` is now a theorem from it. No statement a caller uses
changed: no spec change, no ledger entry.

Goose also emits, mechanically, the promoted-method unfolds of the types that embed `*EtcdServer`
(`serverVersionAdapter`, `hasherAdapter`, ...: `MethodUnfold T "m" (λ r, MethodResolve (ptr EtcdServer) "m" r.EtcdServer)`),
which are their real bodies.

| axiom (new) | was | Go (etcd fork `8b012706e4ed`, `server/etcdserver`) | witness |
|---|---|---|---|
| `EtcdServer.monitorClusterVersions.implOk` | `.wp_proof` | `server.go:2273-2293`: loop until `s.stopping`; the leader runs `UpdateClusterVersionIfNeeded` | `implOk_witness`: returns (the post gives back `levelTok 1`) |
| `EtcdServer.monitorStorageVersion.implOk` | `.wp_proof` | `server.go:2296-2309`: loop until `s.stopping`, `UpdateStorageVersionIfNeeded` | `implOk_witness`: returns (gives back `ownToks r 1`, `levelTok 1`) |
| `EtcdServer.rangeStream.implOk` | `.wp_proof` | `v3_server.go:198-274`: the range in pages, each sent by `rs.Send` | `implOk_witness`: returns `nil` having sent nothing (`rangeRequestBack_of_own`) |
| `EtcdServer.leaseTimeToLive.implOk` | `.wp_proof` | `v3_server.go:637-667`: leader: `leaseTimeToLiveAsPrimary`; follower: forwards over HTTP | none: needs a shared model of the lessor's facts (`leaseTTLRow`, `lease.leaseTTLAt`, `lease.leaseAbsentFrom`) for the success branch, or of the errors' `Is` (`applyErrIs`, `errIsTrue` against `ErrLeaseNotFound`'s value) for the error branch |
| `NewRaftLoggerZap.implOk` | `.wp_proof` | `zap_raft.go:39-42`: `&zapRaftLogger{lg: lg.WithOptions(...), sugar: ...Sugar()}` as a `raft.Logger` | none, and a `dyn` G1 case: the post's `isLogger lok` claims the methods of a returned interface whose type it does not fix. The fix is the producer-pins-type pattern (`lok.ty = ptr zapRaftLogger`), with `zapRaftLogger`'s methods translated (plan item C: zap's `WithOptions`, `AddCallerSkip`, `Sugar` and `SugaredLogger`'s methods need specs first) |

The two witnessed monitors and `rangeStream` are "returns" witnesses (the histogram `Observe`
precedent, E 7742767198): the post is what the precondition lent back, plus a pure fact.
