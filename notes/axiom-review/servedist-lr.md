# `Serve_dist.wp_proof` at the lease slot `srvLeaseRdN` (#94 interp-reach servedist, 2026-12-19)

Axiom: `etcd_dist.Serve_dist.wp_proof` (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean`), on
branch `p2-servedist/2026-12-19` (over `defrag-6b2b` `eac7befca8b`): `Serve_dist.spec` at `PC := ∃ γd, srvProcOk γn s id γd`
(pinH, unchanged) and, new, `LR := etcdstart.srvLeaseRdN` (`MemberLessor.lean`): the member's lease part without the
server's peer round tripper `srvPeerRt s` (`peerRt ↦□ rt ∗ transport.peerRtOk rt`). Ledger: 2026-12-19, "`Serve_dist`: the
lease reader side without the peers' round tripper". Etcd at the pin `a49521940`.

**Verdict: survives** (the `axiom` skill, steps 1-3; no Go panic found, so no program or proof).

The claim that changed: the precondition no longer says that `s.peerRt` is a `*http.Transport` with
`http.roundTripperOk` at every network. The axiom claims more (a weaker precondition). Attacks tried:

1. *A missing premise through a table call* (a handler that needs a working `s.peerRt`). Go's uses of `s.peerRt`:
   `LeaseRenew` → `leasehttp.RenewHTTP` (`server/etcdserver/v3_server.go:489, 554`), reached only from
   `LeaseServer.LeaseKeepAlive` (`server/etcdserver/api/v3rpc/lease.go:136`); a follower's `leaseTimeToLive` →
   `leasehttp.TimeToLiveHTTP` (`v3_server.go:653`); `PromoteMember` (`server.go:1524, 1547`); `getMembersVersions`
   (`adapters.go:69`, `cluster_util.go:147`); `getPeerHashKVs` (`corrupt.go:456, 471`). The table (`etcdSvc`,
   `etcdSvcW`, `etcdSvcOn`, `S2Interim.lean`) has no `LeaseKeepAlive`, no Cluster or Maintenance entry: a client at a
   `Serve_dist` address cannot call them (every other method has no entry). `LeaseTimeToLive` is in the table; its
   contract is the existing axiom `EtcdServer.leaseTimeToLive.implOk` (statement `EtcdServer.leaseTimeToLive.spec`),
   which takes no round-tripper fact: the narrowed `Serve_dist` assumes no more of `s.peerRt` than that axiom already
   does. The version monitor and the corruption checker are `Start`'s goroutines, not `Serve`'s handlers. Blocked.
2. *A Go run where `s.peerRt` is not a working transport.* `peerRt` is an unexported field written once, by `NewServer`
   (`server.go:279, 340`, `b.prt`), which is `rafthttp.NewRoundTripper` → `transport.NewTimeoutTransport`'s non-nil
   `&http.Transport{…}` (`client/pkg/transport/timeout_transport.go:27-51`) whenever `bootstrap` returns no error. No
   program reaching `Serve` through etcd's API can give it another value. Even a nil interface would not panic: `http.Client`
   falls back to `DefaultTransport` (go1.27.3 `net/http/client.go`, `Client.transport`). Blocked.
3. *In the logic* (a cross-world or ownership gap): the field is `↦□` from `NewServer`'s proof on, so no proof can
   overwrite it; `srvLeaseRdN` adds no entailment, only drops a conjunct of `srvLeaseRd` (`srvLeaseRd_N`), and keeps the
   lessor's reader side, pool, mode and first snapshot (empty, or any at mode `none`, as `srvLeaseRd`'s two arms).
   Nothing to attack beyond attacks 1 and 2.

Not tried: the rest of the axiom's text, unchanged since its earlier reviews (`notes/audit.md`'s row).
