# Axiom review: `EtcdServer.leaseTimeToLive.implOk_peerProto`

The axiom (`Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean`, narrow R1, 2026-12-21) is `implOk`'s triple
without its leading pure premise `leasePeersOk`. Independent review (`axiom` skill, 2026-12-21, etcd-grove-d4 #98)
of branch `d4-srvd-r1fin/2026-12-21` at `a749cd1f2f6`; Go at the etcd fork's pin `a6650bcb13a`, go1.27.3. The Go
checks are `examples/axiomcx/leasettlpeerproto` (`go test ./axiomcx/leasettlpeerproto/` in `examples/`; tests A-E
pass). The full report, with line numbers at `a749cd1f2f6`, is `/shared/tmp/etcd-grove-d4/dec21/axrev-peerproto.md`.
Its hygiene items (the TCB baselines, the `notes/audit.md` row) are handled on the branch; the baselines are
updated on landing. Pin gate: the witness `EtcdServer.leaseTimeToLive.implOk_peerProto_witness`
(`ImplOkWitness.lean`, `implOk_witness`'s model and proof) clears its `dyn` rows, as `implOk`'s does.

## Verdict: SOUND (relative to the existing net/http boundary and the net extension's closed-world model)

No program is found, and none seems constructible, that holds `isServerReqM` (and the rest of `implSpecPeer`'s
precondition) while a leader peer URL's host answers `POST /leases/internal` with a malformed `200`. Dropping
`leasePeersOk` adds no claim on any run the model admits. The runs where `leasePeersOk` is false and the program still
proves `isServerReqM` do not exist in the model, as argued below. The environmental assumption that `leasePeersOk`
stated explicitly is now carried by the net/http boundary's per-address protocol registry (closed world: only the
deployment's programs listen at its addresses). `RenewHTTP`, `PromoteMember` and `HashByRev` already rest on that same
registry. It is not new trust, but it is now implicit (see "Residual" below).

## The argument, link by link

1. **Precondition to raftProto at every leader URL host.** `implSpecPeer` (`ImplOk.lean:107-138`) takes
   `isServerReqM`, and `isServerReqM_peerUrlsOk` (`PlainPeerUrls.lean:53-56`) gives `srvPeerUrlsOk ρ.raft.raft cl` for
   the server's `cluster` field. `srvPeerUrlsOk` (`PeerUrls.lean:100-101`) is `srvClusterDir cl γn.dir ∗ peerAddrsOk γn`,
   and `peerAddrsOk` (`rafthttp/MemberNet.lean:50-52`) says every `h` with `"http://"++h ∈ γn.dir id` has
   `http.httpProtoAt h (raftProto (netRh γn))`. The leader's URLs come from `s.cluster.Member(s.Leader())`
   (`v3_server.go:788-806`, `cluster.go:134-138`). They equal the directory's entry because of `srvClusterDir` and
   `memUrlsOk` (`membership/Defs.lean:224-230`): `U` is fixed when the mutex is made.
   - *Can the program change a member's peer URLs?* Only through a committed conf change. `committed_peerURLs`
     (`RestPeers.lean:148`, proved) shows that committed logs keep the boot URLs. `UpdateMember`/`AddMember` go through
     `configure`, which is names-only: their specs demand a caller-supplied WP of it (`configureCcOk`,
     `MemberContracts.lean:71-81`), and no proof provides one. So no rogue URL enters `U`.
2. **raftProto does constrain `/leases/internal`.** `raftProto` is not limited to `/raft*`. Its `resp` always carries
   the pure clause `raftRespOk` (`rafthttp/Stream.lean:633-637, 672-675`), which contains
   `R.meth = POST ∧ R.path = "/leases/internal" ∧ st = 200 → leaseTTLBodyOk w`. `leaseTTLBodyOk`
   (`Stream.lean:392-394`) says the body is the encoding of a `LeaseInternalResponse` with its TTL response and
   header set, and valid unknown fields. Elsewhere it says nothing of `/leases` (keepalive), which `TimeToLiveHTTP`
   does not reach. The client-side law is `raftProto_ttlProtoOk` (`leasehttp/Defs.lean:231`), which is exactly
   `TimeToLiveHTTP.spec`'s host premise (`ttlProtoOk`, `Defs.lean:225-228`). `TimeToLiveHTTP.wp_proof` is proved
   (`Link.lean:4812-4814`); its trusted callee is `leasehttp.ClientDo.implOk`.
3. **Host "set to raftProto" ties to the real server.** `httpProtoAtG a P` (`net/http/Boundary.lean:314-316`) is the net
   extension's `addrProto a (httpCliP P) (httpSrvP P)`. Its only producer is `addr_set_proto`
   (`GooseLang/Ext/Net/Proto.lean:715`, `http_set_proto` `Boundary.lean:326`). That producer spends `addrUnset a`
   (`Proto.lean:381`: `netPend NG a ∅ ∗ netLisTok NG a`), which is extension-global and exclusive (indexed by the
   extension's `NG`, not by the existentially chosen registry `π`). So each address has one protocol per run.
   - Serving at `a` takes `httpListenerAt l a P` (`Boundary.lean:396-397`), whose `httpProtoAtG a P` must therefore be
     `raftProto`.
   - `Serve` takes `handlerOk H a` (`Boundary.lean:1413-1421`), and inside the handler every status or byte it commits
     needs `□ resp`:
     - `respWriteHeader_spec` needs `resp R st []` (`:1705-1712`);
     - `respWrite_spec` needs `resp R st (w ++ bs)` of the cumulative body (`:1691-1700`);
     - `Error_spec` (`:1868-1876`);
     - `Flush_spec` works only after a commit (`:1855-1861`).
   - A handler cannot return without committing: `handlerDone` (`:1401-1404`) needs `some st` unless it panicked.
   - A raw net acceptor at `a` can write only what `httpSrvP P` admits, and that is opaque, so only the empty write
     (`Boundary.lean:300-305`). Framing keys are excluded (`respNoKeys`, `:660-664`), so a panic after a partial
     flush yields `ErrUnexpectedEOF`/`EOF`, never a short `200` with a complete body (`respRead_spec`, `:1673-1688`).
4. **The empty-`200` counterexample is not provable.** `examples/axiomcx/leasettl`'s handler commits `200` with
   `[]`. `leaseTTLBodyOk []` is false because an encoding with a set submessage is non-empty. So it cannot be shown
   to be `handlerOk` at `raftProto`, and the program cannot serve the peer address with it. The other way to keep
   `leasePeersOk` false is to register the address at another protocol. That kills `peerAddrsOk` (one protocol per
   address), so `isServerReqM` cannot be built.

## The three serving shapes

| Shape | How `srvPeerUrlsOk` / raftProto is obtained | `/leases/internal` |
|---|---|---|
| `examples/etcd/dist/server/server.go:279`, `http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))` | address reserved at `raftProto`; handler proved: `NewPeerHandler_dist.wp_proof` (`NewPeerHandlerDistLinked.lean:64-108`, no axiom of its own), with the lease route `EtcdServer.wp_LeaseHandler` → `leasehttp.leaseHandler.wp_ServeHTTP` (`Link.lean:3100-3106`, proved over the handler body with `pbLeaseIntRespC_codecOk_linked`) | etcd's handler; its `200` is the encoded response with both fields set (`peer.go:69-70`; Go check `examples/axiomcx/peerhandlerleaseint`) |
| `examples/lib/etcdstart/common.go:197` (raft handler only) | same reservation; `RaftHandler` proved at `raftProto` | the mux's `404` (`transport.go:158-168`) → `ErrLeaseNotFound` (test B) |
| putget (peer URL unserved) | `reserveAddr_at` gives `httpProtoAt` and `httpAddrFree`. `httpAddrFree` is the only right to listen and goes unused, so nobody can serve the address | dial fails → error |

## Attacks tried (all fail)

Go tests are in ``examples/axiomcx/leasettlpeerproto/leasettlpeerproto_test.go``, run with
go1.27.3 at the pinned fork. All pass:

| Test | Server at the leader's peer URL | Outcome | What blocks the attack |
|---|---|---|---|
| A | empty `200` (leasePeersOk's counterexample) | `nil pointer dereference` panic | unprovable at `raftProto` (§4) |
| B | rafthttp `Transport.Handler()` only | `lease not found`, no panic | — |
| C | `/leases/internal` → `307` to `/x`, where `/x` answers an empty `200` (raftProto admits a `200` at `/x`) | `lease: unknown error()`, no panic | `TimeToLiveHTTP`'s `CheckRedirect` returns `ErrUseLastResponse` (`http.go:231-236` at pin); also `examples/axiomcx/leasehttpclientdo` `TestRedirects` |
| D | `WriteHeader(200)` then panic | `EOF` error | — |
| E | 4 KiB unknown-field body (decodes to no TTL response), flushed, then panic | `unexpected EOF` | — |
| E, control | the same body sent whole | panic | needs `leaseTTLBodyOk` failing, unprovable |

Other attacks:
- **A rogue member URL** (MemberAdd/MemberUpdate pointing at a host with a permissive protocol): blocked by the
  static-cluster invariant and `configureCcOk` (§1).
- **An alias host** (a different spelling of the same listener): blocked because `httpProtoAt` exists only at the
  canonical `addrUnset` address (`ClientGet_spec` docstring, `Boundary.lean:1213-1220`).
- **An HTTP proxy**: `peerAddrsOk` needs `proxyOk h` (loopback literal or `noProxyEnv`, `Boundary.lean:375-376`).
- **Two registries `π`**: `addrUnset` is not per-`π`.

## Old versus new

`implSpec = leasePeersOk → implSpecPeer` (`implSpec_of_peer`, `ImplOk.lean:142-146`). The new axiom claims more only
on programs whose environment falsifies `leasePeersOk`. In the model those are exactly programs with a non-raftProto
answer at a directory host, and such programs cannot produce `isServerReqM` (§3–4). I found no run where
`leasePeersOk` is false and the precondition holds.

## Residual (not unsoundness)

- **The environmental assumption is now implicit.** "Every directory host is served only by the deployment's
  programs" was the explicit pure premise `leasePeersOk`. Now it is the net extension's closed-world adequacy:
  addresses come from `addrs_start`, and no foreign process listens there. In a real deployment whose
  `--initial-cluster` names a host run by something else, the old theorem was vacuous. The new one is outside its
  model's scope rather than vacuous. That scope belongs in the robustness statement's docs.
- **Hygiene, not soundness.**
  - `implOk_peerProto` is missing from `etc/tcb-baseline.txt` (only `implOk` at line 4) and from
    `etc/tcb-collections/etcd-dist.txt` (which lists `implOk`, line 21). `etc/tcb-report.py --check` should flag
    this until the baselines are updated with `--check --update`.
  - `notes/audit.md` has no row for the new axiom (rows 291/292/583/590/591 are older).
- **Untouched by the change.** The axiom still trusts `s.peerRt` (not in the precondition), the leader path, and the
  `leaseTTLRow` clauses, unchanged from `implOk`. Those were reviewed before (`notes/axiom-review/lease-ttl-row.md`,
  `leasettl-uf.md`).
