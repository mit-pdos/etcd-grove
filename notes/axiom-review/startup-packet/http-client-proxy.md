# HTTP clients and the proxy variables

Branch `p2-su-httpproxy/2026-12-24`, worktree `/shared/etcd-grove-wt/p2-su-httpproxy`, from `p2-su-lisnone/2026-12-24`. Not pushed. The proposal is not approved.

No top-level statement needs a new hypothesis. No Go change is needed.

## Findings

- One axiom lacks the demand: `rafthttp.addPeerToProber.implOk`.
- It said nothing of the peer's address: not that the process uses no proxy for it, and not that it is an HTTP address at all.
- `addPeerToProber` starts a goroutine of `probing`. About every 4 s it sends `GET http://A/raft/probing` with etcd's transport.
  That transport has `Proxy: http.ProxyFromEnvironment` (`client/pkg/transport/transport.go:42`).
- With `HTTP_PROXY=http://B` it connects to B and writes there. If B's protocol is not HTTP, that breaks it. If B is an HTTP server, its handler gets a request of the host A, while `handlerOk`
  says `R.host = B`; but `reqAt` says nothing of `r.Host`, so no proved handler can see the difference.
- With no proxy, it writes its `GET` on any plain peer URL, also one that serves another protocol. `httpProtoAt` excludes this too. This is what refutes the old axiom (`TestRaw`).
- Every other HTTP client axiom demands `httpProtoAt` of its target, which contains `proxyOk`, or an equal fact.
- No closed theorem is false because of this. Its one caller, `Transport.AddPeer`, already holds the missing fact.

## What was run in Go

`examples/axiomcx/proberproxy/proberproxy_test.go`, go1.27.3, all pass (`gotest.log`). It uses the real `rafthttp.Transport.AddPeer`. A and B are ports of this machine.

| proxy variables | A | the probe goes to |
|---|---|---|
| none | not loopback | A |
| `HTTP_PROXY=http://B`, or `http_proxy` | not loopback | B's handler, `Host: A` |
| `HTTP_PROXY`, B behind cmux | not loopback | B's HTTP/1 handler, `Host: A` |
| `HTTP_PROXY`, B a gRPC server | not loopback | B reads `GET http://A/raft/probing HTTP/1.1` |
| `HTTPS_PROXY` only | not loopback | A |
| `HTTP_PROXY` and `NO_PROXY` naming A's host | not loopback | A |
| `HTTP_PROXY` and `REQUEST_METHOD` (CGI) | not loopback | neither (the round trip fails) |
| `HTTP_PROXY` | 127.0.0.1 | A |
| none, A a gRPC server | not loopback | A reads `GET /raft/probing HTTP/1.1` |

`TestProbeCrash`: one process serves B with a handler that crashes on a request of another host. It crashes with `HTTP_PROXY=http://B` and does not without.
It reads `r.Host`, of which `reqAt` says nothing, so that program has no proof. It is not a counterexample by itself.

`TestRaw` (`raw_test.go`, from the review, log `gotest2.log`): the program listens on loopback with a protocol of its own ("clients send `p`") and calls the real `addPeerToProber` with that address.
It dies on the prober's `G`. With the peer elsewhere it does not. No proxy. It calls an unexported function by linkname: no program that uses only rafthttp's API reaches this.

## The proposal

One more conjunct in the precondition of `rafthttp.addPeerToProber.spec` and of `implSpec`:

```lean
(□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF), ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P)
```

In words: each peer URL is `http://a`, `a` is set to some HTTP protocol, and this process reaches `a` with no proxy
(`httpProtoAt a P` is `httpProtoAtG a P ∗ proxyOk a`; `proxyOk a` is: `a` is `127.d.d.d:port`, or no proxy variable is set at the start).

The axiom is now stated by `implSpecP impl Q` at `Q = httpPredsLit`, with `http.httpProtoAtP Q a P` in place of `httpProtoAt a P`.
This is the form of `leasehttp.ClientDo.implOk`: the statement then names the sealed opaques it speaks of (pin gate G-6). `implOk_lit` is the plain form, by `rfl`.

The axiom is weaker than before: one more thing is asked, nothing more is promised.

## Review

An independent review (`/shared/tmp/ps2/p2-su-review-prober/REPORT.md`): **sound with fixes**. The fixes are to texts and evidence. The Lean statement stays. Applied in `4cbaf722f03` (tests) and `b50404c8a7f` (texts, "proposal, not approved"):

1. The axiom's docstring: the prober writes `GET`s on the network; no more "touches nothing the proofs track". The same stale sentence went from `addPeerToProber.lean`.
2. The evidence: `TestRaw` added; `TestProbeCrash` and the ledger say that it is no provable program.
3. The witness's docstring: it shows consistency only.
4. The header of `Proof/net/http/Boundary.lean`: names-only clients have a protocol fact of the host.
5. The axiom's docstring: the answer is assumed to fit in memory.

Three sentences differ from the review's text, after reading the Go code (`probing` `prober.go`):
- "possibly once more after" removal is now "possibly after". If a round trip lasts longer than the interval, a tick is ready again, and `select` may take it again. So it can be more than one.
- "none about `P`" is now "none about which requests `P` admits". Some of these clients do ask about `P`'s answers.
- The memory assumption names what is buffered: the first JSON value of a `200`.

The ledger entry is now outside the format's code block. The entries of others that are inside it I left.
Still stale: `Proof/runtime/Start.lean:181` says of the names-only requests "their specs take no protocol fact of the host". Not among the fixes, not changed.
Still open: `SpecPlan`'s `addPeerToProber.spec` has the gap (the ledger says so). Finding F7 (`noProxyEnv` without the file extension) is with the coordinator.

After the fixes: full build passes; the 78 rows, the collections and the pin findings are identical by name and value to the run before (`gates.log`, `gates2.log`; `prop.log`, `fix.log`). No definition changed.
`etc/gates.sh` still fails, at the same three checks.

## Users

- `Transport.AddPeer_core` (`TransportAdd.lean`) is the only caller. `AddRemote` does not probe. `UpdatePeer` calls it too, but has no spec and no proof.
- It gets the fact from `trFixed`'s `pipeReg` for the peer: `httpProtoAt host (raftProto Rh)` for each host the network gives to the peer.
- So no spec above `addPeerToProber` changes.

Who supplies `proxyOk` below that:

| deployment | supplier |
|---|---|
| dist members (`etcd_robust`, `etcd_robust_nocrash`, `k8s_robust`) | `MainLogger` calls `proxyEnvSet()` and returns if a variable is set; its `false` gives `http.noProxyEnv` |
| `etcd/dist/putget` | the statement's hypothesis `HProxy` (there already) |
| single process examples (`etcdstart`) | loopback literals, `http.proxyOks_of_lit` (`AdequacyMembers.lean`) |
| the health client | `proxyEnvSet()`, carried by `healthTransport` |

## Builds (VM, before and after the proposal)

- Full `lake build`: passes, before and after.
- `etc/tcb-report.py --check`: 78 rows before and 78 after (74 changed meanings, 2 new, 2 gone). They are the same rows. One fingerprint moves:
  `rafthttp.addPeerToProber.implOk`, `17258960719636524469` before, `15307083030191304039` after (baseline `7752045336628765954`: it was a row already).
- Collections: 53 match and 38 differ, before and after, the same ones. The only line that differs is that fingerprint, in eleven collections.
- Closures of the statements: `etcd_robust.spec` 53977 constants, `etcd_robust_nocrash.spec` 53977, `k8s_robust.spec` 61342, before and after.
  The added conjunct and the axiom are in none of them (`addPeerToProber.spec` is not reached). They reach `addPeerToProber.impl`, by the package's `Assumptions`, as before.
- The proofs `etcd_safe` (of `etcd_robust.spec`), `etcd_safe_nocrash`, `k8s_robust` and `putget_safe` use the axiom (`collectAxioms`, `ax.log`, run after the change only). No `sorryAx`.
- `etc/gates.sh` fails, at three checks: the trust rows, the collections, and `pin-check`. The 6 `pin-check` findings are about `grpc.Server.Serve.wp_proof`
  and `http.ServerServe_implOk`. The logs of p2-su-lis, p2-su-serve-fix and p2-su-servenext show the same 6. I did not run the gates on the base commit. No finding names our axiom. All other checks pass.
- Logs: `base.log`, `prop.log`, `gates.log`, `ax.log`.

## Table: who writes on an HTTP address

"Go reads" says whether the Go function's transport reads the proxy variables: `transport.go` is go1.27.3's `net/http/transport.go:1054` (`if t.Proxy != nil`), with etcd's `Proxy: http.ProxyFromEnvironment`
(`client/pkg/transport/transport.go:42` and `:63`). Paths are below `Proof/` unless they start with `Spec/` or `Net/`. `S` is `go_etcd_io/etcd/server/v3/etcdserver`.

| claim | place | demands | Go reads | verdict |
|---|---|---|---|---|
| `http.roundTripperOk` (given by the axiom `transport.NewTimeoutTransport.implOk`, `go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean:44`) | `net/http/Boundary.lean:1193` | `httpProtoAt R.host`, at each round trip | yes | demands it |
| `http.ClientGet_implOk` | `net/http/AxiomsCore.lean:855` | `httpProtoAt a` | yes | demands it |
| `leasehttp.ClientDo.implOk` | `go_etcd_io/etcd/server/v3/lease/leasehttp/ClientDo.lean:73` | `httpProtoAtP Q R.host` | yes | demands it |
| **`rafthttp.addPeerToProber.implOk`** | `S/api/rafthttp/ImplOk.lean:56` (before the change) | **nothing** | yes | **LACKS it** |
| `EtcdServer.monitorClusterVersions.implOk` | `S/ImplOk.lean:136` | `srvMonitorPermitM`, so `isServerReqM`, so `peerAddrsOk`: `httpProtoAt` of every host of the directory (`S/PlainPeerUrls.lean:53`) | yes | demands it (its docstring does not say so) |
| `EtcdServer.leaseTimeToLive.implOk`, `implOk_peerProto` | `S/ImplOk.lean:145`, `:199` | `isServerReqM`, as above | yes | demands it |
| `bootstrap.wp_proof_dist` | `S/bootstrapDist.lean:172` | `bootRTOk`, with `http.noProxyEnv` | yes | demands it |
| `bootstrap.wp_proofUnserved` | `S/bootstrapUnserved.lean:107` | loopback targets (`netAddrLit`) | yes | demands it |
| `bootstrap.wp_proofOne`, `wp_proofRestart` | `S/bootstrapOne.lean:99`, `S/bootstrapRestart.lean:125` | nothing | no request sent | does not need it |
| `EtcdServer.monitorStorageVersion.implOk` | `S/ImplOk.lean:141` | nothing | no request sent | does not need it |
| `http.NewRequest_implOk`, `WithContext_implOk`, the URL and response body axioms, `CloseIdleConnections_implOk` | `net/http/AxiomsCore.lean:842`, `:734`, `:862`, `:755`, `:826`, `:912` | nothing | they dial nothing | does not need it |
| `getClusterFromRemotePeers`, `isMemberBootstrapped`, `HashByRev`, `getPeerHashKVs` (proved) | `Spec/S/` | `httpProtoAt` of the targets | yes | demands it |
| `leasehttp.RenewHTTP`, `TimeToLiveHTTP` (proved) | `Spec/.../leasehttp/` | `httpProtoAt` | yes | demands it |
| `pipeline.post`, `streamReader.dial`, `snapshotSender.post` (proved) | `Spec/S/api/rafthttp/` | `pipeReg`: `httpProtoAt` | yes | demands it |
| `healthGet` (proved) | `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/healthGet.lean:35` | `healthTransport`, with `http.noProxyEnv` | the spec is of any `*http.Transport` | demands it |
| `probing.NewProber` (proved) | `Spec/github_com/xiang90/probing/NewProber.lean` | nothing | sends nothing itself; a nil round tripper (`DefaultTransport`) is excluded | does not need it |
| `net/rpc`'s `DialHTTPPath` (proved) | `Net/Spec/net/rpc/DialHTTPPath.lean:39` | nothing about proxies | no: `net.Dial` (`net/rpc/client.go:247`) | does not need it |
| `promoteMemberHTTP` | contract `promoteHTTPOk`, `S/MemberContracts.lean:120` | a plain peer URL only | yes | a hypothesis, not an axiom. Nothing supplies it. Whoever does must add `httpProtoAt` |
| `Transport.UpdatePeer` | translated, no spec | | yes | no claim |

No claim at all about sending exists for: `Client.Do`/`Get` other than above, k8s's REST client, gorilla/websocket, wsproxy, the OTLP exporter, v3discovery, `embed`. Only their package initialization, if anything.
The other parts (KvRaft, Net, QuePaxa, Hraft and the rest) have no axiom of an HTTP client that uses a `Transport`.
`SpecPlan/`'s `addPeerToProber.spec` (a plan, no proof) lacks it too. I did not edit it.

## What `proxyOk` and `noProxyEnv` say

- `noProxyEnv` (`Proof/net/http/Boundary.lean:357`): in the environment the process started with, `HTTP_PROXY`, `http_proxy`, `HTTPS_PROXY` and `https_proxy` are unset or empty.
- `proxyOk a` (`:367`): `netAddrLit a`, or `noProxyEnv`. `httpProtoAt a P` (`:386`) contains it.
- http against https: Go uses the first two for `http` URLs, the last two for `https` ones. The condition asks for all four. It is stronger than needed, so safe.
- `NO_PROXY`, `no_proxy`: not read by the condition. They only turn a proxy off. Safe.
- `REQUEST_METHOD` (CGI): not read by the condition. With it, Go refuses `HTTP_PROXY` with an error. Safe.
- `ALL_PROXY`: Go does not read it.
- Read once: Go reads the variables at the first use in the process. A program that calls `os.Setenv` before that would escape the condition. `os.Setenv`, `Unsetenv` and `Clearenv` have no model and no spec, so no proved program calls them. If one is ever added, this condition must change.
- Loopback: `netAddrLit` is only `127.d.d.d:port` in canonical digits. Go also never proxies `localhost` and `[::1]`. The condition leaves them out. Safe.
- `proxyEnvSet()` in `examples/etcd/dist/server/server.go:219` and `examples/etcd/dist/client/health.go:76` tests the same four variables. Its proof gives `http.noProxyEnv` when it returns false.

## Can an HTTP client with a proxy still write on a gRPC address, or behind cmux?

- After the change, no HTTP client covered by a claim in the table can, except by an assumed `promoteHTTPOk`, which nothing supplies. Each claim that sends by a `Transport` asks that the target is an HTTP address and that no proxy is used for it.
- An address's protocol is set once (`addrUnset` is spent). So an address set to gRPC cannot also be set to HTTP.
- A port behind cmux: an HTTP client writes there only if that address itself is set to an HTTP protocol. It cannot arrive there as a proxy's client.
- Before the change the prober was the one exception, both by a proxy and directly.
- This says nothing of the gRPC client's own proxy. That is the other agent's change. `net/rpc`'s client writes `CONNECT`, but only on the address it dials, under that address's protocol.

## Doubts

- The table was made by reading. That no other claim is missing rests on a search of the axioms, not on a tool that checks it.
- `bootstrap.wp_proofRestart` sends no request: by reading `bootstrap.go`, not run.
- The proposal asks for more than the proxy fact: that the address is an HTTP one. Asking only `http.proxyOk a` would close the proxy gap and leave the prober writing on any address.
- `monitorClusterVersions`'s docstring should say that `srvMonitorPermitM` carries `peerAddrsOk`. I did not change it.
