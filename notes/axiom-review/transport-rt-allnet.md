# Review: one `*http.Transport` as a round tripper of every network (`□ ∀ H, roundTripperOk H tr`), 2026-12-05

**Target.** `transport.NewTimeoutTransport.spec` (axiom `Proof/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean`)
after T5(b) (i): its post moves `∀ H` from the triple into the postcondition, `err = nil ∗ □ ∀ H, http.roundTripperOk H
(*Transport tr)`; and `transport.peerRtOk` (`Proof/.../transport/Defs.lean`), the post of `rafthttp.NewRoundTripper.spec`,
`bootOk`'s `"#Hprt"` and the server's `srvPeerRt`. Branch `t5b/2026-12-05` (uncommitted diff on `0de6ec7721`), against
`Proof/net/http/Boundary.lean` (`HttpNet`, `httpProtoAtG`/`httpProtoAt`, `reqSendOk`, `roundTripperOk`, `respReader`),
`GooseLang/Ext/Net/Proto.lean` (`addrUnset`, `addrProto`, `addr_set_proto`), etcd's `client/pkg/transport/{transport,
timeout_transport}.go` at the fork's pin, and go1.27.3 `net/http`. By the `axiom` skill, Go side only (no Lean edits).

**Claims.** (C1) The Go value `NewTimeoutTransport` returns does not depend on the ghost network `H`, so one value is a
round tripper of every `H` at once (persistently), not only of one `H` chosen before the call. (C2) What `RoundTrip`
gives for a request `R` (`respAt`'s headers, `□ ∃ w, (H.proto R.host).resp R γk st w`, `respReader H rd R ...`) is
right of the `H` the caller used for that request, whatever networks the same transport was used at before.

**Evidence.** `examples/axiomcx/peerrtallnet/` (`cd examples && PATH=/usr/local/go/bin:$PATH go test -v -count=1
./axiomcx/peerrtallnet/`, go1.27.3, 2026-12-05: **PASS**, 3 tests; `-count=10`: PASS).

| test | measured |
|---|---|
| `TestOneTransportManyNetworks` | one `NewTimeoutTransport(TLSInfo{}, 1s, 0, 0)`, 4 servers with different handlers (status `200+i`, body naming the server), 25 rounds of concurrent `GET`s: every response is its own server's |
| `TestReplacedServerIdleConn` | server 1 at `addr` answers `"old"`; its listener closed (connections kept), server 2 listens at the same `addr`, answers `"new"`: the next `RoundTrip` reuses the pooled connection and gets **`"old"`**; after `CloseIdleConnections`, `"new"` |
| `TestNoHTTP2` | to an `http://` server offering h2c, every exchange is `HTTP/1.1` (client and server side) |

## Findings

**(1) No contradiction from two networks.** Every fact `roundTripperOk H` gives about a request mentions `H` only as
`H.proto R.host`, and its precondition demands `httpProtoAt R.host (H.proto R.host)`: `httpProtoAtG`, i.e.
`Net.addrProto a (httpCliP P) (httpSrvP P)`, which only `http_set_proto`/`addr_set_proto` produce, spending `addrUnset a`
(`netPend NG a ∅`: the extension's global name, one per run, not per `NetProtoGS` registry, so a fresh registry does
not give a second one; wildcard listeners' `lis_set_protoD` spend the same pending sets). So a client using one
transport at `H1` and `H2` must hold `httpProtoAt a (H1.proto a)` and `httpProtoAt a (H2.proto a)` at every host `a` it
sends to, which exist only for `a`'s one registered protocol: on the hosts actually used, `H1` and `H2` agree, and on
the others `H` is never consulted. (They agree up to `httpCliP`'s non-injectivity, which is `httpCliP`'s existing,
documented soundness obligation, unchanged here.) "The same host at different times" does not arise: `H` and `httpProtoAtG`
are fixed for the run. `respReader H rd ...` is per response (a fresh `rd` per `RoundTrip`), so readers of different `H`s
never share an `rd`. The old form already let a caller pick any `H`; the new form adds only the freedom to pick it per
request, which is equivalent to using one network that maps each used host to its registered protocol. No program found.

**(2) Per-host state in `http.Transport` is per address, which the model's protocol is too.** The idle pool is keyed by
`connectMethodKey` (proxy, scheme, address, `onlyH1`): a request for host `a` only ever travels on a connection dialed to
`a` (or through the proxy, excluded by `httpProtoAt`'s `proxyOk`). A pooled connection may outlive the server that
accepted it, so an answer for `a` can come from an earlier server at `a` with another handler
(`TestReplacedServerIdleConn`, measured), but every listener at `a` serves `a`'s one protocol (`httpListenerAt` takes
`httpProtoAtG a P`, set once per run), so `H.proto a` covers both handlers' answers. Other state: no HTTP/2 or h2c
(`TestNoHTTP2`; with `TLSClientConfig` and `Dial` set and `ForceAttemptHTTP2` false, `onceSetNextProtoDefaults` adds no
`h2`); the alternate protocols (`RegisterProtocol("unix"/"unixs")`, etcd's `NewTransport`) are per scheme, and the
model's requests are `http://` URLs only (`NewRequest_spec`'s `urlOf`, scheme `http`); `ProxyFromEnvironment`'s cache is process-global, read once, and
the environment it reads is fixed for the run (no model of `os.Setenv`, `GooseLang/Ext/Fs/Impl.lean`), so `proxyOk`
describes it. Nothing a previous exchange with another host or the same host leaves behind changes which protocol's
answers a request can receive.

No bug in the Go or etcd code was found.

## Verdict: **survives**

The move of `∀ H` into the postcondition (and `transport.peerRtOk`) claims nothing false about Go: the transport's
value is `H`-free, and the per-request precondition `httpProtoAt R.host (H.proto R.host)` pins the part of `H` each
request uses to the address's one protocol. Not tried: TLS transports (`tlsEmpty` excludes them), a non-`http` scheme,
and the Lean derivation itself (the soundness rests on `addr_set_proto`'s once-per-run pending set and `httpCliP`'s
documented obligations, both unchanged by this diff).
