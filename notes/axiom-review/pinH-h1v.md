# #94 pinH H1v: the net/http unit's witnesses, over a consistency-only reading (2026-12-16)

zeldovich-proving-2 (pinH). Plan `/shared/tmp/ps2/pinH/PLAN-H1v.md`, announced on #94 7781854258 (coordinator: #24 phase
7's S5 has had no owner activity since 2026-11-23). It follows H0 (`pinH-h0.md`, lean `ac2257f2375`), which stated
net/http's axioms at the record `httpPredsLit`, so that each one names every sealed predicate of the unit. H1v gives
every one of those axioms a witness under one shared reading (`etc/PinCheck.lean`, "G-6"). No top-level statement
changes.

## The reading (`Proof/net/http/Interp*.lean`, `InterpAll.lean`'s `httpPredsInterp`)

The reading is **consistency-only**: it describes the deployment where no server ever accepts and no dial ever
succeeds. `Serve` returns its listener's `Accept` error (go1.27.3 `net/http/server.go:3574-3592`) and `RoundTrip`
returns the dial error (`transport.go:611`, `getConn` `:1583`). It says that net/http's axioms do not contradict each
other. It says nothing about what a successful exchange gives. `etc/pin-interp-labels.txt` marks the 18 opaques that
are read this way, and the gate's G-6 report prints the label. When #24 phase 7's S5 model (dsverify-net) lands, it
replaces them: only the `.interp` definitions and the witnesses change, because the axioms already take the record.

- **False** (nothing reaches a handler or reads a response): `respWriterOpq`, `respHdrsOpq`, `bodyReaderOpq`,
  `bodyFailedOpq`, `bodyStreamOpq`, `srvHandedRaw`, `srvReqCtxRaw`, `respReaderOpq`, `respCloserRaw`,
  `respReadAnyRaw`, `readErrOfRaw`. Every axiom that consumes one of these is witnessed vacuously.
- **True**: `reqCtxRaw`, `reqStreamRaw`, `muxOwn`, `transportOkRaw`.
- **Real**:
  - `reqRestRaw r … := ∃ v u, r ↦□ v ∗ v.URL' ↦□ u`: the request struct, read-only. `WithContext` copies the whole
    struct (`request.go:373-381`), which needs `net/http.Request`'s struct type translated (approved #94 7782600396).
  - `netErrRaw` and `transportErrRaw` are `modelErr`, a pure fact: the error is non-nil and has the dynamic type
    `context.deadlineExceededError`. That is the error a failed dial under a timeout returns. Its consumers need
    exactly that it is not the `*errorString` of `errMemberRemoved` or `ErrLeaseNotFound`.
  - `urlOf host path := net.url.urlStrOf host path`: the real rendering of `URL.String` (`net/url/url.go`), proved over
    the translated `URL.String` (`Spec/net/url/URL__String.lean`).

## The models in the witnesses (each cites go1.27.3)

- **Server side** (`WitSrv.lean`):
  - `Serve`'s model returns the closed listener's `*net.OpError`.
  - `NewServeMux`'s model is an untyped `Alloc`, because `ServeMux` is an axiomatized type. The cost is that the model
    does not check the allocated cell's type.
  - The handler and response methods' models are their bodies; the axioms' premises are `False` under the reading.
- **Client side** (`WitClientGet.lean`, `WitCli.lean`, `WitTransport.lean`, `WitErr.lean`, `NewHandlerWit.lean`):
  - `NewRequest` follows `request.go:917-925` with two differences: the URL is a fresh zero `url.URL` (parsing would
    need net/url's initializer, which the axiom does not take), and `ctx`, `Body`, `GetBody`, `ContentLength` and
    `Host` are left zero. Only `RoundTrip` reads those fields, and it fails before reading them.
  - `WithContext`'s model is Go's body. The `ctx == nil` panic is dropped because the axiom's `ctx` is never nil.
  - `CloseIdleConnections` returns (`transport.go:949-990`).
  - `NewTimeoutTransport` returns a nil `*Transport`.
  - `ClientGet` and `leasehttp`'s `ClientDo` return `modelErr`'s error.

## The two false axioms found, both fixed (ledger, 2026-12-16)

1. The sealed opaques did not take the heap, so `reqURL_okP` derived a points-to from a heap-free predicate (#94
   7782176499). Fix: every IProp opaque of the unit now takes `[HeapGS HasLC.hasLC GF] [go.Semantics]` (approved
   7782237906).
2. `CloseIdleConnections_implOk` proved `False` (#94 7782600396). It gave the method's triple for every `tr`, with no
   premise on `tr`, but the method dereferences `tr`. Fix: a new sealed predicate `transportOk tr`, produced by
   `NewTimeoutTransport`'s post and required by `CloseIdleConnections`. Its caller `TransportStop` gets the predicate
   through a new conjunct of `roundTripperOk`, `□ (ti.ty = *Transport -∗ ∃ tr, ti.v = #tr ∗ transportOk tr)`, rather
   than through `trFixed`, to keep the change small: four destructuring sites changed, against about ten files and 38
   uses of `peerRtOk`.

## Premises added (approved)

- `netErrNotRemoved_spec(P)` and `transportErr_notLeaseNotFound(P)` pin the error variable's value to its initializer's
  `*errorString` (7783044983).
- `URLString_spec(P)` takes `isPkgInit pkg_id.net.url` (7783332049).

## `interp-reach` baseline lines (approved in principle, coordinator-E #94 7776616491 item 4)

With every net/http axiom witnessed, the unit forms. Five axioms outside net/http reach some of its opaques only through
definitions and have no witness: 36 `interp-reach` lines in `etc/pin-baseline.txt`. The opaques are `netErrRaw`,
`reqCtxRaw`, `reqRestRaw`, `reqStreamRaw`, `respCloserRaw`, `respReaderOpq` and `transportOkRaw`, plus `respWriterOpq`
for `Serve_dist`.

- `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved` and `wp_proof_dist`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrap*.lean`): the interim axioms for etcd's whole server bootstrap.
  Their posts hand back the server's handles. Those handles reach the peer transport's client predicates through
  rafthttp's definitions (`roundTripperOk`, the peers' `peerRtOk`, response readers and errors).
- `etcd_dist.Serve_dist.wp_proof` (`examples/etcd/dist/ServeDist.lean`): the interim axiom for the distributed server. It
  reaches the same client predicates, and also the response writer, through the HTTP handlers it serves.

None of the five can be witnessed by a net/http model. A witness would need a model of the whole bootstrapped server:
its raft node, transport, WAL, backend and handlers. This is the same reason as the `prometheus.vecLabels` lines the
same axioms already have. The lines go when those axioms are proved. The baseline is shrink-only.

### The chains, and why no restatement-free fix exists (2026-12-16, p2-pinH-ireach)

Computed over the gate's own δ-closure (definition values and constructor types, as `etc/PinCheck.lean`'s
`constReach`), with the boundary edges: the non-net/http definitions of the closure that name a net/http one.

- `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist`: `bootstrap.spec{One,Unserved,Dist}` → `bootOk` →
  `bootOkK` → `transport.peerRtOk` → `http.roundTripperOk` → `netErr`, `reqCtxBg`/`reqCtx`, `reqOwn`/`reqRest`,
  `reqStream`, `respCloser`, `respReader`, `transportOk` → the seven opaques. `wp_proofRestart`: the same through
  `bootstrap.specRestart` → `bootstrapRestartContract` → `bootOkR` → `bootOkRK`. One boundary edge in all four:
  `bootOkK`'s (`bootOkRK`'s) `"#Hprt" ∷ transport.peerRtOk bs.prt'`.
- `Serve_dist.wp_proof`: `memberUpL`/`memberUpOnL` → (a) `srvPeerCtl` → `srvNetMember` → `trState`: `trFixed`
  (the stream and pipeline round trippers), the pipeline and snapshot senders, `srLockInv` (`respCloser`), and
  `trLockP` → `peersOk` → `peerOk` → `swFixed` → `outConnOk`/`connBack` (`respWriter`, the only route to
  `respWriterOpq`); (b) `srvLeaseRd` → `lease.srvInv` → `lease.srvInvAt` → `srvPeerRt` → `transport.peerRtOk`.

Every edge is load-bearing: `NewServer` stores `bootstrap`'s `prt` as `peerRt` (`srvPeerRt`), through which
`LeaseRenew` and `leaseTimeToLive` forward; `Serve`'s lease handlers forward through `srvPeerRt`; the auth-off
law's proof reads the member id from `srvPeerCtl` (`ServeOffLinked.lean`, `srvNetMember`'s `srvProcOk`). So no
equivalent restatement or definition refactor removes the reach; a fix changes the axioms' statements:

- the four bootstrap axioms over every reading `Q : http.HttpPreds GF` of the boundary's predicates, as the net/http
  axioms are stated (`Proof/net/http/Preds.lean`): `∀ Q, (the net/http specs bootstrap uses, at Q) → spec(Q)`, the
  post's `"#Hprt"` at `transport.peerRtOk` over `Q`; the old statements are theorems at `Q := httpPredsLit`;
- `Serve_dist` likewise over `Q` (the server invariants `trState`, `lease.srvInvAt` over `Q`); or, for
  `respWriterOpq` alone, its precondition with `srvPeerCtl` narrowed to the member-id fact the proof uses.

Sealing `transport.peerRtOk` behind an opaque whose type carries its body (an `irreducible_def`) would also hide the
reach, since `constReach` does not walk an opaque's type; that would evade the rule, not satisfy it.

### Outcome (2026-12-16, coordinator-E #94 7786436695: approved in principle, E reviews the restated text)

- **29 of the 36 rows are fixed.**
  - All 28 bootstrap rows: `bootstrap.wp_proof{One,Restart,Unserved,_dist}` are now stated for every reading `Q`, with their net/http premises at `Q` (`BootHttpQ.lean`). The old statements are the theorems `_lit` (`BootstrapLitLinked.lean`).
  - `Serve_dist` x `respWriterOpq`: its precondition takes the member's process fact instead of the whole peer control.
- **7 rows stay baselined**: `etcd_dist.Serve_dist.wp_proof` x `http.{netErrRaw, reqCtxRaw, reqRestRaw, reqStreamRaw, respCloserRaw, respReaderOpq, transportOkRaw}`.
  - They come through `memberUpL -> srvLeaseRd -> lease.srvInvAt -> srvPeerRt -> transport.peerRtOk`, which the lease handlers' forwarding uses.
  - Fixing them needs `leasehttp.RenewHTTP.spec` (an axiom) and `TimeToLiveHTTP.spec` restated over `Q`, and `lease.srvInvAt` given the same round-tripper slot.
  - RenewHTTP belongs to #90 lease-timing (its proof is in progress on `lease-timing-r2lh`, with a spec change), so restating it here would conflict. This is a follow-up once #90 lands.
