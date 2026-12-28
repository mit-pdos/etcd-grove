# The prober's round tripper: `probing.NewProber.implOk` with `rafthttp.addPeerToProber.implOk`

Reviewed 2026-12-18 (branch `p2-prober/2026-12-18`, off lean `423befbafc7`; etcd-grove#94, coordinator-E 7844330556).
Go: xiang90/probing `a49e3df8f510` (`prober.go`, `status.go`), etcd fork `server/etcdserver/api/rafthttp/
probing_status.go`, `transport.go`, go1.27.3 `net/http`.

## The defect (before this branch): false

`probing.NewProber.spec`/`implSpec` gave `probing.proberOk p` of `NewProber(rt)` at **every** `rt`, and
`rafthttp.addPeerToProber.implOk` takes `proberOk p` to claim the call returns and that the goroutines it starts
never panic. `p.AddHTTP` (`probing_status.go:47`) starts a goroutine (`prober.go:53-91`) that, at each tick, runs
`resp, err := p.tr.RoundTrip(req)` (`:62`) and, when `err == nil`, reads `resp.StatusCode` (`:63`), `resp.Body`
(`:65`, `:73-75`). It panics:

- for `rt = (*http.Transport)(nil)`: `NewProber` keeps it (only an untyped nil interface becomes
  `http.DefaultTransport`, `:33-37`), and `(*Transport).RoundTrip` panics on a nil receiver (go1.27.3
  `net/http/roundtrip.go:30-31`, "transport is nil");
- for a round tripper returning `(nil, nil)` (nil dereference at `:63`) or a response with a nil `Body` (`:75`).

Reproduced in Go (`NewProber((*http.Transport)(nil))`, `AddHTTP(id, interval, ["http://a:1/raft/probing"])`: the
probe goroutine panics at the first tick). The Lean side is the axiom pair as stated: a program calling
`NewProber(rt)` with such an `rt` and then `addPeerToProber` has a no-panic triple from the two axioms alone. A spec
defect, not an etcd bug: etcd builds both probers over `NewRoundTripper(...)`/`newStreamRoundTripper(...)`
(`transport.go:136-147`), `*http.Transport`s from `transport.NewTimeoutTransport`. No `issues/` entry.

## The fix (this branch; ledger `notes/specs-only/ledger.md`, 2026-12-18 "#94 prober")

- `probing.rtProbeOk rt := ∃ tr, ⌜rt = interface.mkOk (ptr http.Transport) #tr⌝ ∗ http.transportOk tr`, over the
  existing `transportOk` (no new opaque): an `*http.Transport` etcd built. `RoundTrip` on it returns an error or a
  non-nil response with a non-nil `Body` (net/http's `RoundTripper` contract, "RoundTrip must always return a
  non-nil error or a non-nil response", which `Transport.RoundTrip` keeps; `Response.Body`: "The http Client and
  Transport guarantee that Body is always non-nil"). `roundTripperOk H rt` alone would not do: it holds vacuously of
  any value at a network with no sendable request; its type clause is what carries `transportOk`.
- `probing.newProberRet (p rt)` (arity 2): `p` is the prober `NewProber(rt)` returned, `p.tr = rt` (the `prober`
  struct is names-only: the field is named through the opaque, not a points-to).
- `probing.proberOk p` ends with `∃ rt, ⌜newProberRet p rt⌝ ∗ rtProbeOk rt`.
- `NewProber.spec`/`implSpec`'s post is `probing.newProberOk p rt` (`proberOk`'s method triples and
  `⌜newProberRet p rt⌝`, no round-tripper contract, no premise added); the caller makes `proberOk p` of it and
  `rtProbeOk rt` (`rafthttp.proberOk_of_newProberOk`). A deviation from the ruling's "`NewProber` takes `rtProbeOk`"
  (implemented first, `ac9839ae585`): that put `http.transportOk` in `NewProber.implOk`'s statement, a NEW
  `interp-reach probing.NewProber.implOk http.transportOkRaw` pin-check finding with no witness in reach (ledger).
- `rafthttp.newStreamRoundTripper.spec`'s post is `transport.peerRtOk rt` (as `NewRoundTripper`'s); `Transport.Start`
  discharges `rtProbeOk` of both round trippers (`rafthttp.rtProbeOk_of_peerRtOk`).

## Axioms whose statement reaches `proberOk`/`newProberRet`/`rtProbeOk` (δ-closure walk)

Mechanical walks (2026-12-18, the branch's build at variant B): `AxReach.lean` (every axiom of the importers of
the changed modules whose statement's δ-closure reaches `probing.{proberOk,newProberOk,newProberRet,rtProbeOk}`) and
the polarity walk `PolReach.lean` (`/shared/tmp/ps2/interp9/scripts/`, since replaced by `etc/polwalk.py`; `-∗`, `→`, `⊢` and binder domains flip):

| axiom | reaches | polarity | path |
|---|---|---|---|
| `probing.NewProber.implOk` | `probing.newProberOk` (so `newProberRet`) | + (its post) | `implSpec` |
| `rafthttp.addPeerToProber.implOk` | `probing.proberOk` (so `newProberRet`, `rtProbeOk`, `http.transportOk`) | − (its premise) | `implSpec` |

No other axiom reaches them. The positive `newProberRet` has one producer, `NewProber.implOk`'s post; `rtProbeOk`
and `transportOk` occur in no axiom positively except `transport.NewTimeoutTransport.implOk`'s post (unchanged), so
`proberOk` is assembled only by proofs (`Transport.Start`, `rafthttp.proberOk_of_newProberOk`) from those producers.
`etcd_dist.Serve_dist.wp_proof` reaches `http.transportOk` negatively (through `transport.peerRtOk` in `srvPeerRt`,
unchanged by this branch), not `proberOk`; its fingerprint moves with `rafthttp.newStreamRoundTripper.spec`'s post
(see the review).

## Re-review of the restated pair (`axiom` skill): survives

Attacks tried on `rafthttp.addPeerToProber.implOk` with `probing.NewProber.implOk` as restated:

1. **The round tripper** (the defect above): blocked. `NewProber(rt)` gives only `newProberOk p rt`; to call
   `addPeerToProber` a program must prove `proberOk p`, i.e. `rtProbeOk rt'` of some `rt'` with `newProberRet p rt'`
   (opaque, produced only by `NewProber`'s post for the `p` that call returned, so `rt'` is the `rt` passed, item 2).
   `rtProbeOk rt` requires the dynamic type `*http.Transport` (no custom round tripper, no `nil` interface) and
   `transportOk tr`, whose only producer is `transport.NewTimeoutTransport.implOk`'s post (`DefsP.lean`), of the
   non-nil `NewTransport` result (`timeout_transport.go:28-51`); every other mention consumes it
   (`CloseIdleConnections`). The program owns no points-to of that `Transport`, so it cannot reconfigure it. On such
   a transport `RoundTrip` returns an error or a response with a body; `resp.Status`, `json.Decoder` and `Close` do
   not panic.
2. **A prober not from `NewProber`, or over another round tripper**: `newProberRet` is opaque with no law, produced
   only by `NewProber.implOk`'s post, of `mkOk (ptr prober) #l`. A Go program outside `probing` builds a `*prober`
   only by `NewProber`, whose call it must prove (premise above). Cross-world (`notes/axiom-review/ctx-descs.md`):
   a run's pure `newProberRet (mkOk … #l) rt` made a Lean fact relates `l` to a good `rt`; in another run the `*prober`
   at `l` still comes from a `NewProber` call of that run, whose premise is checked there; `newProberRet` being a
   relation (no functionality law), no contradiction follows.
3. **The probe goroutine's other panics**: `endpoints[pinned]` with `pinned < len` (`ss ≠ []`, `hus` a fresh copy
   of length `len(us)`); `http.NewRequest` (`types.plainPeerURL s`: `http://` and `http.urlHostOk`, plus
   `/raft/probing`, which `url.Parse` accepts); `time.NewTicker(proberInterval)` with `proberInterval =
   ConnReadTimeout - 1s` = 4s (rafthttp's unexported variable, its package fact); `status.record`/`recordFailure`
   under the status mutex.
4. **The protocol of calls**: `AddHTTP` of a known id returns `ErrExist` (the target and its goroutine stay); `Remove`
   closes before deleting, so no double `close(stopC)`; `RemoveAll` closes each target's channel once and replaces
   the map; all under `p.mu`; concurrent `addPeerToProber`/`Remove`/`RemoveAll` from rafthttp's lock or not are safe.
5. **`monitorProbingStatus`**: `lg` nil or a logger (`zapLoggerOrNil`); `rttSecProm.WithLabelValues(id)` on a
   one-label vector with a valid UTF-8 `id` (`prometheus.histVecOk h [To]` since #94 interp9, which gives `WithLabelValues` of one value its spec; `utf8Valid id`); returns at
   `StopNotify`.

Rests on: the meaning of `http.transportOk` (the `*http.Transport` `NewTimeoutTransport` built). Its consistency
interpretation is `True` (`Proof/net/http/Interp.lean`, `transportOkRaw.interp`), under which `rtProbeOk` holds of a
nil `*http.Transport`: like `http.srvHandedRaw` (`http-srvhanded.md`), the meaning is load-bearing, and a witness of
`addPeerToProber.implOk` over real code (`NewProber.implOk` no longer reaches `transportOk`) (not the present do-nothing model) would need a
`transportOk` interpretation that excludes a nil transport. Not tried: a Lean counterexample (no gap found).

## Open item: the meaning of `http.transportOk` (coordinator-E #94 7854209177)

The pair's soundness rests on what `http.transportOk` means: `rtProbeOk` excludes a nil `*http.Transport` only
through it. Its consistency interpretation (`Proof/net/http/Interp.lean`, `transportOkRaw.interp`) is `True`, under
which `rtProbeOk` holds of a nil transport. For the net/http witness work (#24 phase 7 S5): a witness of
`rafthttp.addPeerToProber.implOk` over the real code needs an interpretation of `transportOk` that excludes a nil
transport (and gives `RoundTrip`'s error-or-response-with-body contract).

## Convergence

`SpecPlan/Spec/github_com/xiang90/probing/NewProber.lean`/`Api.lean` have the same shape as the old spec:
`NewProber.spec` of every `rt`, and `proberOk`'s `AddHTTP` triple claims it returns with no round-tripper premise
(its goroutine is not mentioned as a hazard; the header lists the interval, the URLs, the slice). Not changed here;
the plan's `proberOk` should take the round tripper (`rtProbeOk`) the same way.
