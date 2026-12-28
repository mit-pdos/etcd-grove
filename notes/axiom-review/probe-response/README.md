# Peer probe response on a time encoding error

A 200 response from `/raft/probing` can carry an empty body. At probing
`a49e3df8f510`, `(*httpHealth).ServeHTTP` ignores the error from
`json.NewEncoder(w).Encode(Health{OK: true, Now: time.Now()})`.
For a local zone with a +24 hour offset, `time.Time.MarshalJSON` fails
before the encoder calls the writer. The handler returns normally.

Go 1.27.3's HTTP/1.1 server supplies a 200 in `(*response).finishRequest`.
For HTTP/2 the server's `(*responseWriter).handlerDone` flushes the
response and `writeChunk` supplies the status. The worker in `prober.go`
calls `Decode` even on a 200. An empty body gives `io.EOF`, so the worker
records a failure and advances to the next endpoint.

## Reproduce on the build VM

From the repository root, use the dependency pinned in `examples/go.mod`.

```sh
set -eu
f=$PWD/notes/axiom-review/probe-response/probe_test.go
d=$(mktemp -d)
printf '%s\n' 'Zone Test/Offset 24:00 - MAX' > "$d/zone"
zic -d "$d" "$d/zone"
(
  cd examples
  for zone in UTC "$d/Test/Offset"; do
    TZ="$zone" GOTOOLCHAIN=go1.27.3 go test -race -v -count=3 "$f"
  done
)
```

The test runs the pinned handler on an HTTP/1.1 server and a TLS HTTP/2
server. It checks the negotiated protocol, counts handler writes and runs
the worker's first Decode on the response stream. It sets TZ at startup,
leaving the Go variable `time.Local` untouched. On 2026-12-28 all three
runs per zone gave these outcomes on both protocols.

| Zone | Handler writes | Status | Body | First Decode |
|---|---:|---:|---|---|
| UTC | 1 | 200 | JSON | OK true, nonzero time |
| +24 hours | 0 | 200 | empty | io.EOF |

## Checked Lean results on 31416eb0e7b

```sh
lake build +Proof.errors.ErrStr +Net.Proof.models_lab.jsoncodec.Scan.Lits +Perennial.Proof.time \
  +Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ProbeAddr
lake env lean notes/axiom-review/probe-response/TimeWitness.lean
```

`TimeWitness.lean` checks the responder and worker timestamp contracts
in one environment. The encoding witness allocates the quoted UTC zero
timestamp. The decoding witness leaves the zero temporary unchanged and
returns nil. Each witness proves only consistency of the body contract.
The two method lemmas require a proof of the contract and a method table
entry pinned to that same body. None of the four proofs depends on any
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

`rafthttp/ProbeAddr.lean` proves `probing.probeAddr` for any index selected
from the endpoint list. It takes the address premise of today's
`rafthttp.addPeerToProber.spec` and recovers `http.httpProtoAt` for the
host of the exact GET the worker builds, including the process's permission
to dial without a proxy. The protocol admits this request with a fixed body.

## Remaining work for the two peer probe reviews

* The responder review at `8d53e148409` proves the translated handler
  conditionally on the timestamp method and a change to HTTP completion.
  At `31416eb0e7b`, `http.handlerDoneP` still permits an uncommitted writer
  only on panic. Normal return needs a case retaining the untouched writer,
  empty headers and permission to send an empty 200. The server assumption
  then has to cover completion. This requires trust review.
* The worker review at `3c72df12348` combines the decoder, status monitor,
  registration and crash proofs. Its `tripImpl` predates the stronger
  `addPeerToProber` premise approved in #102 comment 8068917929. Pass the
  address premise through AddHTTP to the worker and use `probeAddr` at its
  current index. A valid host string alone cannot authorize RoundTrip.
* Production linking still needs reviewed method bodies for
  `Time.MarshalJSON` and `(*Time).UnmarshalText`, the GET and RoundTrip
  contracts, the JSON changes and a fresh trust audit. The two witnesses
  are never installed as method implementations. The existing
  `probing.NewHandler.implOk` and `rafthttp.addPeerToProber.implOk`
  remain in the production proof.
