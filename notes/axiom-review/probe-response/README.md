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

## Translating the real Go methods in Perennial

On 2026-12-28 the following check passed in a private copy on the build VM.
It takes the path to Perennial at `6f0616c0b` with its pinned Lake packages
in sibling directories. It writes a temporary directory under `.lake` and
leaves the supplied checkout untouched.

```sh
bash notes/axiom-review/probe-response/check_time.sh .lake/packages/perennial
```

The minimal change for the two method table entries is to add
`"Time.MarshalJSON", "Time.UnmarshalText",` to `translate` in
`Perennial/Code/time.toml`. Goose and proofgen run on Perennial's Go
1.26.11. The generated `Time.TypeAssumptions` then pins the methods by
`MarshalJSON_unfold` and `ptr_UnmarshalText_unfold`. No change to
`TrustedCode` or to the package imports is needed for this step.
The check also translates `Time.appendStrictRFC3339`, `parseStrictRFC3339`
and the `RFC3339` layout. `Perennial.Proof.time` and
`Perennial.Proof.errors.Link` build. All four
proofs in `TimeMethods.lean` print only the three standard Lean axioms.

* `parseStrictRFC3339.of_parsers` proves the switch between the fast
  parser using `Local` and the fallback `Parse` on the original bytes.
  It requires the fast parser to preserve those bytes, the error
  predicate to hold for nil, and `Parse` to return an error satisfying
  the same predicate. Go's unconditional first switch case disables
  further validation.

* `Time.UnmarshalText.of_parse` proves that the method writes the time
  returned by `parseStrictRFC3339` even on failure. The parser premise
  takes a predicate on the returned error. For the worker it would be
  `http.errStrOk`.
* `Time.appendStrictRFC3339.of_format` checks the year separator, the
  last byte and the numeric zone in Go's strict formatter. Its premise
  on `appendFormatRFC3339` preserves the opening quote and supplies at
  least 20 plain bytes after it. The proof splits and rejoins the last
  five bytes for the two-digit hour check. Both explicit errors use
  `errors.New` and support the `Error` call in `MarshalJSON`.
* `Time.MarshalJSON.of_append` proves allocation of the buffer, both
  quote writes and wrapping of the helper's error by `errors.New`.
  Its premise on `appendStrictRFC3339` returns the buffer and capacity on
  both paths, plain bytes on success and an error whose `Error` method
  returns on failure. The caller chooses the byte predicate. For the probe
  encoder it would be `JsonScan.plainEnc`.

## Three contracts for review

The same script checks [TimeContracts.lean](TimeContracts.lean) against
the generated methods and the probe's actual JSON and HTTP predicates.
All three new proofs use only the standard Lean axioms. The following
contracts are arguments to those proofs.

* `formatSpec` covers `Time.appendFormatRFC3339` with nanos enabled and
  the opening quote already in the buffer. It returns the quote and at
  least twenty bytes, all digits or characters from `+-.TZ:`, with the
  slice and its capacity. This allows an out-of-range year or zone.
  `marshal` proves that the bytes are plain for the probe's JSON scanner.
* `fastSpec` covers `parseRFC3339[[]byte]` at the package's Local pointer.
  It returns a time and a boolean and preserves the input bytes.
* `fallbackSpec` covers `Parse(time.RFC3339, value)` for arbitrary input.
  A non-nil error must be a pointer to a `time.ParseError` whose `Error`
  method can be called repeatedly. Go's `time/format.go` returns errors
  through `newParseError`. The `printable` proof derives the remaining
  HTTP error-tree and method facts from the generated method table.
  `unmarshal` connects both parsers to the worker's zero temporary.

These checks require no successful parse or date round trip. Boundary
tests exercise negative and five-digit years, zone limits, fractional
seconds, fallback parsing and malformed input. They passed with both Go
versions on the VM. They exercise the public callers only.

```sh
for version in go1.26.11 go1.27.3; do
  GOWORK=off GOTOOLCHAIN="$version" go test -race -count=3 notes/axiom-review/probe-response/contracts_test.go
done
```

**What remains.** The formatter `appendFormatRFC3339` and the parsers
`parseRFC3339` and `Parse` still need their own pins and proofs.
An exploratory translation also selected `Time.appendFormatRFC3339`,
`parseRFC3339`,
`Time.locabs`, `Location.get`, `Location.lookup`, `Parse`, `parse`,
`initLocal`, `loadLocation`, `loadTzinfo`, `readFile`, `open`, `read`
and `closefd`. To elaborate the generated code it needed imports of
`internal/stringslite`, `sync`, `runtime` and `syscall`. With them
`Perennial.GeneratedProof.time` built, but `Perennial.Proof.time.Base`
failed at lines 946–952 on the new `pkg_id.sync` initialization
obligations. The extra imports change time's initialization proof.
A full proof also needs to handle the lazy initialization of Local, the
zoneinfo file reads and the body of `Parse`. This experiment
does not pin or prove those dependencies. No production package was changed.
