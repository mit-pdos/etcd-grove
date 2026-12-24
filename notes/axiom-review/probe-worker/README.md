# Peer probe worker review

This is a conditional proof on a review branch. Run from the repository
root on the build VM.

```
p=notes/axiom-review/probe-worker
lake build +Proof.github_com.xiang90.probing.Init $(sed -n 's/^import /+/p' "$p/ProbeCheck.lean")
lake env lean "$p/ProbeCheck.lean"
lake env lean "$p/DirectDecode.lean"
lake env lean notes/axiom-review/probe-worker/RegistryBoot.lean
GOTOOLCHAIN=go1.27.3 go test -race -count 20 notes/axiom-review/probe-worker/probe_test.go
```

The theorem `rafthttp.addPeerToProber.direct` in ProbeCheck.lean
composes registration, both goroutines, the HTTP reader and the
[generated Health decoder](DirectDecode.md). Lean reports only its
three standard axioms and the existing `http.RespCloseAny_implOk`.
The decoder specialization itself uses only the standard three.

The theorem proves `addPeerToProber.directSpec`. Compared with the
ordinary spec, its caller also supplies `codecDirect`, a persistent fact
obtained when a process leaves the codec registry empty. The registration
proof passes it to AddHTTP, which can give the same fact to every forked
worker. No HTTP method has to know about JSON registration.
`rafthttp.Transport.AddPeer.direct` checks this composition at the ordinary
AddPeer interface with the usual callee specs and three explicit method
contracts. Its printed axiom set matches that of the registration proof.

* `literalImpl` must allow the literal probe path and return the original
  Background context. Existing NewRequest admits only two other literal
  paths, and a request produced by WithContext also satisfies reqOwn.
* `tripImpl` needs a response or a transport error from the peer's concrete
  transport. The URL proof supplies a plain host, a fixed path, no headers,
  an empty body and the names-only request predicate. It supplies no
  registration evidence for the host. The worker uses the status text
  for diagnostics. Only a 200 reply needs fresh reader permission.
* `timeSpec` covers UnmarshalText on a temporary zero time with a fresh
  byte copy. The generated decoder installs it only on success.

## Checking the server links

`server_link.py` prints a scratch Lean module using the generated server
`Link.lean` and the hand-written `StartLentLinked.lean`. It replaces the
registration call with `addPeerToProber.direct` and passes its three
contracts as arguments along the affected call paths. It checks both
`applyConfChange` and `applySnapshot`, including the crash snapshot path.
Both source files and the production link generator remain untouched.

```
p=notes/axiom-review/probe-worker
python3 "$p/server_link.py" > .lake/ProbeLink.lean
lake build $(sed -n 's/^public import /+/p' .lake/ProbeLink.lean)
lake env lean .lake/ProbeLink.lean > .lake/ProbeLink.out
python3 "$p/server_link.py" --baseline > .lake/ProbeBefore.lean
```

Run the last generated file with `lake env lean` in a built checkout of
the review base `244a2f5791a`. Each of the 18 queries prints the original
axioms for the corresponding result. Compare the names as sets because
their order can differ.

* All 18 lose `rafthttp.addPeerToProber.implOk`. Only the registration
  proof gains `http.RespCloseAny_implOk`, already used by its callers.
* Each of `EtcdServer.wp_Start`, `wp_StartPool` and `wp_StartL` goes from
  37 to 36 printed axioms. Each theorem also takes the three explicit
  probe contracts. `#print axioms` excludes theorem parameters.

This comparison covers names on the review base. Production integration
still needs the reviewed contracts, member startup wiring and a fresh
trust comparison on the landing base, including changed statements.

## The two HTTP premises

`ofHTTP` specializes the conditional proof to the concrete method bodies.
The proposed `literalImpl` and `tripImpl` are hypotheses for review. The
registered-address contract is unchanged. The theorem
`probing.decodeProbe.direct` supplies the decoder premise using `timeSpec`.

The response exposes only StatusCode, Status and Body. A non-200 response
provides one copy of an existential precondition and a Close triple that
consumes it. The [101 test](upgrade.md) checks this case. Goose translates
the wrapper and both promoted Close methods. The only hand-written change
in TrustedCode is a type import for the pointer to bufio.Reader. This avoids
adding bufio to the modeled initialization sequence. The generated pointer
method loads the embedded interface and dispatches Close. The proposed
RoundTrip premise pays for that call on the returned connection.

For 200 the transport supplies a closer and a fresh reader whose state is
private to the decoder. Each read can use all of the destination as scratch
and can return bytes and an error together. There is no progress guarantee.
After a read returns no bytes and EOF or unexpected EOF, subsequent reads
cannot yield bytes. This matters when the decoder fetches again after a
number. In Go 1.27.3, see net/http/transport.go lines 3250–3271 for
bodyEOFSignal and 3346–3373 for gzip initialization errors, and
compress/gzip/gunzip.go lines 245–284 for gzip read errors. The reader
does not grant a protocol fact, a byte limit, or a prediction of contents.

`fetchOfRead` instantiates the translated `Decoder.fetch` proof with
the 200 response reader. It covers buffer compaction, growth, retry on
zero bytes with no error, and a final read that returns data and an error
together. An empty EOF becomes unexpected EOF. Other errors keep their
pointer typing for Go equality. The existing connection proof and this
one share the same allocation and copy steps.

`Decoder__badStart_reader.lean` derives the first Decode’s fetch size bounds
from the live slice and its capacity. It also proves the malformed-prefix
path. After an initial comma or colon, the temporary cursor skips whitespace
and may reach the end of several consecutive buffers. The loop restores the
whole buffer before each fetch. A read error ends the loop with a JSON syntax
error. `badStartOfRead` checks this path with the HTTP reader and proves the
caller can use the resulting error for diagnostics.

`ScanFirst.lean` proves that on Done the signed indices in the first
readValue select one nonempty valid JSON value, even before EOF. The
proof skips the leading whitespace, shifts the scan to offset zero, and
cuts off anything after the value.

`readValueOfRead` applies the entire translated `readValue` loop to the
200 response reader. It takes a Scan field satisfying `scanOk JsonScan.scanF`.
Each iteration retains all bytes read so far and the reader state agrees
with the EOF flag. After a number at EOF, another fetch can return an error
or keep retrying, but it cannot produce data. This rules out the explicit
unsupported case in the Go model. A successful call returns an owned valid
JSON slice. Every returned error supports the probe’s diagnostics. Lean
reports only propext, Classical.choice and Quot.sound for this theorem.

The direct decoder proof gets the Scan field from the unregistered
`decoderCodec` path. The worker retains the separate Close permission
while Decode consumes the reader. It closes the response even on a
read, syntax or destination error.

## Establishing an empty registry

`RegistryBoot.lean` checks the first call to the actual JSON initializer.
The lock owns half of the registry cell. A server that will never register a
codec can make the other half permanently read-only at nil. Each worker can
then prove that the value read while holding the lock is nil and give the
lock its half back. A process that registers a codec needs the writable
half for `SetCodec` and must keep its existing initialization proof.

The ownership argument is independent of the scanner change in #102.
`Transport.Start` takes this process's observation and saves it with the
two probers in `trProbers`. Each `Transport.AddPeer` opens that predicate
before registering pipeline and stream probes. This works for later peer
additions too. Remove and Stop can forget the observation. The extra fact
is never part of the durable image. After a crash the replacement process
must obtain its own fact from its new initializer.

To check the individual server construction proofs with the observation
as an explicit input, run these targets together.

```
p=Proof.go_etcd_io.etcd.server.v3.etcdserver
d=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash
lake build +$p.NewServer +$p.NewServerR +$p.NewServerLent \
  +$d.skel.NewServerFreshCore +$d.restart.NewServerRestartCore \
  +$d.restart.NewServerRestartCoreSel +$d.m1.NewServerRestartCoreSelRt \
  +$p.api.rafthttp.TransportRemove +$p.api.rafthttp.TransportStop
```

These are conditional proofs. The generated production server link still
expects the original registration proof. The guarded, linked constructors
and their callers need the same startup input when that link is replaced.

## Why close alone on a failed probe

With Go 1.27.3 and a standard HTTP/1 transport, the local test gets
`*http.readWriteCloserBody` on 101 with an Upgrade header, even though
the request was a plain GET. A 200 and a 503 with no data both returned
`http.noBody`. All 60 cases passed under the race detector. The existing
registered-address rule excludes an Upgrade response. A plain URL alone
cannot justify applying that rule. On a non-200 response the worker only
closes the body and records failure. The contract asks for exactly one
Close on that branch.

Registration and Status take the map lock separately. A duplicate
registration leaves the existing target in place. Removal in between can
produce a lookup miss or a different target. Once selected, the monitor
keeps the selected status's own measurement mutex and stop-channel
observation, without owning the right to close the channel.

## Finding the first call

Run `python3 notes/axiom-review/probe-worker/first_json.py` from the repository
root. The check uses the translated initializer's execution order and skips
each earlier import only if its transitive imports exclude `encoding.json`.
For a fresh package table, the distributed etcd server reaches JSON through
`etcdstart → v3rpc → membership`. The single-process etcd and Kubernetes
programs take this same path through `restartN` and `cluster3`, respectively.
The distributed Kubernetes proof runs the etcd server as a separate process.

## Checking the distributed server initializer

Run with the package tables generated for this branch.

```
python3 etc/gen-init.py --check
for root in etcd.dist.server etcd.all k8s.all; do
  srv=Proof.github_com.mit_pdos.etcd_grove.examples.$root
  lake build +Proof.runtime.InitEmpty +$srv.InitLinked +$srv.PkgTable || exit 1
  python3 notes/axiom-review/probe-worker/server_boot.py "$root" > .lake/JsonBootServer.lean || exit 1
  lake env lean .lake/JsonBootServer.lean || exit 1
done
```

The script defaults to the distributed server. For each root it generates
a scratch Lean proof using the existing initializer proofs and that root's
package table. It leaves the source files alone.
The last three axiom lists compare `wp_server_direct`, `wp_server_fresh`
and `wp_initialize'`.

The key step is to strengthen the package table only for this program.
For each package on the first import path from the root to JSON, the entry
records `codecDirect` alongside the usual package fact. On first use the
initializer establishes both. A repeated call gets both from the table.
`wp_server_fresh` uses `ownInitializing_of_empty` to start from the empty Go
package state and the usual metric registration rights. It returns the
ordinary initialized package fact and the persistent registry observation.

For each import preceding the call on the path, Lean checks the package
table equations for that import and its dependencies. After the call, the
caller has persistent evidence that the registry is empty. It can forget
the extra table facts, run the remaining imports with their ordinary
proofs, and restore the stronger table with the same evidence. Both
conversions preserve the list of pending registration rights.

For integration, generate the variants in `etc/gen-init.py`, reuse the
existing package table proof for unaffected imports and pass the result
through member startup to the server constructors. In the distributed
crash proof, `ThmA.lean` currently discards the initializer's table.
Use `wp_server_fresh` there and include the observation in `Rg`, the
resources passed to the current run of MainLogger. Give it to
`hLaws.newServer` with the package fact. This keeps it out of the
generation slot and the crash handler. Those calls still need to be
connected in the production proof.
