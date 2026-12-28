# Draining an HTTP response body (#102)

Reviewed 2026-12-23 on `84a9458cafe` with Perennial `1d74e75ce`, Go 1.27.3.
The proof now runs the translated `pkg/httputil/httputil.go:32`.
It removes `httputil.GracefulClose.implOk` and its opaque Go body.
It also removes the standalone `http.respReadAny_of_okP` axiom. Its old
postcondition supported only `ReadAll_any_okP` and gave no contract for
an individual `Read` ([the earlier review](pinN8-small.md)). The trusted
change is to what a successful HTTP response producer provides and what a
tracked read returns, via `respReaderChoice` in `Proof/net/http/Boundary.lean`.

## Why a shared reader

In `server/etcdserver/api/rafthttp/snapshot_sender.go:147`, after a
successful round trip, `snapshotSender.post` schedules a timer that calls
`GracefulClose(resp)` and immediately calls `io.ReadAll(resp.Body)`.
The callback can start before, during, or after that call. Neither side
holds a caller lock. The exclusive `respRead_spec` takes `respReader`
across a potentially blocking method call. A caller invariant could not
lend it through that interval while allowing the other reader to run.

The producer offers an additive choice between an exclusive token and
a consuming update to shared reading. The update is essential. A plain
persistent conjunct could be extracted while retaining the exclusive
reader, allowing a competing reader to invalidate the prefix guarantee.
Tracked reads return the same choice with their new offset. In
`Proof/net/http/AxiomsCore.lean`, the theorem `respReadAny_of_ok` spends
the choice to obtain persistent `respReadAny` and `respDrain`, with no
way back to exclusive mode. It derives the latter from `respDrainImpl` by
dispatch on `cliBodyTyOk` using the package `Assumptions`. The record
`httpPredsLit` names the four `Read.impl` bodies explicitly for the #94
pin check. There is no claim about arbitrary implementations of
`io.Reader`.

* For `noBody` the transfer identifies the receiver as the empty struct
  value. An unrestricted Lean `val` could even represent a panic. Go's
  `net/http/http.go:194–196` gives this type `WriteTo`, which returns
  zero and nil. Its code is translated here, and `io.Copy` takes this
  method in preference to the destination's `ReadFrom`.
* For the other four types, `io.drainRead` in `Proof/io/DrainReader.lean`
  permits a call with initialized `io` and exclusive ownership of the
  8192-byte pool buffer. It returns ownership of that buffer with
  arbitrary contents, an arbitrary count and an error with pointer
  typing for the comparison with `io.EOF`. It imposes no sequence,
  prefix, partition, total length, completion or success property.
  `io/io.go:655–677` fixes the size of each buffer. The loop may run
  arbitrarily often. Its signed count can wrap without affecting the
  next iteration. The Lean proof uses the existing `sync.Pool` proof.
* The transfer does not create a closer. `RoundTrip` and
  `leasehttp.ClientDo` already return `respCloser`. The stream dialer
  and snapshot timer use it directly. `RenewHTTP` and `TimeToLiveHTTP`
  now pass it through `readResponse` to its two drain paths.
  The over-limit path still uses the exclusive close.

## Go and model checks

The producers in `Proof/net/http/Boundary.lean` and
`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/ClientDo.lean` require
the existing HTTP transport boundary. This includes `Client.Get` and
`Client.Do` using that transport. The same reader token is threaded by
exclusive reads. The existing `cliBodyTyOk` argument covers the HTTP/1
responses from this transport. Hand-made response bodies, upgrades, and
arbitrary HTTP/2 transports are outside that argument.

* `net/http/transfer.go:847,1003` guards `*body.Read` and `Close` with
  the body's mutex, including the closed state.
* `transport.go:3250–3302` checks `*bodyEOFSignal` state under its mutex,
  delegates the actual read to the body, and protects the one-shot
  callback. Its wrapper lock need not span the blocking read.
* `transport.go:3341–3415` guards the gzip reader with a mutex and a
  concurrent-read sentinel. Another read can fail while it is in use.
  A close during a read delays recycling the active reader.
* `client.go:997–1016` delegates `*cancelTimerBody.Read` and `Close`
  to the wrapped body and can return a timeout error.
* In the existing #94 simultaneous interpretation no dial succeeds,
  so `http.respReaderP_interp_false` follows from the exclusive side of
  the choice (`Proof/net/http/WitCli.lean`). This is a consistency check. The Go
  behavior of successful requests remains a trusted assumption.

Run the independent test with the repository's Go version.

```sh
cd notes/axiom-review/graceful-close
GOTOOLCHAIN=go1.27.3 go test -race -count=20 -timeout=3m -v drain_test.go
```

The test starts a direct `Read`, `ReadAll` and `Copy(io.Discard, body)`
with a common start signal. The copying goroutine also closes the body.
The server holds payload until the readers are ready. The test checks
the concrete types, the two copy dispatch paths and the direct read's
count. The four cases passed in all 20 runs without a reported race.
They cover `noBody`, `*bodyEOFSignal`, `*gzipReader`, and
`*cancelTimerBody`. The underlying `*body` is exercised through the
transport wrappers. The test does not force every possible interleaving.
