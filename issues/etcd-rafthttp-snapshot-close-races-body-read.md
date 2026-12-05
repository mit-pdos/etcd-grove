---
upstream: none
checked: 2026-12-05
links:
blocks-proof: no
---

# rafthttp: closing a snapshot that is still being sent races with the HTTP transport reading it

When a leader's snapshot send ends before the HTTP transport has finished reading the request body,
the sender closes the snapshot reader while the transport's write loop is still inside its `Read`,
and the race detector reports a data race on the reader's byte count. It happens when the peer is
stopped during a send (member removed, server shutting down), and when the receiving member
answers before reading the whole snapshot (cluster ID mismatch, failure to save the snapshot).

**Expected:** a request body should tolerate `Close` concurrently with `Read`, as
[`http.RoundTripper`](https://pkg.go.dev/net/http#RoundTripper) allows the transport to close the
body "in a separate goroutine even after RoundTrip returns" (and `Client.Do`: "The Body may be
closed asynchronously after Do returns"), so its write loop may still be reading when the caller
moves on; or the sender should not close the snapshot until the transport is done with it.

**Impact:** every release with the exact-size snapshot reader. A leader sending a database snapshot
(`MsgSnap`, to a new or slow member) in the default configuration reaches it if the send is
interrupted: the peer is removed or the server stops mid-send, the transport's context is canceled,
or the receiver rejects the snapshot early. The race is on one `int64` counter: on 64-bit targets the
`Close` reads an old or new count and returns `ErrShortRead` either way (the send has already
failed), so no wrong result is known; it is undefined behavior under the Go memory model, it can tear
on 32-bit targets, and it makes `-race` runs that interrupt snapshot sends fail.

**Reproduction:** `TestSnapshotSendStopRacesBodyRead` and `TestSnapshotSendEarlyResponseRacesBodyRead`
in [`issues/etcd-rafthttp-snapshot-close-races-body-read/snapshot_sender_race_test.go`](etcd-rafthttp-snapshot-close-races-body-read/snapshot_sender_race_test.go),
copied into `server/etcdserver/api/rafthttp` at etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587
(2026-12-04, `main`), go1.27.3 linux/amd64 (`GOTOOLCHAIN=local`). Each drives the real
`snapshotSender.send` with `snap.NewMessage` over a pipe (as `etcdserver.newSnapshotReaderCloser`
gives it), a real `http.Transport`, and the real `snapshotHandler` in an `httptest` server; each sends
ten snapshots. Both pass without `-race`. Under `-race`, the first failed 20 of 20 runs and the
second 19 of 20, every failure the race below (one round per test instead of ten: 13 and 6 of 20).

```
$ (cd server && go test -race -count=1 ./etcdserver/api/rafthttp -run '^TestSnapshotSendStopRacesBodyRead$')
==================
WARNING: DATA RACE
Read at 0x00c000300790 by goroutine 34:
  go.etcd.io/etcd/pkg/v3/ioutil.(*exactReadCloser).Close()
      pkg/ioutil/readcloser.go:62 +0x55
  go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp.(*snapshotSender).send.deferwrap1()
      server/etcdserver/api/rafthttp/snapshot_sender.go:74 +0x39
  ...
Previous write at 0x00c000300790 by goroutine 39:
  go.etcd.io/etcd/pkg/v3/ioutil.(*exactReadCloser).Read()
      pkg/ioutil/readcloser.go:48 +0xa8
  io.(*multiReader).Read()
      /usr/local/go/src/io/multi.go:26 +0xf9
  ...
  net/http.(*transferWriter).writeBody()
      /usr/local/go/src/net/http/transfer.go:369 +0xef3
  net/http.(*Request).write()
      /usr/local/go/src/net/http/request.go:772 +0x1367
  net/http.(*persistConn).writeLoop()
      /usr/local/go/src/net/http/transport.go:2836 +0x35d
  ...
--- FAIL: TestSnapshotSendStopRacesBodyRead (6.04s)
    testing.go:1867: race detected during execution of test
FAIL
```

**Cause:** [`exactReadCloser`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/pkg/ioutil/readcloser.go#L46-L66)
adds to `br` in `Read` (line 48) and reads it in `Close` (line 62) with no synchronization.
[`send`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/api/rafthttp/snapshot_sender.go#L67-L143)
closes it twice when it returns, through `defer body.Close()` (line 74) and
`defer merged.CloseWithError(err)` (line 97,
[`message.go#L58`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/api/snap/message.go#L57-L66)).
[`post`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/api/rafthttp/snapshot_sender.go#L147-L183)
returns on `stopc` (line 175) without waiting for its `RoundTrip` goroutine, and `RoundTrip` itself
returns as soon as the response arrives (go1.27.3 `net/http/transport.go:3128`, `case re := <-resc`)
or the connection closes (`:3109`), without waiting for the write loop (`:2836`), which may still be
reading the body; the transport's own close of the body after a failed round trip
(`transport.go:758`) is likewise not ordered with the write loop's `Read`.

## Proof

no: the exact reader is inside the trust-boundary axiom `snap.NewMessage`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/NewMessage.lean`), whose `Close` post
`snap.closeErr` (`nil` or `ErrShortRead`) holds for either value a word-sized racy read of `br` sees;
the proof's body contract allows `Close` concurrently with `Read` (`streamCloseOk`). It would block a
translated exact reader: a racy non-atomic access is undefined in Perennial, so that proof would need
`Close` ordered after the last `Read` (this fix, or the sender waiting for the transport).

## Fix

[`fix.patch`](etcd-rafthttp-snapshot-close-races-body-read/fix.patch) (against
etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587): `br` becomes an `atomic.Int64`, so `Close`
may run concurrently with `Read`, as a request body's must. With it both tests and `TestSnapshotSend` pass
under `-race` (10 runs), and so does `pkg/ioutil`. The alternative, `send` waiting for the transport to finish with the body before
closing it, relies on net/http's internals; the reader is the one that must allow it.

## Notes

Found while checking `notes/axiom-review/stream-read-errstr.md` (2026-12-05), which reproduced the
race with a direct `Close` during a blocked `Read`. The early-response test depends on socket buffer
sizes: the server reads 256 KiB of an unread body before answering, and the write loop must be
waiting on the snapshot rather than the socket when the answer arrives. GitHub's issue search
(`exactReadCloser`, `readcloser.go`, snapshot sender race) found nothing.
