---
upstream: none
checked: 2026-12-04
links: []
blocks-proof: no
---

# leasehttp: a `/leases/internal` request without its `LeaseTimeToLiveRequest` panics its handler

A POST to a member's peer URL `/leases/internal` whose body decodes as a `LeaseInternalRequest`
without its `LeaseTimeToLiveRequest` field (an empty body, for one) makes `leaseHandler.ServeHTTP`
read `lreq.LeaseTimeToLiveRequest.ID` through a nil pointer (`server/lease/leasehttp/http.go:124`):
a nil-pointer dereference. `net/http` recovers the handler's panic: the member logs a stack trace and
drops the connection, and stays up.

**Why not an issue:** no harm beyond a log entry: the member does not exit, the deferred
`r.Body.Close()` runs, nothing is locked at that point (the lessor is not called yet) and the request
is dropped, as a rejected one would be; and only a sender that is not an etcd member (with a client
certificate, when peer TLS is on) sends such a body: etcd's own sender, `TimeToLiveHTTP`, always sets
the field.

## Proof

no: the handler's proof (`Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/leaseHandler__ServeHTTP.lean`,
#85) cannot reach the dereference's panic either way: Perennial computes a field's address through a
nil pointer without panicking (its `structFieldRef_step`, a FIXME in `Perennial/Golang/Defn/PostLang.lean`),
so the load after it is stuck, not a panic. The proof needs the protocol to say that a member's
`/leases/internal` request carries the field (as the raft protocol says of a member's `X-PeerURLs`,
`etcd-rafthttp-addremote-bad-peerurls-panic.md`); until then that case is a `sorry`.

## Notes

Found by code reading (2026-12-04); no test. A test would POST an empty body to `/leases/internal` of a
`leasehttp.NewHandler` on an `httptest` server and see `http: panic serving ...: runtime error: invalid
memory address or nil pointer dereference` and the client's `EOF`. The fix would be to answer `400` when
`lreq.LeaseTimeToLiveRequest == nil`. Upstream search 2026-12-04: not done (agents do not report
upstream; the user decides).
