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
so the load after it is stuck, not a panic. Fixing that (Perennial's P2, deferred: `notes/perennial-changes.md`) would not help: the dereference
would then be a Go runtime panic, and Perennial's runtime panics are stuck (`wp_PanicOp`), not a panic value
the handler's spec admits. The proof needs the protocol to say that a member's
`/leases/internal` request carries the field (as the raft protocol says of a member's `X-PeerURLs`,
`etcd-rafthttp-addremote-bad-peerurls-panic.md`); until then that case is a `sorry`.

**Why the protocol cannot simply say so (2026-12-05, #85 7439174663).** A request clause "a `POST` to
`/leases/internal` carries `LeaseTimeToLiveRequest`" contradicts `raftProto_namesOnlyOk`. The handler
checks no cluster id, so the clause cannot be gated on `clusterHdrOk` as the other clauses are, and the
names-only peer senders are admitted at any path:
- `leasehttp.RenewHTTP` (an axiom; `Content-Type: application/protobuf`, as `TimeToLiveHTTP` sends);
- `promoteMemberHTTP` (`promoteHTTPOk`; a nil body).

Measured with protobuf-go against etcd v3.7.2: `RenewHTTP`'s body (`ID` = 0, 5, 2^40) and the empty body
each decode as a `LeaseInternalRequest` with no error and `LeaseTimeToLiveRequest == nil`. (Field 1's
wire type does not match, so it is kept as an unknown field.) The route decided (coordinator-E, #89
7439197748: option 1, no interim axiom):
- `TimeToLiveHTTP` and `RenewHTTP` become proved senders (the `ttlhttp` stage's T1);
- `namesOnlyReq` is narrowed, so a names-only `POST` to `/leases/internal` must carry a body decoding
  with the field set;
- `promoteHTTPOk` gains its fixed path, discharged from the pathless peer URLs (`types.plainPeerURL`);
- the handler is proved over the clause.

Owner: the `ttlhttp` stage (fd2397cc).

## Notes

Found by code reading (2026-12-04); no test. A test would POST an empty body to `/leases/internal` of a
`leasehttp.NewHandler` on an `httptest` server and see `http: panic serving ...: runtime error: invalid
memory address or nil pointer dereference` and the client's `EOF`. The fix would be to answer `400` when
`lreq.LeaseTimeToLiveRequest == nil`. Upstream search 2026-12-04: not done (agents do not report
upstream; the user decides).

**Resolved in the proof (2026-12-09, lease 7(b) Phase A, branch `lease-7b/2026-12-09`).** The `sorry` is gone:
`http.namesOnlyReq` admits a names-only `POST /leases/internal` only with a time-to-live request in its body
(`leaseTTLReqOk`, `Proof/net/http/LeaseIntBody.lean`), `raftProto.req` asks it (`raftLeaseReqOk`), `RenewHTTP` and
`promoteMemberHTTP` are sent only to plain peer URLs (paths `/leases`, `/members/promote/<id>`), and
`MaxBytesReader_spec`'s `EOF` clause gives the handler that the bytes it decoded are the request's body
(`notes/axiom-review/http-maxbytes-eof.md`). The Go behavior above is unchanged: a program that is not an etcd
member can still send such a body; the proof's theorems assume the deployment's senders.
