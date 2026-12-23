# Review: `raftProto`'s `/leases/internal` clause, claimed by `NewPeerHandler_dist`

2026-12-04, worker-b57933be (#85; the land queue's condition, #8 7423415074). An `axiom`-skill review of
the new claim, not of the whole axiom.

## The claim reviewed

`leasehttp-serve/2026-12-04` adds to `raftProto.resp` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/
Stream.lean`, the pure part now `raftRespOk`) the clause

```lean
R.meth = go!"POST" ∧ R.path = leaseInternalPath ∧ st = W64 200 → leaseTTLBodyOk w
leaseTTLBodyOk w := ∃ c : EtcdPb.LeaseIntRespC, w = EtcdPb.leaseIntRespEnc c ∧
  ∃ t h, c.ttlResp = some t ∧ t.header = some h
```

(`leaseInternalPath = "/leases/internal"`). `NewPeerHandler_dist.wp_proof` (an axiom, the interim of #89 approved
in #89 7420568193) says every answer its handler writes is in `raftProto`, so it now also claims: **every `200` the
peer handler writes to a `POST /leases/internal` is protobuf-go's encoding of a `leasepb.LeaseInternalResponse`
whose `LeaseTimeToLiveResponse` and its `Header` are set**. A client (`leaseTimeToLive`'s interim, #89) learns it
through `raftProto_resp_leaseInternal` (and, for a prefix it read, D1's `ReadAll_resp_spec`).

## Verdict: survives

Rechecked on 2026-12-23 at fork revision `3a704941088`. The handler now delegates
TTL response construction to the server.

- **Routing.** The peer mux mounts `EtcdServer.LeaseHandler()` at `LeasePrefix`
  (`/leases`) and `LeaseInternalPrefix` (`/leases/internal`), both exact patterns.
  The server supplies `ApplyWaitCommit`, `leaseRenewAsPrimary` and
  `leaseTimeToLiveAsPrimary` to `leasehttp.NewHandler` in `server/etcdserver/server.go`.
- **Successful replies.** In `server/etcdserver/lease_primary.go`, the TTL callback
  constructs a non-nil `LeaseTimeToLiveResponse` with `Header: &pb.ResponseHeader{}`
  and the requested ID. Only the keys depend on the request's Keys flag.
  The successful return uses that same response. In `server/lease/leasehttp/http.go`,
  `ServeHTTP` wraps it in `LeaseInternalResponse` and writes the result of
  `proto.Marshal`. Protobuf-go encodes the empty but present header as `0a 00`.
  Routing errors, malformed requests, timeouts, callback errors and marshal
  errors have no successful body. An arbitrary callback could return nil or a
  missing header. The claim depends on the callback that the server supplies.
- **One write.** The handler writes the body once, so `respWrite_spec`'s obligation is the clause at the whole of
  `v` (a short write commits a prefix, which the clause does not need to cover: `resp` is asked of what is offered).
- **The encoding.** `leaseIntRespEnc` is the codec model's encoder; that it is protobuf-go's bytes is
  `MarshalPb.spec`'s existing trust (`pbLeaseIntRespC`'s `enc_ok` is proved, the encoder's faithfulness is the
  protobuf model's), not new. The handler's proof discharges the clause from `MarshalPb.spec`'s post
  (`leaseHandler.ServeHTTP`, the time-to-live `200`), and `#85`'s eventual proof of `NewPeerHandler_dist` does so
  through it.

**Attacks tried** (each fails):

1. A `200` at `/leases/internal` with another body: none (above); the keep-alive arm's `200` (a
   `LeaseKeepAliveResponse`, no header) is only at `/leases` (`TestKeepAlive200NotTTL`: it would not meet the
   clause, so the clause must be, and is, keyed on the path).
2. A `200` the server makes without the handler: the server's own statuses (`srvStatuses`) contain no `200`
   (`raftProto_srvOk`); a handler that panics writes nothing committed (`Serve` drops the connection).
3. A `GET`/other method at that path answered `200`: the handler answers `405`; the clause also asks `POST`.
4. A lease with keys, many keys, keys with NUL and `0xff` bytes, `Keys: true`/`false`: every `200` meets it
   (`TestTTL200Body`).
5. A demoted lessor: `500` (`TestTTLNon200`).
6. The other peer handlers (raft's, `/members`, `/version`, the downgrade handler, the promote handler): other
   paths, so the clause is vacuous; their proofs show it (`raftProto_resp_of'` asks a status other than `200`;
   `dgProtoOk_raft`, `streamPath_ne_leaseInternal`, `probingPath_ne_leaseInternal`).

## Go evidence

The tests in `examples/axiomcx/peerhandlerleaseint/` run on Go 1.27.3. They start a
one-member server in a temporary directory and mount its lease handler on an
`httptest` server. Only the primary-change error case substitutes a callback.

- `TestTTL200Body`: six `200`s at `/leases/internal` (three leases: no keys, two keys with NUL/`0xff`, 5000 keys;
  `Keys` false and true), each decoded with the real `proto.Unmarshal`: `LeaseTimeToLiveResponse` and its
  `Header` non-nil, the ID the one asked for. PASS.
- `TestTTLNon200`: missing lease `404`, a non-request body `400`, `GET` `405`, the primary-change error `500`. PASS.
- `TestKeepAlive200NotTTL`: the `/leases` `200` is not `leaseTTLBodyOk` (why the clause names the path). PASS.

## Caveats

- **C1 (scope).** The claim is about etcd's peer handler (`NewPeerHandler_dist`'s); a deployment that mounted
  another handler at `/leases/internal` would not meet it. No such deployment is in the statements.
- **C2 (what the client gets).** The clause speaks of the whole body offered; a client that read a prefix gets
  only `∃ w, bs <+: w ∧ leaseTTLBodyOk w` (D1). The #89 client must decode only a body it read whole (to `EOF`).
