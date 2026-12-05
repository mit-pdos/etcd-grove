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

The claim is true of etcd's peer handler at the pin (the fork's `d60ae05`, `server/lease/leasehttp/http.go`):

- **The routing.** etcd's peer mux mounts `leasehttp.NewHandler(s.lessor, s.ApplyWaitCommit)` at `LeasePrefix`
  (`/leases`) and `LeaseInternalPrefix` (`/leases/internal`, `http.go:36`), both exact patterns. A request whose
  path is exactly `/leases/internal` reaches the lease handler and no other; the mux's own answers (`404`, a
  redirect for an uncleaned path) are not `200`s (`srvStatuses`, `peerMuxProtoOk`).
- **The handler's answers on that path** (`ServeHTTP`, `http.go:58-166`): a non-`POST` is `405` (`:60`); a body over
  the limit `413` (`:68`), unreadable `400` (`:71`); then the `case LeaseInternalPrefix` arm (`:108`): undecodable
  `400` (`:111`), the wait timed out `408` (`:117`), no such lease `404` (`:125`), a demoted lease `500` (`:150`), a
  `proto.Marshal` error `500` (`:156`); otherwise `w.Write(v)` (`:166`) of `v = proto.Marshal(resp)` with
  `resp = &leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse: &pb.LeaseTimeToLiveResponse{Header:
  &pb.ResponseHeader{}, ID, TTL, GrantedTTL}}` (`:129-131`, `Keys` added when asked). Every `http.Error` is a
  status other than `200`. The one `200` is that `Write`, of a message whose two fields are set (non-nil pointers,
  which protobuf-go encodes as present length-delimited fields even when empty: an empty `ResponseHeader` is the
  bytes `0a 00` inside the `LeaseTimeToLiveResponse`).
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

`examples/axiomcx/peerhandlerleaseint/` (go1.27.3, the fork at the pin, real `lease.NewLessor` over a real
backend, the real `leasehttp.NewHandler` behind a `ServeMux` as etcd mounts it, an `httptest` server):

- `TestTTL200Body`: six `200`s at `/leases/internal` (three leases: no keys, two keys with NUL/`0xff`, 5000 keys;
  `Keys` false and true), each decoded with the real `proto.Unmarshal`: `LeaseTimeToLiveResponse` and its
  `Header` non-nil, the ID the one asked for. PASS.
- `TestTTLNon200`: missing lease `404`, a non-request body `400`, `GET` `405`, a demoted lessor `500`. PASS.
- `TestKeepAlive200NotTTL`: the `/leases` `200` is not `leaseTTLBodyOk` (why the clause names the path). PASS.

## Caveats

- **C1 (scope).** The claim is about etcd's peer handler (`NewPeerHandler_dist`'s); a deployment that mounted
  another handler at `/leases/internal` would not meet it. No such deployment is in the statements.
- **C2 (what the client gets).** The clause speaks of the whole body offered; a client that read a prefix gets
  only `∃ w, bs <+: w ∧ leaseTTLBodyOk w` (D1). The #89 client must decode only a body it read whole (to `EOF`).
