# Review s11l (grpc lead 11, #81): the six old trusted Lease protobuf models

**Recorded by grpc lead 11 (2026-12-05) as F9 (the `LeaseTimeToLiveResponse` model's `Keys` elements: a crash of grpc's marshal) and F10 (the three lease reply models leave `unknownFields` unconstrained: F7 class on the reply side, the client decodes another message); both false; F9 fixed 2026-12-05 by branch `grpc-f9/2026-12-05` (review `f9-ttl-keys-review.md`), F10 open.** Not etcd bugs. Reproduce: `cd notes/axiom-review/lease-reply-models && GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -count=1 -run '^TestTTLKeysElementRace$' .` (F9) and `-v -run Unknown .` (F10). Fix direction: the switch's instance-backed models (`pbLease*ResponseU`, `roC` with `c.uf = []`), as for Watch/Authenticate.

**Fixed by (b) (2026-12-05, branch `grpc-lu/2026-12-05`, #81; coordinator-E #81 7443754981, 7444666161; ledger 2026-12-05 "(b)"):** F10 for the three lease replies (`send` is the instance's frozen message, `lease{Grant,TTL,Leases}RespSend`: every level's unknown fields `ufWire` at its schema, no record of a declared field; hidden cells in protobuf's invariant), F9 subsumed (`keysFz`); `recv` stays field-wise, the TimeToLive keys now in the model. Fresh non-author review pending.

2026-12-05, helper s11l, non-author, read-only. Worktree `/shared/etcd-grove-wt/grpc-l11rv` at `origin/lean`
`370c3a7eba`. Method: the `axiom` skill (claims, Go code at the pin, attacks, Go evidence); no Lean run, no VM.
Pins: etcd fork `d60ae0595` (`.lake/go-src/etcd`), grpc-go v1.84.0, protobuf-go v1.36.12, golang/protobuf v1.5.4,
toolchain go1.27.3 (`etc/goose.py` `GO_TOOLCHAIN`). Go tests: `lease-reply-models/lease_test.go` (own module; `go.mod`
replaces etcd's api by `/shared/etcd-grove/.lake/go-src/etcd/api`); outputs `test-unknown.out`, `test-ttl-race.out` (first 80 lines), `test-ttl-norace.out` (first 60 lines of 1 of 5 identical runs).

## Summary

| axiom (`Proof/go_etcd_io/etcd/client/v3/PerTypeLease.lean`) | verdict |
|---|---|
| `pbLeaseGrantRequestT_reg` (:519) | SURVIVES |
| `pbLeaseGrantResponseT_reg` (:524) | **FALSE** (F7: client's `recv` contradicted; Go-side, Lean triple needs `SetUnknown`) + F1 (semantic) |
| `pbLeaseTimeToLiveRequestT_reg` (:540) | SURVIVES, one CONCERN (whole-struct `r ↦□ v`, F3 shape) |
| `pbLeaseTimeToLiveResponseT_reg` (:546) | **FALSE**: Keys-element race crashes grpc's marshal (`fatal error: fault`, SIGSEGV), 5/5 runs, reachable by translated code; also F7, F1 |
| `pbLeaseLeasesRequestT_reg` (:552) | SURVIVES |
| `pbLeaseLeasesResponseT_reg` (:557) | **FALSE** (F7: duplicate lease on the client; Go-side, needs `SetUnknown`) + F1 (semantic) |

A registration alone only equates the opaque registry to a model; what is false is the claim it makes through the
generic transport axioms that consume the registry: `grpc.Server.Serve.wp_proof` (a handler's success post `Rep.send
resp m' ∗ Φ m'`, `grpcMethodOkMd`, `InvGrpcBase.lean`), and `grpcInvokerOk`'s attempt (`InvGrpc.lean:858-880`: success
gives `Rep.recv out m' ∗ Rep.recvOwn out m'`). `send` is what the handler (or client) gives the transport, `recv` what
the receiver gets; `RepSat`/`ReqSat` (`InvGrpcBase.lean:1011-1024`, proved) only check the models' internal
consistency through the Lean store, not against protobuf-go's decoder.

## The models (expanded)

`pbXT := { pbX with }` for all six (`PerTypeLease.lean:40,91,253,305,363,404`).

Requests (`InvLease.lean:135`, `InvLeaseRead.lean:151,178`), all with `wireLen _ := wireSlack` (256, `InvOp.lean:488`),
`blank` the zero struct, `own` any struct:
- `LeaseGrantRequest`, `M = w64 × w64`: `send inp m := ∃ req, inp ↦ req ∗ ⌜m = (req.TTL', req.ID') ∧
  req.unknownFields' = slice.nil⌝`; `recv r m := ⌜r ≠ null⌝ ∗ TTL(r) ↦□ m.1`; `recvOwn r m := ID(r) ↦ m.2`.
- `LeaseTimeToLiveRequest`, `M = w64 × Bool`: `send` as Grant's (whole struct owned, `uf = nil`); `recv r m := ∃ v,
  r ↦□ v ∗ ⌜(v.ID', v.Keys') = m⌝` (the whole struct, `state`/`sizeCache`/`unknownFields` included).
- `LeaseLeasesRequest`, `M = Unit`: `send inp _ := ∃ req, inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝`; `recv := True`.

Replies (`send = recv`, persistent; `wireLen` default `grpcMsgMax`; `recvOwn` default `True`):
- `leaseGrantRespMsg l m` (`InvLease.lean:85`): `l ≠ null ∗ ∃ h, Header(l) ↦□ h ∗ hdrFull h m.hdr ∗ ID(l) ↦□ m.id ∗
  TTL(l) ↦□ m.ttl ∗ Error(l) ↦□ m.err`;
- `hdrFull h m` (`cache/v3/InvEtcdTxnOwn.lean:196`): `h ≠ null ∗` the five header fields `↦□` (no hidden cell);
- `leaseTTLRespMsg l m` (`InvLeaseRead.lean:85`): `l ≠ null ∗ ∃ h ks, Header ↦□ h ∗ hdrFull h m.hdr ∗ ID ↦□ ∗ TTL ↦□ ∗
  GrantedTTL ↦□ ∗ Keys(l) ↦□ ks` (not `ks`'s elements, not their bytes: the docstring's "documented limit (L2)");
- `leaseLeasesRespMsg l m` (`InvLeaseRead.lean:99`): `l ≠ null ∗ ∃ h sl ps, Header ↦□ h ∗ hdrFull h m.hdr ∗ Leases(l)
  ↦□ sl ∗ sl ↦*□ ps ∗ ⌜ps.length = m.ids.length⌝ ∗ [∗list] k ↦ p ∈ ps, ∃ id, ⌜m.ids[k]? = some id⌝ ∗ ID(p) ↦□ id`.

None of the reply predicates says anything of any level's `state`, `sizeCache` or `unknownFields` (reply, header,
`LeaseStatus` elements). The registry has exactly one registration per type (grep of the whole tree).

## Per class

### F7 (unknown fields)
- **Requests: survive.** All three `send`s own the whole struct with `unknownFields' = slice.nil`; the messages have
  no sub-message, so nothing unpinned reaches the wire. Server side: etcd's codec (`v3rpc/codec.go`, golang/protobuf
  `proto.Unmarshal`) resets then decodes; `recv` claims nothing of unknown fields.
- **Replies: false.** `send` leaves the reply's and the header's `unknownFields` unconstrained. protobuf-go marshals
  unknown bytes verbatim after the known fields (`internal/impl/encode.go`, `marshalAppendPointer`), and the client's
  decoder applies a record of a known number with the right wire type: last-wins for a scalar, merge for the header,
  append for a repeated field. So the client's decoded reply is not `recv` at the `m` the server's `send` held:
  - Grant: reply `{Header{Revision 5}, ID 7, TTL 10}` with unknown `ID=0, TTL=99`, header unknown `Revision=1` → client
    decodes `ID=0 TTL=99 Revision=1` (`TestGrantUnknownOverridesRecv`; `ID = 0` is `NoLease`, which
    `etcdLeaseGrantSpecAny` excludes);
  - TimeToLive: unknown `ID=8` → client `ID=8` for a reply whose `send` says 7 (`TestTTLUnknownOverridesRecv`);
  - Leases: `Leases [{ID 1}]` with an unknown field-2 record `LeaseStatus{ID 1}` → client `[1 1]`: `ps.length =
    m.ids.length` fails, and the lease is listed twice, which `examples/etcd/lease`'s `Main` checks with a panic
    (`TestLeasesUnknownDuplicates`).
  Each test panics on the check a program proved from `recv` would discharge (`uf.out`). Malformed unknown bytes
  (`0x80`): no panic; the client gets `Internal: grpc: failed to unmarshal the received message` (error path,
  `TestMalformedUnknownIsAnError`, PASS).
  **Reach in Lean**: putting such records in a reply needs `ProtoReflect().SetUnknown` (not translated, no spec), as
  sibling F7; a decoded reply re-sent (the follower's TTL reply decoded from the leader, `leasehttp`) only holds records
  its schema refused, which the client's same schema refuses again, so no translated path overrides. No Lean triple
  built. `ProtoMsg.wireLen`'s docstring (`InvGrpcBase.lean`) already says these levels' unknown fields are not pinned;
  the `recv` consequence is not stated there. Fix direction: pin `unknownFields` in `send` at each level (`↦□ us ∗ us
  ↦*□ []`, or `ufWire` of the level's schema with no known number), as the frozen `pbMsg` models do.

### F1 (sender keeps cells the transport writes)
- Requests: no. `send` gives up the whole struct and gets back `∃ req, inp ↦ req` (any `sizeCache`/`state`).
- Replies: **false as stated, not Go-observable** (same standing as sibling F1/F4). `send` takes only program fields
  `↦□`; a handler may keep the reply's (and header's, `LeaseStatus`'s) `sizeCache`/`state` owned (e.g. in an invariant)
  while grpc's marshal (etcd's codec → golang/protobuf `proto.Marshal` → protobuf-go size pass) stores into them.
  Only protobuf's runtime reads those cells, so no panic follows. etcd's own handlers do not keep them
  (`LeaseServer__LeaseTimeToLive.lean:82,178`, `LeaseServer__LeaseLeases.lean:85` put them into `pbMsg`).
  Also a read without permission: grpc reads `unknownFields` which `send` does not lend (writable only via
  `SetUnknown`).

### F3 (persistent `↦□` of written cells)
- Reply `send`/`recv`: no hidden cell is `↦□`; the client's decoded header has `state = nil` (nested decode does not
  call `ProtoReflect`) and a later `String()` would set it, but `recv` claims nothing of it. Survives.
- **CONCERN, `LeaseTimeToLiveRequest.recv`**: `r ↦□ v` of the whole decoded struct, `sizeCache` included. True of the
  pinned server: after decode nothing sizes or marshals it (the log interceptor sizes only KV types,
  `v3rpc/interceptor.go:111-175`, default arm for lease; otelgrpc v0.71's stats handler ignores `InPayload`; a
  follower forwards a new request, `leaseTimeToLive` `v3_server.go:672-`; `state` is already set by the decoder's
  `Reset`/`ProtoReflect` and only re-read). It becomes false the day a `proto.Size`/`Marshal` spec of this type is
  added in `Size.lean`'s "cache writes not modelled" style, or a handler marshals it. The Grant request's `recv` is
  field-wise (the server does marshal the decoded Grant request inside `InternalRaftRequest`, writing its `sizeCache`,
  which no `recv` claims): fine.

### F4 (frames across `Send`, consumers)
Not seen in these handlers' proofs (unary: the reply is built and its cells go into `pbMsg` before return). The
clients (`lessor.Grant/TimeToLive/Leases`) build fresh result structs from field reads.

### Other: reads without permission (the TimeToLive `Keys` elements) — **FALSE, a crash**
`leaseTTLRespMsg` holds `Keys(l) ↦□ ks` but not `ks`'s element cells (nor their bytes). A handler can own them and,
after returning `resp` (and the `send`), keep writing an element from a goroutine it forked: a legal Lean proof
(the forked thread owns `ks ↦* [big]`), while grpc's trusted marshal reads them. Go
(`TestTTLKeysElementRace`: the handler returns `{Header, ID 7, Keys: kbs}` and a goroutine flips `kbs[0]` between a
1 MiB slice and `nil`; the client calls 2000 times):
- `go test -race`: 4 `DATA RACE` reports (`sizeBytesSlice`, `appendBytesSlice` vs the handler's goroutine) (`race.out`);
- without `-race`: **5 of 5 runs** die with `unexpected fault address 0xfff80 / fatal error: fault / SIGSEGV` in
  `runtime.memmove` ← `protowire.AppendBytes` ← `impl.appendBytesSlice` (`codec_gen.go:5562`) ←
  `marshalAppendPointer` ← `proto.MarshalOptions.MarshalAppend` on the server's reply (`norace1..5.out`): a torn
  `[]byte` header (nil pointer, 1 MiB length). Unrecoverable crash of the server process.
No `SetUnknown`, no `unsafe`: plain Go whose triple `Serve`'s axiom plus this registration would admit (the handler's
`send` is provable). The docstring calls it "outside the model"; it is a false claim of the trusted transport for a
reachable program. Lean triple not built (would need a whole `Serve` setup). Fix direction: `send` holds `ks ↦*□ kbs`
and each `kbs[i] ↦*□ _` (read-only elements and bytes), or the frozen `pbMsg`-style model. The Leases reply does not
have this gap (`sl ↦*□ ps` read-only; `LeaseStatus` has only `ID`).

### Sizes, nil, aliasing, misc.
Request `wireLen = 256` ≥ the largest encodings (Grant 22 bytes, TTL 13, Leases 0) with `uf = nil`: true. Replies'
`wireLen` default (no bound; `Serve` needs `grpcRepliesFit`). Nil header excluded (`hdrFull`: `h ≠ null`); a nil
`LeaseStatus` element unsatisfiable (`ID(p) ↦□` needs an allocated `p`); repeated aliases in `ps` are read-only (fine).
`send null ⊢ False` for all six (proved). Grant request `recvOwn` (`ID` owned): the server's write `v3_server.go:439`
is the only write; `TTL` is never written (`grep`). No cross-world law (no pure equation of an opaque function of a
location is added). No duplicate registration.

## Go bugs
None (the crash is user code racing with grpc; F7 needs `SetUnknown`).

## Reproduce
```
cd /shared/tmp/zeldovich-proving-3/grpc/s11l/leasetest
GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -count=1 -run '^TestTTLKeysElementRace$' .        # fatal error: fault
GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -race -count=1 -run '^TestTTLKeysElementRace$' .  # DATA RACE
GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -v -count=1 -run 'Unknown' .                      # F7 (3 FAIL by panic, 1 PASS)
```
