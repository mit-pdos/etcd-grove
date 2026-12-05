# (b): the three lease reply models with the frozen `send` — survive (fresh non-author review, grpc lead 11's s11rb, 2026-12-05)

Branch `grpc-lu/2026-12-05` (trusted edit `b5698e8773`, decided coordinator-E #81 7443754981 (b), 7444666161). Go tests in `lease-reply-frozen-send/` (`go.mod.txt`/`go.sum.txt`: rename to run). F10 closed for the three lease replies; F9 subsumed.


Reviewer: s11rb, helper of grpc lead 11 (#81). Read-only worktree `/shared/etcd-grove-wt/grpc-l11rvb` at
`origin/grpc-lu/2026-12-05` = `31c830faa9` (trusted edit `b5698e8773`, ledger entry "2026-12-05 — (b)"). Go:
go1.27.3, protobuf-go v1.36.12, grpc-go v1.84.0, etcd fork pin `d60ae05` (`.lake/go-src/etcd`, = `etc/goose.py`'s pin).
No Lean was run.

## Verdicts

| Axiom | Verdict |
|---|---|
| `pbLeaseGrantResponseT_reg` (`send := leaseGrantRespSend`) | **SURVIVES** |
| `pbLeaseTimeToLiveResponseT_reg` (`send := leaseTTLRespSend`, `recv` with `m.keys`, `LeaseTTLRespM.keys`, `leaseTTLRespTree`) | **SURVIVES** |
| `pbLeaseLeasesResponseT_reg` (`send := leaseLeasesRespSend`) | **SURVIVES** |

Nothing false found. One observation (O1, below), not a defect of these axioms.

## What was read

- `InvLease.lean` / `InvLeaseRead.lean` (the diff of `b5698e8773`): `lease*RespSend l m := ∃ c, EtcdPb.lease*RespRoC l c ∗
  ⌜lease*RespToM c = m ∧ c.header.isSome⌝`; `leaseTTLRespMsg` (recv) with `[∗list] s;k ∈ ss;m.keys, s ↦*□ k`;
  `leaseTTLRespTree` writing the keys.
- The `roC`s in full: `leaseGrantRespRoC`, `leaseTTLRespRoC`, `leaseLeasesRespRoC` (each `⌜l ≠ null⌝ ∗ <level>Subs ∗
  pbMsg <T> l c.uf ∗ ⌜ufWire <level schema> c.uf⌝`), `optHdr` → `hdrRoC` (`ufWire respHeaderSchema`), `leaseStatusRoC`
  (`ufWire leaseStatusSchema`), `keysFz` (`[∗list] s;k ∈ ss;ks, s ↦*□ k`) with `Keys ↦□ ks ∗ ks ↦*□ ss` in
  `leaseTTLRespSubs`.
- `UfWire.lean` in full (`ufWire`, `Routed`, `TagOk`, `WVal`/`WFields`); the five schemas in `PbSchemaEtcd.lean`, checked
  against `api/etcdserverpb/rpc.proto` at the pin (ResponseHeader 1–5 varint; Grant 1 msg, 2–3 int64, 4 string; TTL
  1 msg, 2–4 int64, 5 repeated bytes; Leases 1 msg, 2 repeated msg; LeaseStatus 1 int64): all match.
- protobuf-go v1.36.12 `internal/impl/decode.go:160-230` (a field's coder returning `errUnknown` → `ConsumeFieldValue`,
  bytes appended to the level's unknown fields, nothing written to a known field) and the coders: `consumeInt64`
  (VARINT only), `consumeMessageInfo` / `consumeMessageSliceInfo` (LEN only), `consumeBytesSlice` (LEN only, copies
  each element: `append(emptyBuf[:], v...)`), `consumeStringValidateUTF8` (LEN only).
- How the transport uses the model: `ProtoMsg` (`InvGrpcBase.lean`), `RepSat`, the codec bridge (`InvGrpcCodec.lean`,
  `T.send ⊢ ∃ h c, pbHeld …`), `srvFrameOkAt` (`protoEncodes ent.wp.ty (ent.wp.tree m) bs`, opaque, no law).
- etcd at the pin: `v3rpc/lease.go` (handlers, `hdr.fill`), `v3_server.go` `leaseTimeToLive` (leader: `le.Keys()`
  copied into fresh `[]byte`s; follower: `leasehttp.TimeToLiveHTTP`, `proto.Unmarshal` of the leader's
  `LeaseInternalResponse`), `leasehttp/http.go` (leader side `Header: &pb.ResponseHeader{}`), client `lease.go`
  `TimeToLive` (passes `resp.Keys` through).

## Q1. F10 closed?

**Yes, at every level.** `ufWire s uf` makes every top-level record of a level's unknown bytes `Routed s`: its number
undeclared at the level, or declared with a wire type the level does not take. protobuf-go routes exactly such records
to the unknown fields and never writes a known field from them (the `errUnknown` branch). The decoder of the receiver
uses the same schema as the sender's level, so no record in a sender's `ufWire` bytes reaches a declared field at the
client: not at the outer level, not inside the header's LEN record (`hdrRoC`'s `ufWire respHeaderSchema`), not inside a
`LeaseStatus` (`leaseStatusRoC`'s `ufWire leaseStatusSchema`). A LEN record of a declared message number (the header
merge, an extra `LeaseStatus`, an extra key) is itself excluded (`(1,[2])`, `(2,[2])`, `(5,[2])` declared).

Go (`uftest/`, outputs `uf.out`):
- s11l's injections rerun, all still override the decode in Go: Grant `ID 7→0, TTL 10→99, Revision 5→1`; TTL `ID 7→8`;
  Leases `[1]→[1 1]`. New `LeaseStatus`-level one: `LeaseStatus{ID 1}` with unknown `ID=2` → client `ID=2`
  (`TestLeaseStatusUnknownOverridesRecv`).
- `TestInjectionsNotUfWire`: a Go mirror of `ufWire`'s top-level conditions (minimal tag, number in `[1, 2^29)`,
  `Routed`, value consumable) rejects every one of them (7 cases, including the header merge and an extra key):
  `ufWire-admissible=false`. So none is a `send` the new model admits.
- `TestAdmissibleUnknownsKeepModel`: admissible bytes at every level at once (153–249 bytes per level: every declared
  number with every refused wire type among VARINT/I64/LEN/SGROUP/I32, the next undeclared number with all of them, LEN
  payloads that would parse as `ID=1`, groups holding records of declared numbers, a 50-deep group): the client's
  decoded known fields are exactly the model's (Grant `ID 7 TTL 10 Error "e"`; TTL `ID 7 TTL 10 GrantedTTL 11`, keys
  `["a" "" "bb" "\xff\xfe"]` in order; Leases `[1 9]`; the header's five fields), and every level's unknown bytes come
  back verbatim at the same level.
- `TestDeclaredWrongWireTypeKeptUnknown`: a declared number with a wrong wire type is **kept unknown, no error**:
  `ID` with I64/LEN/SGROUP/I32, `keys` with VARINT, `header` with VARINT, `leases` with VARINT, `LeaseStatus.ID` with
  LEN, Grant `error` with VARINT (each: `err=<nil>`, known field untouched, bytes in the unknown fields).
- Malformed bytes (`0x80`): not `ufWire`; even so an error at the client, not a panic (`TestMalformedUnknownIsAnError`).

## Q2. F9 still excluded

`TestTTLKeysElementRace` (s11l's) still races in Go (`race.out`: `-race` reports the handler goroutine's `kbs[0] = …`
against protobuf-go's `sizeBytesSlice`/`appendBytesSlice` in grpc's marshal). It is unprovable under the new `send`:
`leaseTTLRespSend` requires `leaseTTLRespSubs`, i.e. `Keys ↦□ ks ∗ ks ↦*□ ss ∗ keysFz ss c.keys`, persistent. The
handler's write `kbs[0] = nil` needs the full `ks ↦*` of that cell, which cannot coexist with `↦*□` (a discarded
fraction plus a full one is invalid); a write to an element's bytes is excluded the same way by `keysFz`'s
`s ↦*□ k`. The `send` is persistent and kept by the handler, so nothing in the handler's obligation returns the cells.
(Also s11l's F1, the handler keeping `sizeCache`/`state`: now excluded at every level by `pbMsg` in the `roC`s.)

## Q3. TimeToLive `recv`'s keys = `m.keys`: true

Source: the client decodes each key by copy (`consumeBytesSlice`), in wire order; protobuf-go writes every element of
`Keys` (an empty one as an empty record) in order; the sender's `c.keys` are frozen (`keysFz`) so the bytes marshaled
are `c.keys`, and `leaseTTLRespToM c = m` gives `m.keys = c.keys`. A non-`Routed` record that could add a key (field 5
LEN) is excluded by `ufWire` (Q1).

Go over real etcd (`etcdttl/`, `ttl.out`): a 3-member embedded cluster at the pin; a lease with 203 keys (200 short
ones, `"\x00\xff\x80"`, a 1500-byte key, `"é"`) and a keyless lease. For the **leader** and for a **follower** (the
leader's reply relayed through `leasehttp`, decoded with `proto.Unmarshal`, header filled by the follower):
- raw `LeaseTimeToLive` with `Keys: true`, through a codec recording the reply's bytes: the decoded `resp.Keys` equal
  the wire's field-5 records **in order** (203 each), and as a multiset the keys put with the lease; no unknown
  fields at the outer or header level; the follower's header carries its own `MemberId` and the leader's `LeaderId`;
- `Keys: false`: `Keys` nil; keyless lease with `Keys: true`: `Keys` nil; unknown lease: the handler's own reply
  (`TTL -1`, header filled), on both members;
- `clientv3.TimeToLive` (the verified client) with `WithAttachedKeys()`: 203 keys = the lease's; without: 0.
The two members returned the keys in different orders (`le.Keys()` iterates a map): the model's keys are the reply's,
per reply; no spec claims an order (`etcdLeaseTTLSpecV` claims nothing of keys).

## Q4. Other cases

- **nil header**: `send` requires `c.header.isSome`; a present header (even empty) is marshaled as `0a 00` and decoded
  non-nil (`TestTTLNilEmptyKeys`, and the follower's relayed `Header: &pb.ResponseHeader{}`), as `recv`'s `hdrFull`
  (`h ≠ null`) claims. etcd's `hdr.fill` panics on a nil header anyway, before the reply is returned.
- **nil / empty keys** (`TestTTLNilEmptyKeys`): sender `nil` or `{}` → decoded `nil`; `{nil}` → `[""]`;
  `{{}, nil, "a"}` → `["" "" "a"]`: the length and every element's bytes are kept; `recv`'s `s ↦*□ []` claims nothing
  of an empty element's pointer.
- **Grant `Error` not UTF-8**: the `send` does not require `utf8Valid c.error`; the server's marshal then fails and the
  client gets `Internal: grpc: error while marshaling: string field contains invalid UTF-8` (`TestGrantErrorNotUTF8`):
  an error that is no handler's description (`handlerDescs`), never a reply; the failure is modelled by #37's
  `PbLeaseGrantResponseMarshalFailOk`. No `recv` claim is made for it.
- **Size**: a reply above the client's receive limit is `ResourceExhausted` at the client (`TestTTLOversized`, 5 MiB
  vs raw grpc's 4 MiB); `wireLen` stays the default `grpcMsgMax` for replies. Error path only.
- **Cross-world check** (the skill's lesson): the new `send`/`recv` are not entailments from bare persistent cells to an
  equation of an opaque function; nothing to attack there.

### O1 (observation, not a defect of these axioms)
`tree` writes no unknown fields (the hidden cells zero), while the real decoded reply keeps the sender's `ufWire`
bytes at each level, and `tree` writes `nil` for an empty key where protobuf-go writes `[]byte{}`. Not observable
through the model: the client only gets `recv` (named fields `↦□`, `s ↦*□ k`), which pins neither the hidden cells nor
an empty slice's pointer, and `protoEncodes` (the only other reader of `tree`, in `srvFrameOkAt`) is opaque with no
law. It would matter if a future law of `protoEncodes`, or a `recvOwn` handing the hidden cells to the client, were
added: then the tree should carry `c.uf` (or the law be stated up to unknown fields).

## Files

- `/shared/tmp/zeldovich-proving-3/grpc/s11rb/uftest/` (`ufwire_test.go`, `edge_test.go`, `s11l_test.go` = s11l's
  tests; `uf.out`, `edge.out`, `race.out`, `vet.out`):
  `GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -count=1 -v -run '^TestX$' .` per test (the three s11l injection tests
  panic by design).
- `/shared/tmp/zeldovich-proving-3/grpc/s11rb/etcdttl/` (`ttl_test.go`, go.mod replacing etcd's modules by the pin;
  `ttl.out`): `go test -count=1 -v -run TestTimeToLiveKeys .` (PASS, 2.9 s; the `mux: server closed` lines are the
  embedded members' shutdown).
