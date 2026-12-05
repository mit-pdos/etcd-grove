# D-W: `v3rpc.pbWatchResponseT_reg` with the restated Watch reply model — send and recv survive (in-depth fresh non-author review, grpc lead 11's s11rw, 2026-12-05)

Decided scope: coordinator-E #81 7442947810 (Q2: Go evidence; Q3: in depth), 7445198853 (C2b's outer/header pins). Reviewed at `grpc-dw/2026-12-05` `44f2cfe730`. F3 fixed (events/key-values/header frozen in protobuf's invariant); F10 excluded at all five levels of the Watch reply. Go tests in `dw-watch-model-review/` (`go.mod.txt`/`go.sum.txt`: rename to run).


Reviewer: helper s11rw of grpc lead 11 (#81). Read-only worktree `/shared/etcd-grove-wt/grpc-l11rvw`, detached at
`origin/grpc-dw/2026-12-05` = `44f2cfe730` ("D-W C2b"). Go evidence against the fork pin `.lake/go-src/etcd` =
`d60ae05955` (= `etc/goose.py`'s etcd rev), grpc-go v1.84.0, protobuf-go v1.36.12, go1.27.3.
Tests: `s11rw/wtest/` (own module; `inject_test.go`, `e2e_test.go`); outputs `inject.out`, `e2e_norace.out`,
`race.out` (whole suite under `-race`: PASS, 0 `DATA RACE`), `vet.out` (clean).

## Verdict

- **send (`watchRespMsg`): SURVIVES.** F10 is excluded at all five levels: each injection is ruled out by one
  conjunct, and each override really happens in Go when that conjunct is dropped (regression tests below). F3 is
  gone: nothing in `send` holds a runtime-written cell (`state`/`sizeCache`) as `↦□` at any level.
- **recv (`watchRespRecv`): SURVIVES.** The new claim holds of a real `WatchResponse` sent by real etcd over real
  gRPC: the decoded events/KVs carry no unknown fields, are fresh and unaliased, and stay stable across further
  receives (under `-race`). The `pbMsg` freeze is a weakening of memory the receiver owns outright. No provable
  sender can put unknown fields into what the receiver decodes.
- No FALSE finding. No bug in the Go code (grpc-go, protobuf-go, etcd) found.

## What the registration claims (read in full, every definition expanded)

`pbWatchResponseT_reg : streamRepModelOf GF WatchResponse.ty = some pbWatchResponseT`, `pbWatchResponseT =
{pbWatchResponse with}` (`InvWatchStream.lean:531`): `tree = watchRespTree`, `send = watchRespMsg`,
`recv = watchRespRecv`, `own = ∃ v, l ↦ v`, `wireLen` the default `grpcMsgMax`. How it is consumed:
- `send` is the precondition (handed back after) of the server's `SendMsg` in `srvRawStreamIs`
  (`InvGrpcStream.lean:538-544`: `{{ srvSendTok γ L ∗ Rep.send l m ∗ Dn L.length m }} … {{ err; Rep.send l m ∗ … }}`).
  It has no size premise; the size is covered by the `grpcRepliesFit` premise of `grpc.start`
  (`notes/reply-size.md`).
- `recv` is the postcondition of the client's `RecvMsg`, through the trusted `grpc.ClientConn.NewStream.wp_proof`
  (`cliStreamIs … Rep.toStreamMsg`). Its sanity check, `RepSat` (proved, `PerTypeWatch.lean:378`), shows that
  `storeInto ty l (tree m)` (the decoder's model) gives `recv l m`.

So the trusted content is "the real decode of the real marshal of a message satisfying `send` at `m` is
`storeInto (tree m)`", plus the claim that `recv`'s resources are true of the object it decodes into.

`watchRespMsg l m` = `l ≠ null` ∗ `Header ↦□ h` ∗ `hdrRoC h hc` ∗ `⌜hc.uf = [] ∧ watchHdrToM hc = m.hdr⌝` ∗
`unknownFields ↦□ slice.nil` ∗ the six scalar fields `↦□` ∗ `Events ↦□ sl ∗ sl ↦*□ ps` ∗ the length ∗
`[∗list] evIs`. Expanded:
- `hdrRoC h c` = `h ≠ null ∗ hdrCells` (the five fields, discarded) `∗ pbMsg ResponseHeader h c.uf ∗ ufWire`;
- `evIs e ev = eventRoC e (evCOf ev)`, where `evCOf ev = ⟨evType ev ∈ {0,1}, some (kvCOf ev.kv),
  ev.prevKv.map kvCOf, []⟩` and `eventRoC` = `e ≠ null ∗ eventSubs` (Type/Kv/PrevKv `↦□`, `optKv` of each) `∗
  pbMsg Event e [] ∗ ufWire`;
- `kvPtrFixed p kv = kvRoC p (kvCOf kv)`, where `kvCOf kv = ⟨…six fields…, []⟩` and `kvRoC` = `p ≠ null ∗ kvCells`
  (the six fields, plus the key's and value's bytes `↦*□`) `∗ pbMsg KeyValue p [] ∗ ufWire`;
  `prevKvIs q pk = optKv q (pk.map kvCOf)` (`q = null` or `kvRoC`);
- `pbMsg T l uf` = `inv pbN (state ↦ ∗ sizeCache ↦ ∗ pbCacheSt …)` ∗ `∃ us, unknownFields ↦□ us ∗ us ↦*□ uf` ∗
  `ufWire`.

`watchRespRecv l m`: `l ≠ null`, the outer fields and the header's five fields **owned** (`hdrOwn`),
`Events ↦ sl ∗ sl ↦*□ ps`, `[∗list] evIs` (the same frozen events, `uf = []`).

## Q1: recv

**Claim by claim, against the real decoder** (protobuf-go `Unmarshal` into a fresh `new(WatchResponse)`; grpc's
codec frees its buffer after decoding, and protobuf copies bytes fields, since AliasBuffer is unset):
- a non-nil header: `send`'s `hdrRoC` gives `h ≠ null`. proto3 emits a non-nil message field even when all its
  fields are zero, so the decoded `Header` is non-nil. Test: `TestBaseRoundTrip` sends an all-zero header and gets
  a non-nil one back.
- `Kv` is non-nil and `PrevKv` is nil exactly when the sender's is (`evCOf`'s `some`, `optKv`). Tested with zero
  `Kv`/`PrevKv`: both decode non-nil.
- empty `bytes` decode as `nil` (`bytesTree`); `Events` decodes as `nil` when empty. Tested.
  `recv` says `sl ↦*□ []`, which holds for any slice.
- an event's/KV's unknown fields are `[]`. The receiver decodes exactly the sender's bytes, and those carry no
  unknown records, because `send` pins every level (Q2). Decoded known fields are never stored as unknown.
- frozen (`↦□`, `pbMsg` with `state`/`sizeCache` in protobuf's invariant): the decoded objects are fresh and the
  receiver owns them in full, and nothing in grpc writes them after `RecvMsg` returns. Giving up ownership to
  `↦□`/an invariant is therefore a weakening. `pbMsg_alloc`'s flag starts `none`, so it makes no claim about the
  decoded `sizeCache` value.

**Go, end to end** (`TestRealEtcdWatchE2E`, `e2e_norace.out`, `race.out`). Setup:
- the real etcd at the pin, embedded, so `-race` also covers its `sendLoop`, `sendFragments`, mvcc's
  `notify`/`newWatcherBatch` and grpc's marshal;
- `MaxRequestBytes` 8 KiB, so batches fragment;
- 4 separate gRPC connections, each with a raw `etcdserverpb` Watch stream (the generated stream's `Recv`, which is
  what the model is about) holding 3 watchers on `k/`: plain, `prev_kv`, and `prev_kv` + `fragment`;
- 4 writers doing puts and deletes on 13 shared keys, plus 10-key txns, so mvcc shares each `Kv` object between
  the watchers' event copies and across streams;
- 3 reader goroutines running `proto.Marshal`/`proto.Size` on the delivered events throughout.

Checks:
- no unknown fields at the outer, header, event, KV or `prev_kv` level;
- header and `Kv` non-nil;
- no event, KV or header pointer delivered twice, within a stream or across streams;
- the byte arrays of all decoded keys and values pairwise disjoint;
- after a second round of traffic (pools and buffers reused), every event from the first round still has the same
  Type/Kv/PrevKv pointers and re-marshals to the same bytes.

Results (`race.out`): 3314 replies (13 fragments), 14640 events (8560 with `prev_kv`), 23200 KVs, 44864 byte
arrays, 7320 events re-checked; PASS, 0 data races. `e2e_norace.out` is similar (4320 replies, 27 fragments).

**The model excludes a sender that would add unknown fields.** The receiver could only see unknown fields if the
sender's bytes carried unknown records. Those bytes are the sender's visible fields plus each level's unknown bytes,
and `send` fixes each level's unknown bytes to the empty list (table in Q2). The fields are read-only for good
(`↦□`, `↦*□`), so no write can add records later. `proto.SetUnknown`/`Merge`/`Reset` on any level need write
permission to `unknownFields`, which `↦□` rules out. `state` holds only the message-info pointer, not data.
WatchResponse/Event/KeyValue/ResponseHeader are proto3 with no extensions. So no provable sender reaches the
receiver with unknown fields, and none can make the decode differ from `storeInto (tree m)`, which has none.

## Q2: send

**F10, injection at each level** (`TestInjectEveryLevel`, `inject.out`: a stand-in handler over real grpc Sends
`base()` with one unknown record added through `ProtoReflect().SetUnknown`; the client decodes):

| level | injected record | client decodes | excluded by |
|---|---|---|---|
| outer | field 2 varint 999 | `watch_id: 999` (sender's 5) | `unknownFields ↦□ slice.nil` |
| outer | field 3 = 1 | `created: true` | same |
| outer | field 4 = 1 | `canceled: true` | same |
| outer | field 11 = an encoded Event | an extra event (`zzz`, DELETE) | same |
| header | field 3 = 777 | `header.revision: 777` | `hc.uf = []` with `hdrRoC`'s `pbMsg ResponseHeader h hc.uf` (`unknownFields ↦□ us ∗ us ↦*□ []`) |
| event | field 1 = 1 | `type: DELETE` (sender's PUT) | `(evCOf ev).uf = []` with `eventRoC`'s `pbMsg Event e []` |
| event | field 2 = encoded `{mod_revision: 12345}` | merged into `Kv`: `mod_revision 12345` | same |
| kv | field 3 = 555 | `kv.mod_revision: 555` | `(kvCOf ev.kv).uf = []` with `kvRoC`'s `pbMsg KeyValue p []` |
| prev_kv | field 3 = 444 | `prev_kv.mod_revision: 444` | `optKv q (some (kvCOf pk))` = `kvRoC` with `uf = []` |

Each row's override happens in Go without the pin, so each row is a regression test of the pin. With the pin,
each sender is inadmissible: its unknown-fields cell holds a non-empty slice, which contradicts the `↦□`
agreement (`slice.nil`, or a slice whose contents are `[]`). The case with no injection, `TestBaseRoundTrip`,
round-trips `proto.Equal` and has no unknown fields at any level.

**F3: gone.** Before D-W, `evIs` and `kvPtrFixed` held the whole struct `↦□` (`origin/lean`, `InvWatchBatch.lean`),
including `sizeCache'`/`state'`, which grpc's marshal writes. Now:
- the events', KVs' and header's runtime cells are in protobuf's invariant (`pbMsg`);
- the outer level's `state`/`sizeCache` are not mentioned at all: not `↦□`, so there is no stale claim.
The transport writes those outer cells, atomically, while the producer may keep them. A program can neither
observe nor race on that: Go code outside `etcdserverpb` cannot name the unexported cells; reading a cached size
needs `pbMsg`/`pbOwned` of the outer level; `pbMsg_alloc` needs full ownership of `unknownFields`, which the sender
gave up as `↦□`; and `pbOwned` needs the visible fields, now `↦□`. The real writes are atomic stores of
`size + 1` of frozen content, so they agree with each other. (A modelling remark, not a defect: `send` does not
hand those cells to the transport.)

The rest of `send`'s sub-objects are also read-only for good, so the F9 class (a torn marshal) is excluded too:
the key and value bytes are `↦*□`, the events slice is `↦*□`, and `CancelReason` is an immutable Go string.

**Invalid UTF-8** in `CancelReason` is admissible under `send` (`m.cancelReason` is any `GoString`). Go:
`TestUTF8CancelReason`. The server's `Send` returns `Internal: string field contains invalid UTF-8` and the client
gets the same status; there is no panic. `SendMsg`'s post allows an error ("delivered or not"), so this is
harmless.

## Q3: size and marshal races

- **Sharing between watchers.** At the pin, `newWatcherBatch` (`watcher_group.go:79-96`) allocates one
  `&mvccpb.Event{Type, Kv, PrevKv}` per (watcher, event): the event objects are per watcher, but the `Kv` (and a
  store-provided `PrevKv`) are shared between watchers and streams. `sendWatch` writes `events[i].PrevKv` into the
  watcher's own copy before `Send` (`watch.go:446-455`; the model's `evPk`, owned until it is frozen into `evIs`).
  `sendFragments` shares one `Header` between fragment replies, which is fine because the header is frozen. All of
  this runs in the e2e test above under `-race`, in-process: 0 races.
- **Concurrent Sends of shared frozen objects**, which a persistent `send` allows (`TestConcurrentSendsSharedFrozenEvents`):
  - 8 connections × 200 replies; every reply's 21 event pointers are the same objects, all pointing to one
    `KeyValue` as `Kv` and `PrevKv`, one event appears twice in a reply, and every other reply is the very same
    `*WatchResponse`;
  - plus 4 goroutines running `proto.Size`/`proto.Marshal` on the same objects throughout.

  Under `-race`: PASS, 0 races. protobuf-go stores `sizeCache` with `atomic.StoreInt32` and `state` with an atomic
  pointer. The decoded objects are distinct even where the sender shared one, and the decoded content equals what
  was sent.
- **Size.** The reply's `wireLen` is the default, and `SendMsg` takes no size premise. A provable handler could
  share one event (or one large KV) many times and push `proto.Size` past `2^48`, which panics in grpc's `make`.
  That is the known reply-size class, already covered by the opaque `grpcRepliesFit` premise of `grpc.start`
  (`notes/reply-size.md`; etcd's own watch replies do not amplify, per that note's review). D-W does not change
  it. The pin of `uf = []` removes the unknown-field amplification route that F10 found for Txn.

## Q4: other checks

- **WireOnly.** `tree`, `send` and `recv` read only the wire fields of `WatchRespM`, never the ghost `src`. Holds.
- **`RepSat`** (proved) is consistent with the new `recv`: `storeInto` gives fresh objects, and `evIs_intro` /
  `kvPtrFixed_intro` freeze them with `uf = slice.nil`.
- **Duplicate event pointers** in one reply are admissible (`evIs` is persistent). Go marshals them twice and
  decodes them into distinct objects (tested), which `recv`'s `[∗list]` of persistent facts accepts.
- **`send` at `nil`** is false (`⌜l ≠ null⌝`), and so are nil events and a nil `Kv`. Those are exactly the shapes
  Go would marshal differently from `tree`.
- **Not tried:** a relaying sender (grpcproxy). The C2b docstring already says the pin must become `ufWire` if one
  is ever served. Also not tried: other gRPC codecs or compressors (the registration is about the default proto
  codec).

## Rule slips

None. No `/dev` path, no shell `&`, no Lean or VM use. Read-only throughout (no commit, no push). The worktree is
removed at the end. The session line is registered in `/shared/etcd-grove-sessions.md` and marked done.
