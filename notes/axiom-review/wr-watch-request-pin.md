# Review: the Watch request model's `send` pins unknown fields nil (F10, `v3rpc.pbWatchRequestT_reg`)

Fresh non-author review (helper s12r of grpc lead 12, #81; 2026-12-05) of branch `grpc-wr/2026-12-05`, head
`2c9e8a19b5` (2 commits on lean `5e9bb6e2d5`: ledger `9389ad38ae`, change `2c9e8a19b5`). Scope set by coordinator-E's
OK (#81 7446942333): short, with Go evidence. Go test: `notes/axiom-review/wr-watch-request-pin/` (`wr_test.go`, its
`go.mod`/`go.sum` the F10 sweep's: etcd's `api/v3` at the fork's pin of `examples/go.mod`, `d60ae05955c4`, grpc v1.84.0,
protobuf-go v1.36.12, golang/protobuf v1.5.4; go1.27.3 via `GOTOOLCHAIN`; run `go test -race -v`, output `test.out`).
Codecs as in the sweep: the client's is grpc's default (`encoding.GetCodecV2("proto")`, protobuf-go v2), the server's
etcd's `v3rpc/codec.go` (golang/protobuf `proto.Unmarshal`), verbatim minus metrics.

**Verdict: SURVIVES (all four items). Nothing false found.**

## 1. F10 excluded — SURVIVES

The new `watchReqSend` holds `WatchRequest.unknownFields ↦□ slice.nil` in every case (`.other` included), and the
member's `unknownFields ↦□ slice.nil` at create (`createReqSend`), cancel and progress. `SetUnknown` (the only way to
put bytes there; untranslated) writes exactly that Go field, so a message carrying an injected record at any of the four
levels has a non-nil `unknownFields` cell at that level and no sender holds `send` of it.

`TestF10Excluded`, 13 injections: the sweep's records (a declared field of the level) plus targeted ones — outer of a
create gaining `cancel_request{watch_id:7}` (the create-becomes-cancel case) or a second `create_request`; outer of a
cancel, a progress and an `other` gaining a create or cancel member; create's `key`, `start_revision`, `filters`,
`prev_kv`, `watch_id`; cancel's `watch_id`; and, at the two levels with nothing to override (progress member, `other`'s
outer), a 1 MiB record of an undeclared field. Each: the base message (no injection) satisfies every pin and decodes
to `m`; after the injection the pin at that level is violated (checked by reading the Go field `unknownFields`); and
the injected message, sent anyway, is the F10 defect (decoded unlike `m`, or, for the undeclared 1 MiB records,
decoded with unknown fields `watchReqTree` does not have and `proto.Size` 1048585 > `wireLen` 256).

Every admitted message decodes to `recv`'s claim (`TestAdmittedDecodesToModel`, 200 000 random models): all four cases;
keys and range ends of 0..300 random bytes (empty: nil or non-nil empty, both admitted by `ks ↦*□ []`); start revision
and watch ids including 0, -1, `MinInt64`, `MaxInt64`; 0..20 filters of any `int32` (0, 1, `MinInt32`, `MaxInt32`,
random: open enum, kept); the three booleans. Checked on the server's decode: the oneof case, create's key / range end /
start rev / progress notify / filters / prev kv / watch id / fragment, cancel's watch id, progress present, `other`'s
`RequestUnion == nil`; and, for the store `watchReqTree`, no unknown fields at any level and empty slices decoded `nil`.

Also checked (old text, unchanged): a typed-nil oneof wrapper (`(*WatchRequest_CreateRequest)(nil)`) encodes to 0 bytes
and decodes as `other`; `oneofCreate u cr` excludes it (`structFieldRef W "CreateRequest" null = null +ₗ 0`, and
`null ↦□ _` is false). A wrapper of a nil member is excluded by `cr ≠ null` (stage A, W1).

## 2. The size bound — SURVIVES

`watchReqWireLen m` (create: `len key + len rangeEnd + 10·len filters + 256`; else 256) bounds `proto.Size` of every
admitted message. Analytically: a create's overhead beyond the key and range end bytes and 10 bytes per filter (an
`int32` enum is at most a 10-byte varint) is at most the outer tag and length (1 + 10), and in the member the tags
and length prefixes of key, range end and packed filters (3 · 11) and the five scalars (2 · 11 for the `int64`s,
3 · 2 for the booleans): 72 < 256, for every length. A cancel is at most 13 bytes, a progress 2, an `other` 0. Nothing can be shared to amplify (no repeated
message field). Measured (`TestSizeExtremes`, all decoded = `m`, `len(Marshal) = proto.Size`):

| message | `proto.Size` | `wireLen` | slack |
|---|---:|---:|---:|
| create, every scalar extreme / true, empty key | 30 | 256 | 226 |
| create, 1 filter `MinInt32` (or -1) | 42 | 266 | 224 |
| create, 2^20 filters `MinInt32` | 10 485 798 | 10 486 016 | 218 |
| create, key and range end 2^24 each, 2^16 filters | 34 209 839 | 34 210 048 | 209 |
| create, key 2^28 | 268 435 496 | 268 435 712 | 216 |
| cancel `MinInt64` (or -1) | 13 | 256 | 243 |
| progress / other | 2 / 0 | 256 | 254 / 256 |

Random run: minimum slack 217 over 200 000 messages.

## 3. The rest of the registration — SURVIVES

- **Persistence across grpc's marshal.** Neither grpc-go nor protobuf-go writes a sent message's `unknownFields`
  (Marshal reads it; it writes only the atomic `sizeCache` and the `MessageState`'s atomic message-info pointer, neither
  pinned by `send`). `TestGrpcSendKeepsPins` under `-race`: a real grpc server with etcd's codec
  (`grpc.CustomCodec`, as `v3rpc/grpc.go:46`) and its Watch service; 64 admitted messages shared read-only by 8 client
  streams `Send`ing them concurrently while another goroutine reads every pinned cell and field in a loop: no race
  reported, the pins hold during and after, the server decodes each to its `m`.
- **`[]` provable, no relaying path.** Go senders of `WatchRequest` in the source (fork `d60ae05`, non-test, non-pb):
  only `client/v3/watch.go` — `watchRequest.toPB` (:1081, fresh create literal), `progressRequest.toPB` (:1096, fresh
  progress literal) and `run`'s two cancel literals (:664, :707); every `wc.Send` (:584, :589, :617, :671, :687, :714)
  sends one of these. The relaying paths (`server/proxy/grpcproxy/watch.go`, `adapter/watch_client_adapter.go`) are
  not translated (no `Code/…/proxy`); the server side (`v3rpc/watch.go`) only receives. In Lean, only R1
  (`pbWatchRequest_send_intro`, from `watchReqLit`, which carries `unknownFields' = slice.nil` at both levels) unfolds
  `watchReqSend`/`createReqSend`; `PerTypeWatch.lean:432` reads only `⌜l ≠ null⌝`. One note, not a defect: `toPB`'s
  `Filters` is the `watchRequest`'s own slice, not a fresh copy (R1's `cv.Filters' ↦*{df}` at any fraction covers it).
- `recv`, `tree`, `wireLen`, `own` unchanged; the ghost fields `sr`, `bound` of `CreateReqM` are in neither `send` nor
  `recv`, so they do not matter.

## 4. Claim-more — SURVIVES

`git diff 5e9bb6e2d5 -- Proof Spec`: `watchReqSend`, `createReqSend` (stronger: one conjunct per level), their
docstrings, R1's proof (`WatchIface.lean`, statement unchanged), and the docstrings of `ProtoMsg.wireLen`
(`InvGrpcBase.lean`) and `StreamMsg.wireLen` (`InvGrpcStream.lean`); outside `Proof`, only `notes/audit.md` and the
ledger. No `Spec/` change, no new axiom, statement or premise. `send` is a sender's pre (the stream `Send`), so the
registration claims less. Through the dist axioms' address fact the send appears on both sides (`New_user_dist`'s post,
the others' pre); the fact's only producer now gives the true one (C of the new `send`, which real grpc meets; that of
the old `send` was false by F10), which is coordinator-E's shared argument; not re-examined beyond that.
