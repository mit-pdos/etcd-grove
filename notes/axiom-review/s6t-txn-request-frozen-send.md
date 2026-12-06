# S6T: the Txn request model's frozen `send` — survives (fresh non-author review, grpc lead 13's s13r, 2026-12-06)

Branch `grpc-s6t/2026-12-05` at `2b4e22b010` (base `origin/freeze-birth/2026-12-05` at `0c227d1777`; ledger "S6T: the Txn
request model's `send` frozen"; decided coordinator-E #81 7448567953). Go tests in `s6t-txn-request-frozen-send/`
(`go.mod.txt`/`go.sum.txt`: rename to `go.mod`/`go.sum` to run; `GOTOOLCHAIN=go1.27.3 go test -v .`, and
`go test -race -count=3 -run 'Concurrent|EndToEnd|Depth' .`; outputs `test.out`, `race.out`).

Reviewer: s13r, helper of grpc lead 13 (#81), non-author. Read-only worktree `/shared/etcd-grove-wt/grpc-l13r` (detached at
`2b4e22b010`). Go: go1.27.3, protobuf-go v1.36.12, golang/protobuf v1.5.4, grpc-go v1.84.0, etcd fork api at the pin
`d60ae05955c4` (`etc/goose.py`'s etcd `rev`, `examples/go.mod`'s replace). No Lean was run. The texts were judged against
the Go code before the plan (`s12t/S6T-PLAN.md`) was read; it was used afterwards as a checklist only.

## Verdicts

| Item | Text | Verdict |
|---|---|---|
| 1. The new `send` pins every wire field and every level's unknown fields; the moves change no text | `pbTxnRequest.send` (`InvKVConn.lean`), `txnReqFrozenAt` and the content functions (`TxnReqModelBase.lean`), the frozen-view lemmas (`TxnFrozenView.lean`) | **SURVIVES** |
| 2. The F10 regressions and the 10001-deep request are not admitted | same | **SURVIVES** (62/62 injections excluded, each overriding the decode; depth conjunct tight) |
| 3. `wireLen := txnWireLen` bounds `proto.Size` per reference | `txnWireLen` (`cache/v3/InvEtcdTxn.lean`) | **SURVIVES** (minimum slack 138 at the widest fixed part; 169 over 20 000 random DAGs) |
| 4. `recv` true of the server's decode of every admitted message | `txn.txnRequestIs ∗ txnWireOk` | **SURVIVES** |
| 5. The given-back `send` holds after `Invoke` | `grpcInvokerOk`'s post via `pbTxnRequestT_reg` | **SURVIVES** (`-race` clean, 3×800 concurrent Invokes sharing frozen sub-messages) |
| 6. Nothing else claims more | `git diff 0c227d1777..2b4e22b010 -- Proof Spec TrustedCode` | **SURVIVES** |

Nothing false found. No bug found in the Go code (grpc-go, protobuf-go, etcd).

## 1. Texts

The new text (`InvKVConn.lean`, `pbTxnRequest`):

    send inp t := ∃ req, inp ↦ req ∗ txnReqFrozenAt req t ∗
                  ⌜req.unknownFields' = slice.nil ∧ txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝

`ty`, `M`, `tree`, `wireLen := txnWireLen`, `recv` and `recv_persistent` are unchanged; the registration
`axiom pbTxnRequestT_reg` (`PerTypeTxn.lean:1303`) is not in the diff.

Every wire field of every level is pinned:
- **Outer `TxnRequest`**: `inp ↦ req` (the whole struct value); its three wire fields `Compare`/`Success`/`Failure`
  through `req.X' ↦*□ ps` (`txnReqFrozenAt`); its unknown fields by the conjunct `req.unknownFields' = slice.nil`.
  (The content's own `c.uf` is forced `[]` by `txnReqUfNil c` but is not tied to the struct: the struct's field is
  pinned separately, which is what the encoder reads.) `state`/`sizeCache` are not wire fields.
- **`Compare`** (`cmpRoC`, `PbCompare.lean:354`): `cmpCells` pins `Result`, `Target`, `Key`, `RangeEnd`, `TargetUnion`
  `↦□` with the bytes `↦*□` and the oneof member's field (`cmpTUAt`, wrapper `p ≠ null`); `pbMsg Compare l c.uf` pins
  `unknownFields ↦□ us ∗ us ↦*□ c.uf`.
- **`RequestOp`** (`reqOpRoC`, `PbTxnRequest.lean:590`): `Request ↦□ iv`, `reqOpURo iv o` the wrapper (`w ≠ null`) and
  its field `↦□ q` at a frozen member; `pbMsg RequestOp l uf`.
- **Members**: `rangeReqRoC` (all 13 fields, `rangeReqFields`), `putReqRoC` (6), `delRangeReqRoC` (3), each with
  `pbMsg … c.uf`; a nested `txnReqRoC` (its three lists `↦□` slice `↦*□` frozen elements, `pbMsg TxnRequest l uf`).
- **Unknown fields at every level `[]`**: `txnReqUfNil c := ∀ p ∈ txnReqLevels c, p.2 = []`, and `txnReqLevels`
  (`PbTxnRequestWire.lean:722`) lists the outer content's, every `Compare`'s, every `RequestOp`'s and its member's,
  and a nested transaction's levels recursively (`reqOpLevels`). Each frozen level's `pbMsg` carries the same `uf`
  as the content, so every level's cell holds no bytes.
- `txnReqOkM c` (codes in the enumerations, oneof member fits the target, every `RequestOp` has a member, an
  `IgnoreValue` put has no value) and `txnReqToM c = t`.
- Cycles: the content is a finite inductive value and the frozen cells determine it, so no cyclic message satisfies
  the predicate (and the depth conjunct bounds it anyway).

**The moves are verbatim.** `putReqToM`, `rangeReqToM`, `delRangeReqToM` (from `KVRequestCodec.lean`), `txnReqToM`/
`reqOpToM`/`reqOpsToM`, `txnReqOkM`/`reqOpOkM`/`reqOpsOkM`, `txnReqUfNil` (from `TxnReqCodec.lean`) and
`txnReqFrozenAt` with its `Persistent` instance (from `TxnFrozen.lean`) are in `TxnReqModelBase.lean` with identical
text, the same namespace (`Perennial.EtcdGrove`), the same `open`s and the same section variables (the defs outside
any section as before; `txnReqFrozenAt` in a section without `package_sem`, as in `TxnFrozen.lean`). The eight
lemmas moved from `TxnIface.lean` to `TxnFrozenView.lean` are line-for-line identical (`diff` of the removed block
against the new file shows only the header and section boilerplate).

## 2. Not admitted

`TestF10TxnCasesExcluded`: every one of the 11 levels of the sweep's `txnReq()` (outer, its `Compare`, the three
`RequestOp`s and their put/range/delete members, the nested `RequestTxn`, its `Compare`, its `RequestOp` and range),
and at each level **every declared field** (not only the sweep's one pick: 62 injections), set as one unknown record
with another value (a present singular message field: a record of the member changing one of its fields, merged by
the decoder; a nested `TxnRequest`: a list gains an element). Encoded by grpc's default codec, decoded by etcd's
codec. Each **overrides the decode** (the decoded model read as `recv` reads it differs from the sent one) and each
**violates the new `send`**, by conjunct:

| conjunct | injections |
|---|---|
| `req.unknownFields' = slice.nil` (outer) | 3 |
| `txnReqUfNil`, `Compare` level (`cmpRoC`'s `pbMsg Compare l c.uf`) | 18 |
| `txnReqUfNil`, `RequestOp` level (`reqOpRoC`'s `pbMsg`) | 16 |
| `txnReqUfNil`, `RangeRequest` member | 13 |
| `txnReqUfNil`, `PutRequest` member | 6 |
| `txnReqUfNil`, `DeleteRangeRequest` member | 3 |
| `txnReqUfNil`, nested `TxnRequest` level | 3 |

`TestTxnEndToEndExcluded`: the inner compare's unknown `version = 9` arrives as `9` at a real grpc server running
etcd's codec (model `1`); excluded by `txnReqUfNil` (the nested `Compare` level).

`TestTxnSizeAmplifiedExcluded`: the sweep's message (2^20 references to one put whose unknown fields hold a 2^28-byte
record; `txnWireLen` 270 532 608 < 2^32) is excluded by `txnReqUfNil` at the `PutRequest` level. A small replica
(2^10 × 2^16) shows the old bound's falsity directly: `txnWireLen` 264 192, `proto.Size` 67 111 936.

`TestTxnDepthBoundary` (`chain(d)`: nested transactions of `txnModelDepth` exactly `d`): encoding never fails; the
etcd codec and a real grpc server decode depths 2, 3, 9998, 9999, **10000**, and refuse **10001**, 10002, 10003
(`proto: exceeded maximum recursion depth`; grpc `Internal`). The conjunct admits exactly what decodes: protobuf-go
decrements the depth on entering every message (`internal/impl/decode.go:105`, limit 10000 also for golang/protobuf's
`Unmarshal`, `proto/decode.go:69`), and `txnModelDepth` counts every message level (`TxnRequest` 1, a `Compare` level
1, a `RequestOp` with its member 2).

## 3. Size

`txnWireLen` is reimplemented in Go over the Go pointers (each reference counted): `cmpWireLen` = key + range end +
value operand + 256; get/delete `opWireLen` = key + range end + 256; put/putKeep key + value + 256, putIgnVal key +
256 (`putTxnOp`); nested txn its sum + 256.

- `TestFixedPartWorstCase`: each element alone with every scalar at its widest varint (`-1` int64s, `-1` sort enums:
  10 bytes) and 2^28-byte bytes fields (5-byte length varints): slack left range 138, put 217, putIgnVal 223, delete
  230, compare-version 224, compare-value 227, nested txn 482. The fixed part never reaches `wireSlack`.
- `TestRandomFrozenDAGs`: 20 000 random admitted requests (up to 3 nested transaction levels; sub-`Compare`s and
  `RequestOp`s, nested transactions included, reused across the DAG: 15 788 have a shared sub-message; bytes nil,
  empty non-nil, short, 2- and 3-byte lengths; int64 extremes, negative and out-of-range sort enums): `proto.Size
  ≤ txnWireLen` always (minimum slack 169), and the grpc codec's encoding has exactly `proto.Size` bytes.

## 4. `recv`

The decoded copy is read as `txn.txnRequestIs` reads it (`compareIs`: union fits the target, `rangeEndOf` on the
range end; `requestOpIs`: a member of the right kind, `putTxnOp (putOpOf …)` for a put; `rangeRequestIs`/
`deleteRangeRequestIs`: `rangeEndOf`, range end nil or not empty) and compared with `txnReqToM` of the sent content
(range ends as their bytes). Equal for all 20 000 random requests (etcd codec) and for 500 more through a real grpc
server (`TestGrpcEndToEndRandom`). `txnWireOk`'s facts also hold on every decode: every delete's (and range's,
compare's) `RangeEnd` nil or non-empty (an empty non-nil sent range end is omitted and decoded nil, `rangeEndOf` =
`[]` on both sides), deletes far fewer than 2^63. No decoded unknown fields.

## 5. The given-back `send`

grpc v1.84's `codecV2.Marshal` (`encoding/proto/proto.go:43-75`) calls `proto.Size` then
`MarshalOptions{UseCachedSize: true}`; neither writes a wire field, only the `sizeCache`s (atomically,
`internal/impl/encode.go:67,123,128`; a frozen message's are under `pbMsg`'s invariant, the outer one is in the owned
`inp ↦ req'`, existential in the post). `TestConcurrentSharedInvokes`: 16 goroutines × 50 `KV.Txn` calls through real
grpc, each request built from a shared pool of frozen `Compare`s and `RequestOp`s (nested ones included); the server
answers with a hash of the decoded `recv` model, which matches the sent model on every call (so concurrent size-cache
writes on shared sub-messages never corrupt an encoding); after each call the request's model is unchanged and still
admitted (outer unknown fields nil included); after all, every shared message is `proto.Equal` to its snapshot.
`-race`, 3 runs: no race reported.

## 6. Nothing else claims more

`git diff 0c227d1777..2b4e22b010 -- Proof Spec TrustedCode` touches 10 files, all under `Proof/`:
- `InvKVConn.lean`: the `send` text, its docstring, one import;
- `PerTypeTxn.lean`: an import and `pbTxnRequestT_reqSat`'s proof (reads the old view off `txnReqFrozenAt` by
  `txnReqFrozenAt_txnReqAt`); `pbTxnRequestT_reg` unchanged;
- `TxnIface.lean`: lemmas moved out; `pbTxnRequest_send_intro`'s statement unchanged (only `_hd` renamed `hd`, used);
- `TxnIfaceU.lean`: two new theorems (`pbTxnRequest_send_U`, `pbTxnRequest_send_size`), proved, no axiom;
- `KVRequestCodec.lean`, `TxnReqCodec.lean`, `TxnFrozen.lean`: definitions moved out (texts in §1); docstrings;
- `TxnReqModelBase.lean`, `TxnFrozenView.lean`: new, the moved texts;
- `InvGrpcBase.lean`: the `ProtoMsg.wireLen` docstring only.

No `axiom`, `opaque`, `sorry` or other `def` is added or changed; no `Spec/` or `TrustedCode/` file is touched. The only
statement whose meaning moves is the registration's, through `send`: stronger in `grpcInvokerOk`'s pre (claims
less), and in its post the added parts are persistent facts already in the pre plus pure facts about the same content
(item 5's Go evidence covers the one Go fact needed: `Invoke` writes no wire field of the request).

## Not tried

No Lean was run (no counterexample attempt in the logic; nothing suggested one). Server-side limits (grpc's default
4 MiB receive size) are not part of `send`; the test server raises it. grpcproxy and `namespace` (not verified) were
not considered.
