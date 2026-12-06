# S6R: the seven reply models' frozen `send` — survive (fresh non-author review, grpc lead 12's s12rs, 2026-12-05)

Branch `grpc-s6r/2026-12-05` at `d1392c08e3` (trusted edit `99f975f99c`, producer strengthenings D12r/D12kv `eeba2546ac`;
lean base `2ca7c8eb05`; decided coordinator-E #81 7447266530). Go tests in `s6r-reply-frozen-send/` (`go.mod.txt`/`go.sum.txt`:
rename to `go.mod`/`go.sum` to run; `GOTOOLCHAIN=go1.27.3 go test -v .`, and `-race -run 'Concurrent|EndToEnd'`). F10 closed for
the seven replies.

Reviewer: s12rs, helper of grpc lead 12 (#81), non-author. Read-only worktree `/shared/etcd-grove-wt/grpc-l12rs` (detached at
`d1392c08e3`; `origin/grpc-s6r/2026-12-05` was at `b8f6349019`, an ancestor). Go: go1.27.3, protobuf-go v1.36.12, golang/protobuf
v1.5.4, grpc-go v1.84.0, etcd fork api at `d60ae05` (`.lake/go-src/etcd/api`; the pin `a86c6b486` differs from it only in
`server/etcdserver/{api/v3rpc/key.go,txn/range.go,txn/txn.go}`, GitHub compare). No Lean was run. The texts were judged against
the Go code before the ledger entry and the plan were read.

## Verdicts

| Item | Axioms / texts | Verdict |
|---|---|---|
| 1. F10 excluded, per type and level | `pbPutResponseT_reg`, `pbRangeResponseT_reg`, `pbDeleteRangeResponseT_reg`, `pbCompactionResponseT_reg`, `pbTxnResponseT_reg`, `pbLeaseRevokeResponseT_reg`, `pbLeaseKeepAliveResponseT_reg` (their records' new `send`) | **SURVIVES** |
| 2. Admissible bytes harmless (both codecs, every level incl. nested Txn levels) | same | **SURVIVES** |
| 3. `recv` true at the frozen send (`xToM` vs Go fields, Range's owned `Kvs`) | same | **SURVIVES** |
| 4. Txn depth conjunct; sharing vs size | `txnRespSend`'s `txnRespDepth t ≤ pbRecursionLimit`; `wireLen` | **SURVIVES** |
| 5. Nothing claims more | `git diff 2ca7c8eb05 d1392c08e3 -- Proof Spec` | **SURVIVES** |

Nothing false found. No bug found in the Go code (grpc-go, protobuf-go, etcd).

## What was read

- The trusted diff (`99f975f99c`): `putRespSend`, `rangeRespSend`, `delRespSend`, `compactRespSend`, `txnRespSend`
  (`client/v3/InvKVConn.lean`), `leaseRevokeRespSend` (`client/v3/InvLease.lean`), `kaRespSend`
  (`etcdserverpb/LeaseKeepAliveMsg.lean`): each `∃ c, EtcdPb.<x>RoC l c ∗ ⌜<x>ToM c = m ∧ c.header.isSome = true⌝` (Txn:
  `txnRespToM t = m ∧ txnRespOkM t ∧ txnRespDepth t ≤ pbRecursionLimit`; KeepAlive: no header conjunct); the records change only
  `send :=`.
- The `roC`s in full: `putRespRoC`, `rangeRespRoC`, `delRangeRespRoC`, `compactRespRoC`, `leaseRevokeRespRoC`,
  `leaseKeepAliveRespRoC` (each `⌜l ≠ null⌝ ∗ <x>Subs l c ∗ pbMsg T l c.uf ∗ ⌜ufWire <x>Schema c.uf⌝`), the mutual
  `respOpRoC`/`respOpURo`/`txnRespRoC`/`respOpsRoC` (`PbTxnResponse.lean`; every `ResponseOp` and nested `TxnResponse` with its
  own `ufWire respOpSchema`/`txnRespSchema`, the oneof wrapper `w ≠ null` and its member frozen), `hdrRoC` (`ufWire
  respHeaderSchema`), `kvRoC` (`ufWire kvSchema`), `pbMsg` (`unknownFields ↦□ us ∗ us ↦*□ uf`); the content types (`HdrC`,
  `KvC`, `PutRespC`, ..., `TxnRespC`/`RespOpN`) and their cells (every Go field of each struct pinned).
- `UfWire.lean` in full; the ten level schemas in `PbSchemaEtcd.lean`; `respOpDepth`/`txnRespDepth`, `rangeRespDepth`,
  `putRespDepth`, `delRangeRespDepth`, `pbRecursionLimit = 10000`.
- `recv`: `putRespMsg`, `rangeRespRecv` + `rangeRespKvsOwn`, `delRespMsg`, `compactRespMsg`, `txnRespMsg`/`opRespMsg`
  (`txn.rangeResponseIs`, `txn.putResponseIs`), `leaseRevokeRespMsg`, `keepAliveRespMsg`, `hdrFull`, `txn.kvIs`/`kvsIs`; the
  `…ToM` maps (moved; texts compared with the removed ones: identical).
- `ProtoMsg`/`StreamMsg` (`wireLen` default `grpcMsgMax`), `RepSat`, the seven `_reg` axioms and their uses of `send`.
- Go at the pins: `internal/impl/decode.go` (`unmarshalPointer`: `opts.depth--; if < 0` per message level; unknown fields via
  `protowire.ConsumeFieldValue`, which has its own group-depth counter), `encoding/protowire/wire.go` (`ConsumeTag`,
  `DecodeTag`, `consumeFieldValueD`), grpc's `encoding/proto` codecV2, etcd's `v3rpc/codec.go` (golang/protobuf `Marshal`,
  installed with `grpc.CustomCodec`), the generated `rpc.pb.go`/`kv.pb.go`.

## Item 1: F10 excluded

`TestF10InjectionsExcluded`: in representative replies of the seven types (Put with `PrevKv`; Range with two `Kvs`; DeleteRange
with two `PrevKvs`; Compaction; a Txn with all four `ResponseOp` members, a Txn nested two deep, 34 levels; LeaseRevoke;
KeepAlive with and without header), **every declared field of every level** (a superset of the sweep's one record per level) is
injected as an unknown record with the wire type the decoder takes (a scalar changed, bytes changed, a present sub-message
merged with a changed scalar, an absent one made present, a list element added, another oneof member): 229 injections.

- Not one is `ufWire` at its level (mirror of the Lean definition, below); each is a well-formed minimal-tag field
  (`ufWire [] rec` holds), so the conjunct that excludes it is `Routed` of the level's schema, in the level's `roC`: the outer
  level's `ufWire <x>Schema` (`putRespRoC`, `rangeRespRoC`, ...), the header's in `hdrRoC`, each key-value's in `kvRoC`
  (`PrevKv`, `Kvs[i]`, `PrevKvs[i]`), each `ResponseOp`'s in `respOpRoC`, each nested `TxnResponse`'s in `txnRespRoC`, each
  nested Range/Put/DeleteRange's in its `roC` reached through `respOpURo`.
- In Go each one overrides the client's decode (229/229, through etcd's codec and grpc's codecV2): what a field-by-field `send`
  would have admitted.

The schemas themselves (`TestSchemasAreDecoderRouting`): for each of the ten types, every field number 1..max+2 and wire type
0,1,2,3,5, a single record decoded by `proto.Unmarshal`: the decoder takes it iff the Lean schema declares (number, wire type);
the schema's numbers are the descriptor's. So no declared field is missing from a schema (which would admit an F10 record).

## Item 2: admissible bytes are harmless

- **`ufWire` vs the decoder** (`TestUfWireMirrorVsDecoder`): `ufWire` mirrored in Go from `UfWire.lean` (own varint parser:
  ≤ 10 bytes, value < 2^64; minimal top-level tag, number in [1, 2^29); inner tags any varint, number in [1, 2^31); groups with
  the matching end tag, `WVal` index 10001; wire types 0,1,2,3,5), not from protowire. 36418 admitted strings (random
  adversarial fillings at the ten schemas: undeclared numbers above the schema, 19000-19999, 2^29-1, declared numbers with each
  refused wire type; LEN bodies that are encodings of declared records or of a KeyValue; groups holding declared records,
  inner numbers up to 2^31-1, non-minimal inner tags and length prefixes; 10001-deep groups; plus byte mutations): each one,
  decoded as that type, gives no error, sets no known field, and is kept verbatim as the unknown fields. 10002-deep: refused by
  both.
- **At every level, both senders** (`TestAdmissibleHarmless`): the eight representative replies with random admissible bytes at
  every level (incl. every nested Txn level, a 10001-deep group at the innermost), 300 fillings each, encoded by etcd's codec
  and by grpc's codecV2: the client's known fields are exactly the sent ones (the model unchanged) and each level's bytes come
  back at the same level. 4800 round trips.
- **Through grpc** (`TestGrpcEndToEnd`): a real grpc server with etcd's codec (`grpc.CustomCodec`), the client with grpc's
  default codec: 200 calls each of Put, Range, DeleteRange, Compact, Txn, LeaseRevoke and 200 KeepAlive stream replies, random
  frozen replies with admissible bytes at every level: the client decodes the sent model.

## Item 3: `recv` at the frozen send

- The `…ToM` maps against the Go fields: `hdrMOfC` reads `ClusterId, MemberId, Revision, RaftTerm, LeaderId` (`hdrCells`), as
  `hdrFull`; `kvOfC` the six `KeyValue` fields in `txn.kvIs`'s order (`Key` and `Value` contents); `rangeRespToM` `More` and
  `Count` (`rangeRespSubs` pins `More ↦□ c.more`, `Count ↦□ c.count`, `rangeRespRecv` reads them); `putRespToM`'s `PrevKv`
  `none`/`some` matches `putRespMsg`'s `pk = null`/`kvIs`; `delRespToM` `Deleted`, `PrevKvs`; `respOpToM`'s four members match
  `respOpURo`'s wrapper types (`respOpTyR/P/D/T`) and `opRespMsg`'s (nested header by its revision; `txn.rangeResponseIs`/
  `putResponseIs` and `.delete`/`.txn` need the nested header non-nil: `txnRespOkM`); `kaRespToM = (c.id, c.ttl)`, the
  `ID`/`TTL` cells, `keepAliveRespMsg`'s `m.1`/`m.2`. The `ResponseOp` without a member (`.range 0 [] false 0`) is excluded by
  `respOpOkM`.
- `TestRecvAtFrozen`: 3000 random frozen replies per type (random headers incl. a present all-zero header, which is encoded as an
  empty record and decoded present; nil/empty/non-empty keys and values; negative counts; `PrevKv` absent/present; random Txns
  4 deep with all members; shared elements; half with admissible bytes at every level), both senders: the Lean `xToM` maps
  (mirrored as strings) of the decoded message equal the sent one's, and the presences `recv` needs hold in the decode (outer
  header for the six, `txnRespOkM` for Txn).
- Range's owned `Kvs` (`TestRangeKvsFreshAtReceiver`): a sent `Kvs` repeating one pointer (shared persistent cells) decodes to
  a fresh slice of three distinct fresh `KeyValue`s: `rangeRespKvsOwn` is about the receiver's copy, independent of the
  sender's sharing.

## Item 4: Txn depth and size

- `TestTxnDepthBoundary`: chains of `txnRespDepth` 9998..10002 (and 2000 random shapes): the Lean `txnRespDepth` equals the
  decoder's message nesting (each level, header and key-value included, one `unmarshalPointer`). Both encoders succeed at every
  depth (protobuf-go's marshal has no recursion limit); the client's decode succeeds at ≤ 10000 and fails (`proto: exceeded
  maximum recursion depth`) at 10001 and 10002; through grpc, 10000 is received, 10001 gives `Internal: grpc: failed to
  unmarshal`. So the conjunct is tight and load-bearing (without it a sendable reply makes the claimed `recv` false). An
  admissible 10001-deep unknown group at the innermost level of a depth-10000 reply still decodes (the group counter is
  separate).
- Size: none of the seven records sets `wireLen` (`ProtoMsg`/`StreamMsg` default `grpcMsgMax`, no bound); the seven `_reg`
  texts are unchanged and claim no size; `RepSat` and the stream reply rule have no `wireLen` premise. A frozen reply may share
  nested messages (persistent cells; the sweep's precedent too, and the old field-wise `send` allowed it): no claimed bound can
  be falsified by sharing. A cyclic heap cannot satisfy `txnRespRoC l t` (the content is a finite inductive and the cells at a
  location are fixed, so a cycle would need an infinitely deep `t`).
- `TestConcurrentSharedSends` (`-race`, clean): one shared frozen Txn reply (one header, one key-value three times, one
  `ResponseOp` four times, one nested Txn twice) returned by 16 concurrent handlers x 50 and marshaled concurrently by both
  codecs (codecV2's `proto.Size` + `UseCachedSize`; the size cache stores are atomic and agree since the contents are frozen):
  every decode is the same model.

## Item 5: nothing claims more

- `git diff 2ca7c8eb05 d1392c08e3 -- Proof Spec`: the seven records change only `send`; `recv`, `recvOwn`, `M`, `tree`,
  `blank`, `own`, `wireLen` unchanged (no `-`/`+` line on them); `putRespMsg`, `rangeRespRecv`, `rangeRespKvsOwn`,
  `delRespMsg`, `compactRespMsg`, `txnRespMsg`/`opRespMsg`, `leaseRevokeRespMsg`, `keepAliveRespMsg`, `hdrFull`, `txn.kvIs`
  untouched; the `…ToM`/`…OkM` maps moved with identical texts; no `axiom`/`sorry`/`opaque` added; `etc/tcb-baseline.txt`, the
  collections, `TrustedCode/`, `models/`, `Code/` unchanged.
- The seven `_reg` axioms' texts: unchanged. Reach (`reach4.py`) of the seven new `send`s and records: each reaches only its own
  `_reg`; `send` enters grpc's statements only as what a handler provides (`Rep.send resp m' ∗ Φ m'`, consumed and given back by
  `RepSat`): a stronger `send` claims less.
- D12r/D12kv: the posts of proved specs (`EtcdServer.Put.spec`, `EtcdServer.DeleteRange.spec`, `txn.Txn.specRead`) and the
  definitions `leaseRevokedResp`, `rangeReadOk`, `txnReadOk`, `txnAppliedOk`, `rangeReadOkM`, `txnReadOkM`,
  `v3rpc.leaseRevokeAns`/`leaseRevokeOut`, `v3rpc.putApplied`/`putAppliedOk`/`deleteApplied`/`deleteAppliedOk`/`rangeAnsOkM`/
  `txnReadAnsM`/`txnReadAns`/`txnAppliedAns` gain a conjunct (`txn.putRespRt`, `delRangeRespRt`, `txnRespRt`, `rangeRespRt`,
  `pbMsg … LeaseRevokeResponse resp []`). `reach4.py` over these sixteen: no axiom reaches them (the one textual hit, in
  `etcdserver/Results.lean`, is a doc comment). The `txn.*Rt` definitions they name are unchanged (they existed at the base, in
  `txn/TxnReplyRt.lean`, and reach the R-W axioms through `apply.dispatchAnswer` as before). `ReplySend.lean`: new
  proof-internal lemmas only.

## Not tried / limits

- A DAG reply whose unfolded encoding exceeds grpc's 4 GiB / protobuf's int32 size cache (sharing makes it cheap in memory):
  not run (no size is claimed for these replies; the producers build trees).
- No Lean was run; item 5 is textual (diff, reach tool), as the brief asks.
- `TestTxnSizeAmplifiedByUnknownFields`, `TestTxnEndToEnd` (request side): not counted, not rerun.
