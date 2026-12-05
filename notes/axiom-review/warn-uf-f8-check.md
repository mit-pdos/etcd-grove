# `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` after F8's fix: survives, one concern (stack depth) (s10i, grpc lead 10, 2026-12-05)

Non-author review (`axiom` skill) of the two trust-boundary axioms at `grpc-f7/2026-12-05` head `f201a17ed8`. Read-only:
no Lean run, nothing committed in the worktree; Go tests in `notes/axiom-review/warn-uf-f8-check/` (s10g's
module, etcd's `api`/`server`/`pkg`/`client` replaced by `.lake/go-src/etcd` at the pin `d60ae0595`, protobuf-go
v1.36.12, `GOTOOLCHAIN=go1.27.3`), outputs `out-<Test>.txt`. The earlier records (F1, F5, F7, F8; `warn-fix-review.md`,
`warn-uf-final-check.md`) were used only to avoid repeating attacks.

## The axioms (unfolded)

`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOf{Expensive,Failed}Request.lean`:

```
pre:  isPkgInit txn ∗ zapLoggerOk lg ∗
      (∃ sp p, ⌜req = *InternalRaftStringer sp ∧ p ≠ null⌝ ∗ sp ↦ mk p ∗
         ∃ rq, apply.internalRaftRequestIs p rq ∗ apply.irrUfIs p rq) ∗
      P ∗ (⌜resp = nil⌝ ∨ ∃ T l, ⌜resp = *T l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P))
post: P
```

- `internalRaftRequestIs p rq` (`apply/InvRequest.lean:471`): every top-level field `↦□`, each present request its
  `*Is` view (`optReqIs _ none = ⌜l = null⌝`, `presentIs l b = ⌜l ≠ null ↔ b⌝`); the transaction `txnRequestIsW`
  (`txn/Requests.lean:413`): `comparesIs` (every `Compare` non-nil, `TargetUnion`'s wrapper non-nil, its type pinned by
  `compareUnionAt`), `requestOpsIsW` (every `RequestOp` non-nil, its oneof one of the four wrapper types, the payload
  non-nil, a nested transaction recursively).
- `irrUfIs p rq := ∃ c, EtcdPb.irrUfRo p c ∗ ⌜irrUfValid c ∧ irrOfC c = rq⌝` (`:533`). `irrUfRo`
  (`etcdserverpb/PbIrrUf.lean:198`): the request's own `unknownFields ↦□ us ∗ us ↦*□ c.uf` (`pbUfRo`) and, through each
  of the 32 pointer fields, `optUfRo` (none: `⌜q = null⌝`, F8's fix; some: the level's tree): `txnReqUfRo` (own,
  each `Compare` by `[∗list] q;c ∈ ps;cs`, each `RequestOp` by `reqOpsUfRo`, the oneof by `reqOpUUfRo` (none:
  `⌜iv = nil⌝`; some: the wrapper type pinned, the member's tree)), `leaseCheckpointReqUfRo` (each checkpoint),
  `authUserAddReqUfRo` (options), `grantPermReqUfRo` (perm), `memberAttrSetReqUfRo` (attributes).
- `irrUfValid c` (`PbInternalRaftRequestWire.lean:1207`): `ufWire irrSchema c.uf` and `lvOk (levels x)` of each present
  field; the levels of a transaction are `txnReqLevels` (own, each compare, each op's `reqOpLevels`, recursively), of
  the four nested requests their own plus the nested message's (`*ReqLevels`). `ufWire` (`proto/UfWire.lean`):
  minimal outer tags, number `1..2^29-1`, routed (undeclared or wrong wire type); `WVal 10001`: wire types 0,1,2,3,5;
  `IsVarint` (≤ 10 bytes, value < 2^64); `LEN` exact; groups closed by the same number (`TagOk false num 4`), inner tags
  verbatim with number `1..2^31-1`, nested ≤ 10001.
- `txn.sizeOk resp P := □ {{ isPkgInit proto ∗ P }} proto.Size #resp {{ n, RET #n; P }}`; `zapLoggerOk lg`: `lg ≠ null`
  and the fields of `zap.NewNop()`'s logger (`nopCore`, not development, no caller, default hooks).

Go at the pin: `server/etcdserver/txn/util.go:29-107`, `api/etcdserverpb/raft_internal_stringer.go:30-187`, the generated
`String()`s (`protoimpl.X.MessageStringOf`: prototext `Format`, `EmitUnknown`, `allowInvalidUTF8`, errors dropped),
`encoding/prototext/encode.go:301-340` (`marshalUnknown`), `encoding/protowire/wire.go` (`ConsumeTag`/`ConsumeVarint`/
`ConsumeGroup`/`consumeFieldValueD`), golang/protobuf v1.5.4 `CompactTextString` (the two legacy loggable structs).

## Verdict

**Survives** every attack below, with every premise met. **One concern** (not a refutation under the repository's
standing reading, but every premise is met and Go dies): a request whose transaction nesting is not bounded makes
`InternalRaftStringer.String()` overflow the goroutine stack (`fatal error: stack overflow`); the pre bounds no depth
(`irrUfValid` has `lvOk` only, not the decoder's `irrWTxn.marshals`, `txnReqDepth + 1 ≤ pbRecursionLimit`). Measured
below; cheap hardening proposed. The recorded "Known not covered" items (race-class reads of fields no conjunct
permits; the `state`/legacy-cache stores) stay as recorded: neither enabled a panic with every premise met here.

## Attacks

1. **F8's class: `c` (or `rq`) hiding a level present in memory.** Every level `String()` formats with prototext is
   reached in `irrUfRo` through the same pointer cell that `internalRaftRequestIs` names, and that cell is `↦□` in both
   (agreement), so `c`'s shape is memory's: an absent level pins `q = null` / `iv = nil`; a present one gives
   `pbUfRo T q _`, a points-to at `q`'s `unknownFields`, which no real `nil` has; lists through `s ↦*□ ps` with
   `[∗list]`-2 (lengths equal); the `RequestOp` oneof by its wrapper's type (`reqOpUUfRo`), matching `requestOpIsW`'s.
   Checked against the Go struct (`raft_internal.pb.go`): `Header` and the 31 request fields, exactly
   `internalRaftRequestIs`'s and `irrUfRo`'s. Every message-typed field reachable from them (rpc.proto, authpb,
   membershippb at the pin): `TxnRequest.{compare,success,failure}`, `RequestOp.request` (4 members), `Compare`
   (oneof of scalars), `LeaseCheckpointRequest.checkpoints`, `AuthUserAddRequest.options`,
   `AuthRoleGrantPermissionRequest.perm`, `ClusterMemberAttrSetRequest.member_attributes`: all in `irrUfRo` with
   pinned presence. No maps, extensions or `Any`. No gap found. The reverse disagreement (`c` says present, memory nil)
   is impossible in a real program (it needs a points-to at a field of `nil`).
2. **The model `rq` vs memory.** `requestOpIsW` has no case for an empty oneof (excluded; Go would not panic anyway),
   none for a typed-nil wrapper (its payload cell `w.RequestX ↦□ r` cannot exist at `w = nil`), `rangeRequestIs`/
   `putRequestIs`/`deleteRangeRequestIs`/`txnRequestIsW` give `r ≠ null`, `compareIs` the wrapper non-nil. So the
   three nil dereferences of F5 (`:122`, `:149`, `:172`) stay closed. `headerIs` or `nil` (`"<nil>"`).
3. **Cycles and aliasing between levels.** A cyclic transaction (a `RequestOp` whose `RequestTxn` is an ancestor)
   cannot meet `requestOpsIsW`/`txnReqUfRo`: both are structural over a finite model, and the `↦□` agreement forces the
   model to contain itself. Shared (DAG) sub-messages are allowed; they only repeat output (exponential time at worst:
   non-termination is not a counterexample). `resp` aliasing the request (`resp = p`): `Size` runs before `String()`,
   sequentially; its `sizeCache`/`state` stores are not read by the stringer. Test `TestI1` (an op aliased twice and
   into `Failure`, `resp = r`): ok.
4. **`ufWire` ⊆ what `marshalUnknown` accepts, at every level and with the extremes.** Re-derived from the source:
   `ConsumeVarint` rejects a 10th byte > 1, `IsVarint` asks `value < 2^64` (the same); `ConsumeTag` rejects number 0 and
   `> MaxInt32`, `TagOk` asks `1..2^31-1`; `ConsumeGroup` strips trailing bytes with zero low 7 bits then
   `SizeTag(num)`, right for every `IsVarint` end tag of value `num*8+4` (its minimal last byte is non-zero in the low 7
   bits); depth: `consumeFieldValueD` from 10000 accepts 10001 nested groups, `WVal 10001` allows at most 10001, and
   `marshalUnknown` restarts the count per level (more lenient). `TestI1EdgeUfEveryLevel`: unknown bytes with a 10-byte
   varint `2^64-1`, fixed64, fixed32, a `LEN` with a 10-byte length prefix and invalid UTF-8, a group holding a field
   numbered `2^31-1` under a 10-byte tag and 10001 nested groups with denormalized end tags (innermost `8c 80 80 00`,
   outer a 10-byte end tag), placed at every formatted level: the header (LeaseGrant branch); in the Txn branch a
   `Compare`, `RequestOp`s with range and delete members and those members, the same one transaction deeper; in the
   default branch the request itself, `LeaseCheckpointRequest` and two checkpoints, `AuthRoleGrantPermissionRequest`
   and its `Permission`, `ClusterMemberAttrSetRequest` and its `Attributes`, a `RangeRequest`. Both functions: **ok**
   (`TestI1Sanity`: the bytes are formatted, `500:18446744073709551615 … 504:{2147483647:7 1:{1:{…`).
5. **Every branch of the stringer** (`raft_internal_stringer.go:30-73`): LeaseGrant/LeaseRevoke/Authenticate/
   AuthUserAdd/AuthUserChangePassword: `Header.String()` and `%d`/`%s` of scalars (no panic for any value); Put: legacy
   `loggablePutRequest` (no unknown-field storage; `bytes` quoted); Txn: `txnRequestStringer` (never formats a
   `TxnRequest` itself), `Compare` via `loggableValueCompare` or `c.String()`, ops via put/txn recursion or
   `as.Op.String()`; default: the whole request. Covered by 1, 2, 4; UTF-8 and out-of-range enums: s10g's `TestMisc`.
6. **The reply** (any `T`, any `resp`): `isNil` is defined on the nil interface and on `*T` (Ptr kind); `l = null`
   skips `Size`; otherwise `proto.Size` runs under the caller's own `sizeOk resp P`, a triple whose truth is that of the
   `Size` specs that prove it (the `Size` model's business, not these axioms'), with `isPkgInit proto` from
   `isPkgInit txn`; the stringer runs after it, so `P` is back. `fmt.Sprintf("size:%d", …)`, `time.Since` (any
   `now`, any `d`, negative forces the slow path), `zap.Duration`/`String`/`Error` (no method of `err` is called;
   typed-nil `err` fine), `lg.Warn` (nop core: `check` returns `nil` below `DPanicLevel`), `slowApplies.Inc()`
   (initialized by `isPkgInit txn`): no panic. Unchanged from s9v's attempts 1-13, re-read.
7. **Witness choice.** `P` is arbitrary but disjoint from the `↦□` cells; a `P` owning a field no conjunct covers is the
   recorded race class (no panic shown: s10g's `TestF9RaceVer`). `sp ↦ mk p` is consumed and not returned (weaker post,
   fine). `T` with a non-message `*T`: Go's static type `proto.Message` requires `ProtoReflect`; whatever `T`, `Size`
   is reached only under `sizeOk`.
8. **Stack depth (the concern).** Neither `internalRaftRequestIs` nor `irrUfIs` bounds the nesting of transactions
   (`irrUfValid` is `lvOk` only; the decoder's depth bound is `irrWTxn.marshals`, in `irrSubOk`, not in the pre).
   `txnRequestStringer.String` ↔ `requestOpStringer.String` recurse once per level. `TestI2DeepTxnStack`: with
   `debug.SetMaxStack(8 MiB)` the overflow comes between depth 15 872 and 15 936 (≈ 526 bytes per level), so ≈ 1.9 M
   levels at Go's default 1 GB; `TestI2Child` at depth 2 500 000, default limit, `WarnOfFailedRequest(zap.NewNop(),
   time.Now(), &InternalRaftStringer{Request: &InternalRaftRequest{Txn: deep}}, nil, nil)`: **`runtime: goroutine stack
   exceeds 1000000000-byte limit` / `fatal error: stack overflow`** (2 s, 1.5 GB RSS; `out-TestI2Default.txt`). Every
   premise holds (each level a well-formed `RequestOp{RequestTxn}` with empty unknown fields; `c`/`rq` of the same
   depth). Not counted as a refutation: Perennial's semantics has no stack bound, so every verified recursive Go
   function shares the gap (s10g's attack 9 said the same, untried); the decoder never produces it (≤ 10000 levels,
   ≈ 5 MB of stack). But here a one-line hardening is available, since the trusted text is the only thing standing
   between a deep request and the claim: add `∀ x, c.txn = some x → irrWTxn.marshals x` to `irrUfIs` (or use
   `irrSubOk`'s depth half), which `irrDecodeC`'s proof already has (`irrSubOk`); a nested `RequestTxn` inside a
   `RequestOp` is bounded by the same `txnReqDepth`.

Not tried: a Lean build of anything; `etc/tcb-report.py --roots`; a torn read of an unpermitted field (recorded class).

**Follow-up (2026-12-05, #81 F7 follow-up, grpc lead 11 s11d; coordinator-E 7437571308).** Item 8's hardening is
applied: `apply.irrUfIs`'s pure part also takes `∀ x, c.txn = some x → irrWTxn.marshals x` (the decoder's depth bound,
from `irrDecodeC_valid`), ledger 2026-12-05.
