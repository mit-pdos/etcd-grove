# `etcdserverpb.InternalRaftStringer.String.wp_proof`: non-author review

2026-12-10, smallax (#92), item 2. The axiom under review is in commit `00cca8e8d7` (branch
`robust-smallax-warn/2026-12-10`, first committed on `robust-smallax/2026-12-10`):
`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/InternalRaftStringer__String.lean` (the triple) and
`Proof/go_etcd_io/etcd/api/v3/etcdserverpb/InternalRaftStringer__String.lean` (the `axiom`). Pins: the etcd fork
`ffcd2bf6e6f7` (`examples/go.mod`; `raft_internal_stringer.go` and `raft_internal.pb.go` are identical at
`.lake/go-src/etcd` `d3feef9bc`), protobuf-go v1.36.12, golang/protobuf v1.5.4, Go 1.27.3. Go evidence:
`irrstringer-string-gotest/` (module `irrstringerprobe`; `probe_test.go.txt`, `go.mod.txt`: rename to run; the
commands are at the head of each half of `test-output.txt`): all four probes pass. No Lean was run: there is no counterexample to prove.

## The claim

    {{ isPkgInit etcdserverpb ∗ ⌜p ≠ null⌝ ∗ sp ↦{dq} InternalRaftStringer.mk p ∗
       apply.internalRaftRequestFullIs p rq ∗ apply.irrUfIs p rq }}
      sp.String()
    {{ (s : GoString), RET #s; sp ↦{dq} InternalRaftStringer.mk p }}

In words: for any fraction of the stringer, a non-nil request whose every exported field at every level is
read-only (`internalRaftRequestFullIs`), and whose every level's `unknownFields` is read-only at bytes the decoder
would leave, with the transaction nested within the decoder's limit (`irrUfIs`), `String()` returns some string
and gives the stringer back. The two warnings' axioms took the same request premises (their stringer conjunct);
what is new is (a) a standalone triple, (b) `sp` at any fraction `dq` (the warnings consumed `sp ↦ _` whole) and
returned, (c) `isPkgInit` of `etcdserverpb` instead of `txn`.

The method is names-only in the translation (`Code/go_etcd_io/etcd/api/v3/etcdserverpb.toml`: the type and its
method set, no body), so the axiom is the only statement about it: no translated body to contradict.

## Verdict

**Survives.** No program found that panics with the pre met. The premise set is sufficient and none looks
unneeded; one fact is implicit (below, A4) and two caveats outside the model are noted (A9, A10).

## Attacks tried

The Go code: `api/etcdserverpb/raft_internal_stringer.go` (`InternalRaftStringer.String`, `txnRequestStringer`,
`requestOpStringer`, `loggableValueCompare`, `loggablePutRequest`), the generated `String()`s
(`protoimpl.X.MessageStringOf` → `prototext.MarshalOptions{}.Format`, `encoding/prototext/encode.go:92`), and
golang/protobuf's `CompactTextString` for the two loggable structs (aberrant messages derived from struct tags).

**A1. Nil dereferences on the redacting branches.** Each `case X != nil` reads only fields of `X` (owned by
`internalRaftRequestIs`: `leaseGrantIs`, `leaseRevokeIs`, `authenticateIs`, `authUserAddIs`,
`authUserChangePasswordIs`, `txn.putRequestIs`, `txn.txnRequestIsW`). `Header` may be nil (`optReqIs _ none` is
`⌜l = null⌝`): `(*RequestHeader)(nil).String()` returns `"<nil>"` (`Format`: `!IsValid()`), probe cases
`leaserevoke-nohdr`, `put-nohdr`. No panic.

**A2. Nil elements and typed-nil oneof wrappers in the transaction** (F5's class,
`nonissues/etcd-internal-raft-stringer-nil-nested.md`). `txnRequestStringer.String` dereferences each `Compare`
(`c.TargetUnion`), each `*Compare_Value` wrapper (`cv.Value`), each `RequestOp` (`as.Op.Request`), each
`*RequestOp_RequestPut`/`RequestTxn` wrapper and its payload (`NewLoggablePutRequest` reads `request.Key`).
Excluded: `compareIs` has `c ≠ null` and `w ≠ null` for every wrapper; `requestOpIsW` has `p ≠ null`, the payload
`r ≠ null` (`putRequestIs`, `rangeRequestIs`, `deleteRangeRequestIs`, and `⌜r ≠ null⌝` for a nested txn), and a
non-empty oneof. The wrapper `w` of a `RequestOp` is non-nil only implicitly: see A4. `LeaseCheckpoint`'s elements
(`checkpointIs`), a permission's `Perm` (`ownPermW` or `p = null`), a user's `Options` (`userOptsIs`: nil or owned),
`MemberAttributes` (`a ≠ null`) are covered the same way; prototext on a nil element of a repeated message field
would panic (F5), and every such list's elements are `≠ null`.

**A3. Fields read but not owned (the race class, `warn-torn-ver.md`).** I listed every field of every message
type `String()` reaches (`InternalRaftRequest`, `RequestHeader`, the 31 sub-requests, `Compare` and its five
wrappers, `RequestOp` and its four wrappers, `RangeRequest`, `PutRequest`, `DeleteRangeRequest`, `TxnRequest`,
`LeaseCheckpoint`, `authpb.Permission`, `authpb.UserAddOptions`, `membershippb.Attributes`) against the predicates:
every exported field is `↦□` in `internalRaftRequestFullIs` (with `irrMarshalExtraIs` for `Compaction.Physical`
and `DowngradeVersionTest.Ver`), every `unknownFields` in `irrUfRo` (and in `irrUfNoHdrIs`), the slices' contents
`↦*□`. Left unowned: `state` and `sizeCache`. `String()` never reads `sizeCache`; it reads and writes `state` (A8).
So no concurrent writer of anything `String()` reads can hold a permission: no torn read. With `dq` discarded,
nobody can write `sp.Request` either.

**A4. A `RequestOp` wrapper pointer `w` that is nil.** `requestOpIsW` states no `⌜w ≠ null⌝` (unlike `compareIs`),
and `requestOpStringer.String` reads `op.RequestPut` / `op.RequestTxn` through it. It is excluded by the points-to
`structFieldRef RequestOp_Request… go!"Request…" w ↦□ r`: under the plain semantics the closed theorems are
instantiated with (`structFieldRef_plain`: `l +ₗ offset`, offset 0 for the wrapper's only field), that location is
`null`, and a typed points-to carries `⌜l ≠ null⌝` (Perennial `Golang/Theory/PostLifting.lean:170`); under an
abstract `GooseSemantics`, no proof can produce a points-to at `structFieldRef _ _ null` (allocation never returns
`null`). So sound; an explicit `⌜w ≠ null⌝`, as `compareIs` has, would make it visible (proposal, not needed).

**A5. Malformed unknown fields** (F7, F8). prototext's `marshalUnknown` (`encode.go:305`) slices `b[n:]` with the
`n` of `ConsumeTag`/`Consume*` (a negative `n` panics) and panics on wire type 4, 6, 7. `irrUfValid` holds each
level to `ufWire` (`Proof/google_golang_org/protobuf/proto/UfWire.lean`): tags of number `1 .. 2^29-1` (inside a
group `2^31-1`, as `ConsumeTag`), wire types 0, 1, 2, 3, 5 only, varints `ConsumeVarint` accepts, lengths within
the input, groups balanced with matching numbers and nested at most 10001 deep, which is what
`ConsumeGroup` → `consumeFieldValueD` (depth 10000, refused below 0) accepts: the same bound. An absent level pins
its pointer nil (`optUfRo`, `reqOpUUfRo`), so no unconstrained level (F8). Probes: every level of each request carries
varint, fixed32, fixed64, bytes (non-UTF-8) and a group (`TestStringConcurrent`, the request's own group 40 deep);
`TestDeepGroup`: a group 10001 deep decodes and formats (70 KB), 10002 is refused by `proto.Unmarshal`. (Under
`-race` with 12 goroutines a 10001-deep group per call exceeds the 10-minute test timeout: slow, not a failure.)

**A6. Stack depth.** Formatting recurses once per nested transaction (`requestOpStringer` ↔ `txnRequestStringer`).
`irrUfIs` carries `irrWTxn.marshals` (the decoder's depth bound). Measured: `proto.Unmarshal` accepts at most
4998 nested `RequestOp_RequestTxn` levels (each level is two messages, `RequestOp` and `TxnRequest`, against
protobuf-go's 10000); `String()` of the 4998-deep request returns (230 KB) on the default 1 GB stack. An unknown
group 10001 deep recurses in `marshalUnknown` too; formatted fine (A5). Stack overflow is outside Perennial's model
in any case (a fatal error, not a panic value).

**A7. Invalid UTF-8.** The pre does not include `irrUtf8` (the wrapper's), so an in-memory request with invalid
UTF-8 strings meets it. `Format` sets `allowInvalidUTF8` and drops the error; `%s` of a Go string never fails; the
loggable structs hold only bytes and integers. Probe `TestInvalidUTF8`: every branch returns. The premise is not
needed and rightly absent.

**A8. The write to `state`.** Each generated message's `ProtoReflect()` stores its `MessageInfo` in the struct's
`state` field (`ms.StoreMessageInfo`, an atomic pointer store) on first use, so `String()` writes memory the pre
does not own. Only protobuf-go reads or writes that cell, always atomically, and always the same value per type,
so no Go execution can observe the write or panic on it; no axiom or proof here reads it. Concurrent `String()`,
`proto.Marshal` and `proto.Size` on one decoded request (the persistent pre allows all three) run clean under
`-race` (probe `TestStringConcurrent`). Not a refutation (no panic), and the same documented gap as `MarshalIRR`
and the warnings' (`notes/audit.md`: "the `state` stores (F1's class)"). The aberrant-message path of the two
loggable structs (`legacyLoadMessageInfo`) uses a `sync.Map` and a mutex: safe concurrently.

**A9. Aliasing (a DAG) and output size.** Nothing in the predicates forbids the same `*RequestOp` appearing twice in
a `Success` list at every level (persistent points-tos alias freely; the inductive model is finite, so no cycle).
`String()` then formats `2^depth` copies: with the depth bound ~5000 that exhausts memory or time. Out-of-memory
and non-termination are not panics and are outside the model (every allocation succeeds), so this is no
counterexample; the decoder never builds such sharing. Noted for completeness: the triple's `String()` result
size is not bounded by the request's.

**A10. Package init and the stringer fraction.** The pre's `isPkgInit etcdserverpb` covers the file descriptors'
initialization `ProtoReflect` relies on (`file_raft_internal_proto_init`, run by the package's `init`) and
transitively golang/protobuf's; the callers' `isPkgInit txn` gives it (txn imports etcdserverpb). The method reads
`as.Request` once and writes nothing of `*sp`, so any `dq` and returning it are right.

**A11. Termination and other runtime errors.** All loops are over finite slices; `fmt.Sprintf` with `%d`, `%016x`,
`%s` on the argument types used; `strings.Join` overflow needs > 2^63 bytes in memory (only OOM first). Nothing.

## What was not tried

- A Lean check of the axiom's statement (not needed for a survival verdict; the predicates were read).
- The decoder's Lean model against the real decoder (`irrDecodeC_valid` giving `irrUfValid`, and
  `pbutil.MustUnmarshalMessage.specIRR`): that is the decoder axiom's review; a mismatch there would let `irrUfIs`
  hold of bytes the real decoder refuses, but those bytes cannot reach a running `String()` except through the
  decoder, which would fail first.

## Premises

- Missing: none found.
- Unneeded: none. `internalRaftRequestFullIs` is needed for A3 (the torn-read class: `warn-torn-ver.md`),
  `irrUfIs` for A5 and A6, `p ≠ null` for the first `as.Request.LeaseGrant`. `⌜p ≠ null⌝` is also implied by
  `internalRaftRequestIs`'s first conjunct (redundant but harmless).
- Optional hardening: `⌜w ≠ null⌝` in `requestOpIsW` (A4).

## etcd

No bug in etcd found. The stringer's nil-element panics remain `nonissues/etcd-internal-raft-stringer-nil-nested.md`
(a precondition etcd meets: the apply thread formats only decoded requests).
