# `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` with F7's fix (`apply.irrUfIs`): false again, F8 (s10g, grpc lead 10, 2026-12-05)

**Status (2026-12-05):** F8 fixed by the "sturdier alternative" below (option (i)): an absent level pins its pointer nil
(`optUfRo _ p none := ⌜p = null⌝`, `reqOpUUfRo iv none := ⌜iv = interface.nil⌝`; grpc lead 10 s10h, coordinator-E #81
7436969403; `warn-request-size-frame.md`, F8). The Go tests of F8 are kept in
`nonissues/etcd-internal-raft-stringer-nil-nested/f8_test.go`.

Non-author review (`axiom` skill) of the F7 fix at `grpc-f7/2026-12-05` head `9284b18243`. Read-only: no Lean
run, nothing committed; Go tests in `/shared/tmp/zeldovich-proving-3/grpc/s10g/cx/` (module copied from s10c's,
etcd `api`/`server`/... replaced by `.lake/go-src/etcd` at the pin `d60ae05`, protobuf-go v1.36.12,
`GOTOOLCHAIN=go1.27.3`), one test per run, outputs `out-<Test>.txt`.

## The axioms

`txn.WarnOfExpensiveRequest.wp_proof`, `txn.WarnOfFailedRequest.wp_proof`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOf{Expensive,Failed}Request.lean`). The request conjunct:

```
∃ sp p, ⌜req = *InternalRaftStringer sp ∧ p ≠ null⌝ ∗ sp ↦ mk p ∗
  ∃ rq, apply.internalRaftRequestIs p rq ∗ apply.irrUfIs p rq
irrUfIs p rq := ∃ c : IrrC, EtcdPb.irrUfRo p c ∗ ⌜irrUfValid c ∧ irrOfC c = rq⌝      (apply/InvRequest.lean:533)
```

Unfolded: `irrUfRo` (`etcdserverpb/PbIrrUf.lean`), `optUfRo U p none := True`, `irrUfValid` (`PbInternalRaftRequestWire.lean:1207`,
`lvOk` of each *present* level of `c`), `ufWire` (`proto/UfWire.lean`), `irrOfC`/`irrRepr` (`apply/IrrModel.lean`),
`internalRaftRequestIs`, `optReqIs`, `presentIs`, `memberAttrSetIs`, `authUserAddIs`, `roleGrantPermissionReqIs`,
`zapLoggerOk` (a `NewNop` logger), `txn.sizeOk`.

## Verdict

**False (Go-side counterexample, every premise met; Lean triple not built).** F8: `irrUfIs` ties its content `c` to
the request only through `irrOfC c = rq`, and `irrOfC` forgets whether a `ClusterMemberAttrSetRequest` has its
`MemberAttributes` (`name := (m.memberAttributes.map AttrsC.name).getD []`, `clientURLs := ... getD []`), while
`irrUfRo` constrains an absent level not at all (`optUfRo _ _ none = True`, no `⌜q = null⌝`). So `c` may say "no
attributes" of a request whose `MemberAttributes` pointer is non-nil (which `memberAttrSetIs` even requires, `a ≠ null`)
with empty `Name`/`ClientUrls`: that `Attributes` level's unknown fields are then unconstrained, and the default
branch of `String()` formats it with prototext.

`irrRepr c` (which demands `memberAttributes.isSome`) is exactly what would exclude this, and it is *not* in
`irrUfIs` (it is in `irrDecode`, and the decoder's proof has it in hand: `MustUnmarshalMessage.wp_proofIRR` obtains
`hr : irrRepr c` from `irrDecode_eq_some` and passes it to `irrDecSt_is`).

## The counterexample (Go)

```go
a := &membershippb.Attributes{}                       // Name "", ClientUrls nil
a.ProtoReflect().SetUnknown(protoreflect.RawFields{0x80})
r := &pb.InternalRaftRequest{ClusterMemberAttrSet: &membershippb.ClusterMemberAttrSetRequest{Member_ID: 1, MemberAttributes: a}}
txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
```

| test | Go |
|---|---|
| `TestF8MemberAttrsFailed` (above) | `slice bounds out of range [-1:]`, `prototext/encode.go:310`, via `marshalMessage` (IRR) → `marshalField` → `marshalMessage` (ClusterMemberAttrSetRequest) → `marshalField` → `marshalMessage` (Attributes) :195 → `marshalUnknown` |
| `TestF8MemberAttrsExpensive` (`WarnOfExpensiveRequest`, `d = -time.Hour`) | same |
| `TestF8MemberAttrsWT6` (unknown bytes `{0x0e}`, wire type 6) | `prototext: error parsing unknown field wire type: 6`, `encode.go:337` |
| `TestF8Control` (no / well-formed unknown fields) | ok |

The premises, with `rq` = all fields none/false but `clusterMemberAttrSet = some {memberID 1, name [], clientURLs []}`, `ID 0`:
- `internalRaftRequestIs p rq`: every other field `nil` (`optReqIs _ none = ⌜l = null⌝`, `presentIs _ false`);
  `memberAttrSetIs`: `c ≠ null`, `Member_ID ↦□ 1`, `MemberAttributes ↦□ a`, `a ≠ null`, `Name ↦□ ""`,
  `ClientUrls ↦□ nil`, `nil ↦*□ []`.
- `irrUfIs p rq` with `c` = every field none but `clusterMemberAttrSet = some {memberID 1, memberAttributes := none, uf := []}`,
  `c.uf = []`: `irrOfC c = rq` (the `getD []`s), `irrUfValid c` (`ufWire _ []` at the two listed levels; no
  `Attributes` level in `clusterMemberAttrSetReqLevels` when `none`), `irrUfRo p c` (the IRR's and the request's
  `unknownFields ↦□ nil`, `MemberAttributes ↦□ a`, then `optUfRo … a none = True`).
- `zapLoggerOk` (`zap.NewNop`), `P := True`, `resp` nil interface, any `err`.

The Lean side (not built) is `wp_apply` of the spec after the allocations and persisting the fields, as F5's/F7's;
like F7's it needs a spec of `SetUnknown` (or a test in package `membershippb` writing `unknownFields` directly),
which nothing has today: a Go-side refutation in `notes/audit.md`'s "Lean not built" sense.

**Not an etcd bug.** `dispatch` stringifies only decoded requests; protobuf-go's decoder never leaves malformed
unknown bytes, and the decoded content has `memberAttributes = some _` exactly when the pointer is non-nil.
The defect is the definition of `irrUfIs` (this repository's).

**Proposed fix (not applied; a trusted statement, ledger entry + coordinator-E).** Minimal:
`irrUfIs p rq := ∃ c, irrUfRo p c ∗ ⌜irrUfValid c ∧ irrRepr c ∧ irrOfC c = rq⌝`; the only producer
(`MustUnmarshalMessage.wp_proofIRR`, `pbutil/MustUnmarshalMessage.lean:50-53`) already has `hr`. With `irrRepr`,
the one presence `irrOfC` forgets that a formatted level depends on is pinned (below); `reqOpCOk ⟨none,_⟩ = False`
also removes the `RequestOp` none/`.txn [] [] []` ambiguity. Sturdier alternative: `optUfRo U p none := ⌜p = null⌝`
and `reqOpUUfRo iv none := ⌜iv = nil⌝`, so `c`'s shape is the memory's whatever `irrOfC` forgets (needs
`irrDecSt_is` to show the absent pointers are nil).

## Attacks (beyond F8)

1. **Coverage of the levels `String()` formats.** Branches (`raft_internal_stringer.go:30-73`): LeaseGrant,
   LeaseRevoke, Authenticate, AuthUserAdd, AuthUserChangePassword format only `Header.String()` (prototext: covered,
   `Header` presence pinned by `optReqIs`) and scalars with `%s`/`%d`; Put: `Header` + `loggablePutRequest`
   (golang/protobuf `CompactTextString` of a legacy struct with no unknown-field storage); Txn: `Header` +
   `txnRequestStringer` (never formats a `TxnRequest` itself): each `Compare` either `loggableValueCompare` or
   `c.String()` (covered: `pbUfRo Compare` per element), each `RequestOp`: put/txn recurse custom, else `as.Op.String()`
   formatting the `RequestOp` and its range/delete member (covered: `reqOpUfRo`, the member type pinned by
   `⌜iv = …⌝`); default: the whole request. Message-typed fields of every message reachable in the default branch
   (rpc.proto, authpb, membershippb at the pin): `Header`, the 31 request fields, `LeaseCheckpointRequest.checkpoints`,
   `AuthUserAddRequest.options`, `AuthRoleGrantPermissionRequest.perm`, `ClusterMemberAttrSetRequest.member_attributes`;
   `Compare`'s oneof members are scalars; no maps, no extensions (proto3), no `Any`. All are in `irrUfRo`. The
   presence of each must match memory: `optReqIs`/`presentIs` pin the 31 top fields; `perm` pinned
   (`roleGrantPermissionReqIs`: `none → p = null`, `irrOfC` keeps `perm.map`); `checkpoints` lengths pinned by both
   `[∗list]`s; `options` not pinned (`getD false`) but never formatted (AuthUserAdd always takes its own branch);
   **`member_attributes` not pinned and formatted in the default branch: F8.**
   `RequestOp` with `c` none vs memory `RequestTxn{TxnRequest{}}` (`reqOpOfC ⟨none,_⟩ = .txn [] [] []`): the nested
   `TxnRequest`'s unknown fields are unconstrained but only `txnRequestStringer` sees it (empty lists, nothing
   formatted): harmless (and `irrRepr` would exclude it).
2. **`ufWire` vs `marshalUnknown`** (`prototext/encode.go:301-340`, `protowire/wire.go`). `ufWire` ⊆ accepted:
   top-level tags minimal with `1 ≤ num < 2^29`; wire types 0,1,2,3,5 only (6/7 and a bare 4 excluded: `WVal` has
   no such constructor; field number 0 excluded by `TagOk`); `LEN` bounds exact (`varintVal pre = body.length`);
   groups closed by the same number (`consumeFieldValueD`'s `errCodeEndGroup` check), nested ≤ 10001 (protowire's
   limit at the first `ConsumeGroup` is 10001 levels, and `marshalUnknown` restarts it per level, so more lenient);
   inner tags non-minimal / up to `2^31-1`: `ConsumeTag`/`DecodeTag` accept them. `ConsumeGroup`'s end-tag
   truncation (strip trailing bytes with zero low 7 bits, then `SizeTag(num)`) is right for every denormalized end
   tag `TagOk false num 4` allows (the minimal last byte of `num*8+4` is non-zero in its low 7 bits).
   `TestUfWireAccepted`: a group with a non-minimal inner tag and a denormalized end tag, a `LEN` with a
   non-minimal length, 10001 nested groups, at the top level: ok.
3. **UTF-8.** `irrUtf8` is not in this pre, but `Format` sets `allowInvalidUTF8`, `%s` never panics, and golang/protobuf's
   text writer quotes bytes: `TestMisc` (invalid UTF-8 in Authenticate, AuthRoleAdd, attributes, put key/value, header
   username, compare keys): ok.
4. **Nil header / enum out of range / empty `RequestOp`**: `(*RequestHeader)(nil).String()` is `"<nil>"`
   (`Format`: `!IsValid()`); enum numbers print as numbers. `TestMisc`: ok. (Empty `RequestOp` is excluded for the
   model anyway.)
5. **Read access.** `String()` reads, in the default branch, fields no conjunct gives read access to:
   `CompactionRequest.Physical`, `DowngradeVersionTestRequest.Ver` (`presentIs` only), `AuthEnable…`'s none, the
   `RangeRequest` fields `txn.rangeRequestIs` may omit, ... A caller may keep full ownership of such a field and write
   it concurrently. A torn string read could fault; `TestF9RaceVer` (writer alternating `Ver` between `""` and a 1 MiB
   string, 2 000 000 calls): **no crash** (the 16-byte header load does not tear here). Data-race class, not counted;
   F1's "R-W" route (read-only views of every formatted field) closes it.
6. **Writes.** `ProtoReflect()` on every formatted message stores its `MessageInfo` into `state` (atomic); the
   legacy wrapper of `loggablePutRequest`/`loggableValueCompare` caches in a global `sync.Map`. No permission is
   taken for `state`; only protobuf's runtime reads it, so no program observes it (F1's class). Concern only.
7. **Vacuity / consistency with `rq`.** Satisfiable: the decoder produces it (`wp_proofIRR`), and any request with
   empty unknown fields and `irrRepr`-shaped content does. Consistent with `internalRaftRequestIs` through the
   persistent points-tos of the shared pointer fields (agreement); F8 is the one place the two disagree on shape.
8. **Reply side, `zap`, `err`, `time.Since`**: unchanged from `warn-fix-review.md` (attempts 1-13): survives.
   `err.Error()` is never called (nop core); it would be recovered by `encodeError` anyway.
9. **Stack depth.** A request nested 10^6 transactions deep (allowed: neither `internalRaftRequestIs` nor
   `irrUfIs` bounds depth; the decoder does) could overflow the goroutine stack in `txnRequestStringer`. A `fatal
   error: stack overflow` is outside Perennial's model of every recursive function, not this axiom's; not tried.

Not tried: a Lean build of the counterexample; `etc/tcb-report.py --roots` (every apply-path result rests on the
two axioms through `uberApplier.dispatch`).
