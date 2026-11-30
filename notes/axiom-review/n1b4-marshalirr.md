# Review: `proto.MarshalIRR.spec` and `pbutil.MustUnmarshalMessage.spec` after nomode N1b-4

Independent review by the `axiom` skill, 2026-11-28. Target: branch `nomode-n1b4/2026-11-28` @
`527c149803`. Go: protobuf-go v1.36.12, etcd's `api/v3` at the fork's `18ab647` (the server pin,
`.lake/go-src/etcd`), go1.27.3. Go tests: `n1b4-marshalirr-gotest/` (`marshalirr_test.go`, output in
`test-output.txt`; run `GOTOOLCHAIN=go1.27.3 go test -v ./...`). No Lean was run and no Lean file was
changed (the reviewer's brief); the author's witness `n1b4-gotest/` was run (passes) but not relied on.

## Verdict

**UNSOUND** (a defect older than N1b-4, which N1b-4 keeps): `proto.MarshalIRR.spec`'s post
`irrDecode bs = some rq` claims the *exact* model, but the model has a degree of freedom the wire does
not carry: `compareUnionAt` (`Proof/go_etcd_io/etcd/client/v3/InvCmp.lean:116`) pins only the operand
of a comparison's target (`val` for `VALUE`, `num` for the numeric targets), so one heap satisfies
`internalRaftRequestIs p rq` for several `rq` differing in the other operand. Two `Marshal`s of the same
request then give the same bytes in Go and, from the axiom, two different decodings: `False`.
Counterexample program below (Go half run; Lean half not mechanized, per the brief; its proof is
direct).

What N1b-4 itself changed is **sound**: the end shapes, `"\x00"`, the header case, `irrPutsLe`, and the
depth boundary all hold in Go (questions 1 and 2), and `MustUnmarshalMessage.spec` survives. A
condition outside the Lean program's reach is recorded (C1).

## The axioms reviewed

`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean` (axiom `proto.MarshalIRR.wp_proof`,
`Proof/google_golang_org/protobuf/proto/MarshalIRR.lean`):

```lean
abbrev proto.MarshalIRR.spec : Prop :=
  ∀ (p : Loc) (rq : apply.IRRModel),
  apply.irrDepthOk rq →
  {{ isPkgInit pkg_id.google_golang_org.protobuf.proto ∗ apply.internalRaftRequestIs p rq }}
    proto.Marshal (InternalRaftRequest-typed p)
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8),
        d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
        ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧
          apply.irrPutsLe bs.length rq⌝) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err) }}
```

`Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustUnmarshalMessage.lean` (axiom
`pbutil.MustUnmarshalMessage.wp_proof`), its `InternalRaftRequest` case:
`{{ isPkgInit pbutil ∗ p ↦ x ∗ d ↦*{dq} bs ∗ ⌜irrDecode bs = some rq⌝ }} MustUnmarshalMessage(p, d)
{{ RET #(); internalRaftRequestIs p rq ∗ d ↦*{dq} bs }}` (the `ConfChange` case is unchanged by N1b-4
and was not reviewed).

Definitions reached: `apply.internalRaftRequestIs`, `optReqIs`, `presentIs`, `headerIs`, the admin
requests' predicates (`apply/InvRequest.lean`), `irrDecode` = opaque `irrDecodeRest` + Lean
`IrrWire.irrUgrDecodeRaw`, `irrPutsLe`, `irrDepthOk` (`apply/IrrDepth.lean`), `txn.rangeRequestIs`,
`putRequestIs`, `deleteRangeRequestIs`, `compareIs`, `comparesIs`, `requestOpIsW`/`requestOpsIsW`,
`txnRequestIsW` (`txn/Requests.lean`), `compareUnionAt` (`client/v3/InvCmp.lean`),
`auth.roleGrantPermissionReqIs`/`ownPermW`/`userOptsAt` (`auth/Requests.lean`, `auth/Buckets.lean`).
Only these two axioms constrain `irrDecode` (`git grep irrDecode`: no other axiom), so the pair is
sound iff `irrDecodeRest` can be read as "protobuf-go's decoding, read as the model": that needs the
heap-to-model reading to be a *function* on the reachable heaps, and Marshal-then-Unmarshal to keep it.

## Question 1: does Marshal then Unmarshal round-trip every `rq` meeting `internalRaftRequestIs`?

**The range ends: yes.** Each of `RangeRequest.range_end` (2), `DeleteRangeRequest.range_end` (2) and
`Compare.range_end` (64) is a proto3 `bytes` field without presence (`rpc.proto:463`, ..., `syntax =
"proto3"`; `rpc.pb.go:532,922,1293`): `appendBytesNoZero` omits an empty slice (nil or not), writes a
non-empty one as it is. `TestEndShapesRoundTrip`: for every end in `{nil, []byte{}, "\x00", "\x00\x00",
"a", "a\x00", "\xff"}`, in an IRR's `Range`, `DeleteRange`, and a 3-level nested `Txn` (comparisons,
Success and Failure ranges and deletes at every level), the decoded end is `nil` for both empty inputs
and the same bytes otherwise (`"\x00"` stays the one byte), never a non-nil empty slice, and the decoded
message is `proto.Equal` to the original. `TestRandomRoundTrip`: 20000 random nested transactions (depth
up to 5, random ends, puts, comparisons), same result. Since the predicates now require `esl = nil ∨ e ≠
[]` and the model reads `rangeEndOf esl e = e` there (`rangeEndOf_ok`), the end's model round-trips; a
non-nil empty end, which does not round-trip (it decodes to `nil`), is outside the predicates.

**The header: yes.** An all-zero `Header` encodes as `a2 06 00` (tag of field 100, length 0), decodes
to a non-nil header (`TestHeaderAndPutsLe`): `rq.header ≠ none → bs ≠ []` holds, and `optReqIs`'s
`some`/`none` round-trips. Likewise every message-valued field (`presentIs`, `optReqIs`): a non-nil
pointer to an all-zero message is written as an empty record.

**`irrPutsLe bs.length rq`: yes.** A set `bytes` field is tag, length, contents, and every set field of
every nested message is emitted, so each put's key and value is a substring of `bs`
(`TestHeaderAndPutsLe`: 1000-byte key and value at the top and in a nested txn, `len(bs) = 4030`).

**The depth premise: yes, at the exact boundary** (`TestDepthBoundary`): a chain whose model
`msgDepth + 1` is 9999 or 10000 decodes; 10001 or 10002 fails with `exceeded maximum recursion depth`
(`internal/impl/decode.go:105`). Each nesting level costs two (`RequestOp`, `TxnRequest`), as
`TxnOp.msgDepth` counts.

**The exact model: no.** See question 3: the comparison operand.

## Question 2: does every decoded message meet the end shapes `MustUnmarshalMessage`'s post promises?

**Yes.** All three `RangeEnd` fields decode through `consumeBytesNoZero`
(`internal/impl/codec_gen.go:5489-5500`): `*p.Bytes() = append(([]byte)(nil), v...)`, `nil` for a
zero-length record, the bytes otherwise; a later record overwrites an earlier one (last wins), so a
non-empty end followed by an empty record is `nil`. The reflective path (purego builds) agrees:
`fieldInfoForScalar`'s setter sets `nilBytes` for an empty non-nullable bytes field
(`internal/impl/message_reflect_field.go:318-323`). `TestCraftedZeroLengthEnds` feeds bytes no
protobuf-go Marshal produces (explicit zero-length `range_end` records, a non-empty one followed by an
empty one, in the IRR's range and delete and in comparisons, Success ranges and Failure deletes of a
5-level nested txn): all 13 `RangeEnd`s decode `nil`.

The other path, for the record: a oneof `bytes` member uses `consumeBytes`/`consumeBytesValue`
(`append(emptyBuf[:], v...)`), so `Compare_Value{Value: ""}` decodes to a **non-nil** empty slice
(measured). No predicate's end shape reads that field (`compareUnionAt` reads only its contents), so
this does not matter here; it would if a future predicate distinguished `nil` there. `RequestOp`'s oneof
is a wrapper of a message pointer, not a bytes field. No RangeEnd-bearing message is proto2 or has
`optional` (explicit presence) on `range_end`.

`MustUnmarshalMessage` is `proto.Unmarshal(data, um)` (`pkg/pbutil/pbutil.go`), which resets the
message, so the pre's arbitrary `x` does not leak. The case **survives**: under the interpretation
"`irrDecodeRest bs` = the model of protobuf-go's decoding of `bs` when the decoded struct satisfies the
predicates, `none` otherwise", every post holds (the end conjunct by the above, the others by
construction), provided that reading is a function, which question 3 refutes for the current
`compareUnionAt`.

## Question 3: what else in the posts Go does not satisfy

### F1 (UNSOUND): the comparison operand the wire does not carry

`CmpModel` has both `num : w64` and `val : GoString`. `compareUnionAt u m` constrains, for target
`.value`, only `m.val` (`u` nil and `m.val = []`, or a `Compare_Value` holding `m.val`); for `.version`,
`.create`, `.mod`, `.lease` only `m.num`. `compareIs` adds nothing on the other one. So for one
`*pb.Compare{Target: VALUE, TargetUnion: &Compare_Value{"v"}}` both `compareIs c cm₀` (`cm₀.num = 0`)
and `compareIs c cm₁` (`cm₁.num = 1`) hold, hence `internalRaftRequestIs p rq₀` and
`internalRaftRequestIs p rq₁` with `rq₀ ≠ rq₁` (their `txnW`'s first comparison differs). The wire has
no bit for it (`TestCompareOperandNotOnWire`: the VALUE comparison encodes as `10 03 3a 01 76`). The
post claims `irrDecode bs = some rq` for whichever `rq` the caller names; Go's `Marshal` is
deterministic for these messages (no map fields in `rpc.proto`, `raft_internal.proto`, `auth.proto`,
`membership.proto`), so two calls give equal bytes, and in Lean `some rq₀ = irrDecode bs = some rq₁`.

**The program** (`marshalirr_test.go`, `Main`; `TestCounterexampleMainPanics`: panics on every run):

```go
c := &pb.Compare{Key: []byte("k"), Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: []byte("v")}}
r := &pb.InternalRaftRequest{ID: 1, Txn: &pb.TxnRequest{Compare: []*pb.Compare{c}}}
b1, err1 := proto.Marshal(r); if err1 != nil { return }
b2, err2 := proto.Marshal(r); if err2 != nil { return }
if len(b1) != len(b2) { return }
for i := range b1 { if b1[i] != b2[i] { return } }
panic("same bytes: the two models the axiom decoded them to are equal")
```

Go output: `Main panicked, as Go always does: same bytes: ...`.

**The Lean proof (not mechanized; the brief forbids Lean changes):** allocate the structs and persist
their cells (`↦□`); show `internalRaftRequestIs p rq₀` and, from the same persistent cells,
`internalRaftRequestIs p rq₁` (every other field `nil`/`none`, empty `Success`/`Failure`, `irrDepthOk`
trivially: depth 3); `wp_apply` the axiom with `rq₀`, then with `rq₁` (the pre is persistent); the error
arms return; the loop's invariant gives `bs₁ = bs₂`; then `irrDecode bs₁ = some rq₀` and `= some rq₁`
give `rq₀ = rq₁`, contradicting `cm₀.num ≠ cm₁.num`, so the `panic` branch is unreachable. Only
Perennial's slice and loop rules are needed besides the axiom. (It belongs in
`examples/axiomcx/marshalirr-operand/` on a branch `axiom/n1b4-marshalirr`, by the skill's steps 5-7,
when the user wants it.)

**Age.** Not introduced by N1b-4: on `lean` the post was `irrWireOf rq rq'` with `irrNoZeroEnd rq → rq'
= rq`, and this request has no range end, so the same program refutes it there. N1b-4 removed the guard
that might have been widened to cover it.

**What rests on it:** every result through `proto.wp_MarshalIRR` (the server's `Link.lean:913`, the
proposal path `processInternalRaftRequestOnce`); no current proof chooses two models for one request, so
the existing results are not shown false, only the trust base's statement is.

**Proposed restatement (not applied):** pin the absent operand in `compareUnionAt`, i.e. `.value`:
add `m.num = W64 0`; the numeric targets: add `m.val = []`. That makes the heap-to-model reading a
function again. The client's builders already produce these (`compareM` sets `num := 0` for a string
operand and `val := []` for a number; `cmpKeyM` both), so `cmpAt`/`compareAt` users should go through;
server-side builders of `CmpModel` and any proof that names a comparison with a nonzero unused operand
must be checked. Alternative: keep `compareUnionAt` and state the post up to a normalization
(`irrDecode bs = some (irrNorm rq)`), which pushes the normalization into every caller. A census of the
other model fields found no other slack: `rangeOpOf`, `putOpOf`, `deleteOpOf`, `HeaderModel`, the admin
models, `PermW`, `UserAddModel.noPassword` (via `userOptsIs`), `CheckpointModel` lists, `presentIs`,
`optReqIs` and the enum codes (`CmpOp.code`, `CmpTarget.code` injective) are each determined by the
heap.

### C1 (condition, outside the Lean program's reach): a permission's unknown fields

`ownPermW` (an `AuthRoleGrantPermission`'s `Perm`) lets `Permission.unknownFields` hold **any** bytes
`ub`, and `Marshal` copies them verbatim after the known fields. Measured (`TestPermissionUnknownFields`,
using `ProtoReflect().SetUnknown`): `ub` = a record of field 2 (`key`) `"evil"` makes the decoded key
`"evil"` (the model said `"a"`); `ub = 0xff` makes `Marshal` succeed and `Unmarshal` fail (`cannot parse
invalid wire-format data`), where the axiom promises `irrDecode bs = some rq` and then
`MustUnmarshalMessage` would panic. No Lean program reaches such a heap: `unknownFields` is unexported,
only `protoreflect`'s `SetUnknown` (no spec here) writes it, and the real source, gRPC's decoder, only
stores records the schema does not consume (e.g. a `key` record with the wrong wire type), which a
re-decode stores back as unknown (measured: key `"a"`, unknown `10 07`, both kept). So true of every
reachable heap, false of the precondition's stated domain; the fix, when wanted, is a premise on `ub`
like `userOptsAt`'s `userOptsUfOk` (valid wire, no record the schema consumes).

### Other attacks, which failed

- Error arm: only invalid UTF-8 in a proto3 `string` fails (earlier review
  `errkeys-proto-renewhttp.md`); the counterexample has no strings.
- Nil elements of repeated messages (`Compare`, `Success`, `Failure`, `Checkpoints`), an empty
  `RequestOp` oneof, a wrapper with a nil message: excluded by the predicates (`≠ null`, the
  wrapper's points-to).
- Cycles or sharing in the txn tree: a cycle needs an infinite `TxnModelW`, impossible; sharing is
  harmless to Marshal.
- Size caches: written atomically by Marshal, not owned by the read-only predicates; `putRequestIs`
  and the auth messages hold them in invariants.
- `IrrWire.irrUgrDecodeRaw` (the computable part of `irrDecode`) must succeed on every Marshal output
  and return `rq.authUserGrantRole`: not re-reviewed here (stage S2's `IrrWireVectors.lean`).

Not tried: the `ConfChange` case; a mechanized Lean counterexample.
