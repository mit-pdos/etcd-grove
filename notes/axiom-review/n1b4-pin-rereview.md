# Re-review: `proto.MarshalIRR.spec` and `pbutil.MustUnmarshalMessage.spec` after the pin fix

Independent review by the `axiom` skill, 2026-11-28. Target: branch `nomode-n1b4/2026-11-28` @
`6b84692f7d` (the fix is `f7587d40ae`: `compareUnionAt` pins the unused operand, `ownPermW`'s unknown
fields `ufWire permSchema`). Go: protobuf-go v1.36.12, etcd's `api/v3` at the pin `18ab647b0`
(`.lake/go-src/etcd`), go1.27.3. Go tests: `n1b4-pin-rereview-gotest/` (output in `test-output.txt`;
run `GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod go test -v ./...`; its `go.mod` replaces `api/v3` by
`/shared/etcd-grove/.lake/go-src/etcd/api`, edit the path elsewhere). No Lean was run and no Lean file
changed. The verdict was reached before reading `n1b4-marshalirr.md`, the ledger or the notes, and
without running the author's witness `n1b4-gotest/`.

## Verdict

**SOUND WITH CONDITIONS.** The earlier F1 is closed: every model component reachable from
`internalRaftRequestIs` now comes from a heap cell, or is pinned where there is no cell. So the
predicate is a function of the heap. Marshal followed by Unmarshal keeps that function's value on
every shape tried. Go's decoder always yields the pinned operand. Go's decoder always yields
permission and user-option unknown fields that satisfy `ufWire`: 300,000 random inputs and 28
edge cases. I found no counterexample.

Condition **C1** (not new, and wider than the earlier C1): the predicates do not own the
`unknownFields` of any message except `Permission` and `UserAddOptions`. A heap whose
`InternalRaftRequest`, `RangeRequest`, `Compare`, ... `unknownFields` held a record of a declared field
would meet the pre, and its decoding would differ. `TestUnknownFieldsLoadBearing` shows this: a
`RangeRequest` with key `"k"` and the unknown record `(1, LEN, "other")` decodes with key `"other"`.
Only `protoreflect.Message.SetUnknown` or reflection can store such bytes. No translated code calls
them, and no spec here gives them (`SetUnknown` is names-only in `Code/google_golang_org/protobuf/`).
Every other writer is protobuf-go's decoder, which routes declared records to their fields, or
`proto.Clone`, which copies valid bytes. So no Go program in the proof's reach builds such a heap.
`InvGrpcBase.lean`'s `wireLen` docstring states the same assumption.

## The text reviewed

`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean:118`:

```lean
abbrev proto.MarshalIRR.spec : Prop :=
  ∀ (p : Loc) (rq : apply.IRRModel),
  apply.irrDepthOk rq →
  {{ isPkgInit pkg_id.google_golang_org.protobuf.proto ∗ apply.internalRaftRequestIs p rq }}
    proto.Marshal (p as *InternalRaftRequest)
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ bs, d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
        ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧ apply.irrPutsLe bs.length rq⌝) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ applyErrIs err) }}
```

`Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustUnmarshalMessage.lean:46`, the second conjunct:
`{{ isPkgInit pbutil ∗ p ↦ x ∗ d ↦*{dq} bs ∗ ⌜irrDecode bs = some rq⌝ }} MustUnmarshalMessage(p, d)
{{ RET #(); internalRaftRequestIs p rq ∗ d ↦*{dq} bs }}`. The `ConfChange` conjunct was not reviewed.

Definitions read: `internalRaftRequestIs` and every predicate it names (`apply/InvRequest.lean`);
`irrDecode` = opaque `irrDecodeRest` plus Lean's `IrrWire.irrUgrDecodeRaw` (`apply/IrrWire.lean`), over
`Wire.decode` (`proto/Wire.lean`); `irrPutsLe`; `irrDepthOk`/`TxnModel.msgDepth` (`apply/IrrDepth.lean`);
`txn.rangeRequestIs`/`putRequestIs`/`deleteRangeRequestIs`/`compareIs`/`comparesIs`/`requestOpIsW`/
`txnRequestIsW`/`rangeEndOf` (`txn/Requests.lean`); `compareUnionAt`/`CmpModel.wireNorm`
(`client/v3/InvCmp.lean`); `auth.*ReqIs` (`auth/Requests.lean`); `ownPermW`/`userOptsAt`/`userOptsIs`/
`permSchema`/`userOptsSchema` (`auth/Buckets.lean`); `ufWire`/`WVal`/`WFields`/`TagOk`/`Routed`
(`proto/UfWire.lean`); the registrations `pbTxnRequestT_reg` (`client/v3/PerTypeTxn.lean:1301`) and
`pbAuthRoleGrantPermissionRequestT_reg` (`client/v3/PerTypeAuth.lean:639`).

**Why this pair is sound iff Q1 and Q2 hold.** Only these two axioms constrain `irrDecode`. `git grep`
finds no other axiom or opaque fact about `irrDecode`, `irrDecodeRest` or `internalRaftRequestIs`. Read
`irrDecodeRest bs` as "the model of the heap protobuf-go's Unmarshal makes of `bs`, if the predicate
holds of it, else `none`". That reading is a function only if one heap has one model (Q1). With it,
`MustUnmarshalMessage` holds by construction, since its pins are part of the predicate. `MarshalIRR`
then holds iff Unmarshal(Marshal(h)) has the model of h (Q2), and iff the Lean reader
`irrUgrDecodeRaw` agrees with Go on Marshal's outputs. On those outputs the reader only meets
minimal tags, numbers below 2^29 and length-delimited submessages, which `Wire.decode` reads as
protobuf-go does (`Wire.lean:104-204`).

## Question 1: the two-models trick, everywhere

**No field is free.** The attack needs `internalRaftRequestIs p rq₀ ∗ internalRaftRequestIs p rq₁`
with `rq₀ ≠ rq₁`; then the Go program `b0 := Marshal(r); b1 := Marshal(r); if bytes.Equal(b0, b1) {
panic() }` is provable. A variant uses two heaps with equal bytes and different models. I went
through every component of `IRRModel` and the models it contains:

- **Read off a cell (points-to agreement):** `id`, the header's three fields, `compaction`, both lease
  models, the alarm model, the checkpoint list (`ps.length = cms.length`, `[∗list]` over the zip),
  `authenticate`, `authUserAdd`, which includes `noPassword` from `userOptsIs`'s `o = null ∧ b = false`
  or `NoPassword ↦□ b`, the eleven auth name/role/password models, `authRoleRevokePermission`,
  `clusterVersionSet`, `clusterMemberAttrSet` and `downgradeInfoSet`.
- **Presence fields:** `optReqIs`, where `none` iff the pointer is null and `some` needs it non-null;
  `presentIs` (`l ≠ null ↔ b`).
- **Range, put and delete:** `o = rangeOpOf …`/`putOpOf …`/`deleteOpOf …` of the cells. `sortSet` is
  computed and `sortTarget`/`sortOrder` are an injective `W64 ∘ sint.Z`.
- **Transactions at any depth:** `comparesIs` (equal lengths, each element a `compareIs`) and
  `requestOpsIsW`, whose list shapes must match or the predicate is `False`. `requestOpIsW`'s
  constructor is fixed by the wrapper's Go type.
- **Compare:** `Result ↦□ op.code` and `Target ↦□ target.code`, both injective; `key`; `rangeEnd =
  rangeEndOf esl e`. The operand now comes from `compareUnionAt`:
  - For `.value`: `⌜num = 0⌝`, and `val` from the `Compare_Value` wrapper, or `[]` when nil.
  - For the four numeric targets: `⌜val = []⌝`, and `num` from the wrapper, or `0` when nil.
  - A wrapper of another target's type satisfies no model.
- **Permission:** `ty`, `key` and `rangeEnd` from cells. The unknown bytes `ub` are existential and
  not in the model.

The mirror `irrModel` in `model_test.go` is written as a *function* of the heap with one line per
conjunct. A free component would have had no line to compute it from.

Heaps with equal bytes have equal models (`TestSameBytesSameModel`). The wire-invisible
differences are:

- nil vs empty bytes and repeated fields: both model `[]`; the non-nil empty range end is excluded by
  `esl = slice.nil ∨ e ≠ []`;
- zero vs absent scalars: same Lean value;
- `Physical`: not modelled.

Unknown fields of a `Permission` could have faked a declared field: `(2, LEN, "a")` in the unknown
fields of a permission with no key encodes like `Key: "a"`. Since the fix this is excluded by
`ufWire`'s `Routed`. The same trick on messages whose unknown fields are not owned is condition C1.

Nested txns, `RequestOp`, compare targets and range/put/delete models are covered by `TestRoundTrip`
(265 heaps). These include each target with a nil union, a zero wrapper and a non-zero wrapper, a
`Compare_Value` with a nil and with an empty `Value`, txns nested to depth 2, every IRR field at once,
and permissions with and without valid unknown fields.

## Question 2: `MarshalIRR` round-trips exactly

**Yes** on every shape tried (`TestRoundTrip`, `TestDepthBoundary`). Each heap meeting the predicate
was checked for four things:

- Marshal succeeds;
- `Header` set implies `len(bs) > 0` (a non-nil `Header` is always emitted: tag 100 and a length);
- every put's key and value at any depth fits in `len(bs)` (`irrPutsLe`);
- Unmarshal gives a heap of the same model.

Range-end shapes `nil`, `"\x00"`, `"zz"` and `"\x00\x00"` were each tried in a range, a delete, a
compare, nested ops and `AuthRoleRevokePermission`. An empty end decodes as nil and is read as `[]`.
A permission with 10001 nested unknown groups round-trips: protobuf-go skips unknown fields against a
fresh `DefaultRecursionLimit` (`encoding/protowire/wire.go:116-158`).

The depth premise is exact at the boundary:

| request | IRR depth | `irrDepthOk` | Unmarshal |
|---|---|---|---|
| 5000 empty txns | 10000 | true | ok |
| 4999 txns, innermost a get | 10000 | true | ok |
| 4999 txns, innermost a compare | 9999 | true | ok |
| 5000 txns, innermost a compare | 10001 | false | `exceeded maximum recursion depth` |
| 5000 txns, innermost a get | 10002 | false | `exceeded maximum recursion depth` |

The limit is `internal/impl/decode.go:105`. The error arm (invalid UTF-8) is a disjunct and was not
re-examined.

## Question 3: what `MustUnmarshalMessage`'s post now claims

**(a) The pinned operand holds of every decoded heap.** The model reads the operand from the one
wrapper the oneof holds and pins the other, so a decoded heap has no cell for the unused operand.
Go evidence (`TestDecoderEdgeCases`):

- Under `VALUE`, a version record followed by a value record decodes to one `Compare_Value` (last
  wins); the predicate holds with `num = 0`.
- A value record followed by a version record leaves a `Compare_Version` under `VALUE`, and so does
  `VERSION` with a value record. Go decodes both, but the predicate holds of no model.
- A target or result outside the enum, and an empty `RequestOp`: no model.

Under the reading above, `irrDecodeRest` of such bytes is `none`. That is consistent: Marshal of a
heap meeting the predicate never produces them, and no axiom forces them to `some`. Out-of-order
fields, a repeated version, unknown fields in a compare and an empty wire range end (decoded nil) all
satisfy the predicate.

**(b) Decoded unknown fields satisfy `ufWire`.** `ufwire_test.go` transcribes `ufWire` from the Lean
text, not from protobuf-go. Edge cases:

- declared numbers with wrong wire types;
- a wrong wire type under a 3-byte non-minimal tag: re-minimized by `AppendTag`, `decode.go:228`;
- a right wire type under a non-minimal tag: becomes the key, not unknown;
- number `2^29-1`: accepted; `2^29`: rejected by `decode.go:151`;
- a group with an inner number `2^30` and a non-minimal end tag: accepted, as `TagOk false` says;
- a wrong end number, 10002 nested groups, wire type 6 and 11-byte varints: rejected;
- 10001 nested groups and a 10-byte varint: accepted;
- two `perm` records: merged, with their unknown bytes concatenated, which is still `ufWire`;
- user options with a declared-number wrong-type record and a group.

`TestDecoderRandom` decoded 133,169 of 300,000 random permission and option bodies (random numbers
and wire types, nested groups, non-minimal tags, corruption, truncation). In every one, `ufWire` held
for the permission (60,231) and the options (72,938), the predicate held, and re-Marshal then
Unmarshal kept the model. No input decoded with unknown fields outside `ufWire`. The check is
one-directional, which is all the post needs.

## Question 4: spot-check of exported results (pinning in a positive premise)

The two kinds of premise behave differently:

- **The comparison pin covers the same heaps.** Each heap that met the old predicate for some `t`
  meets the new one for `t` with its unused operands zeroed. The semantics ignores the unused
  operand: `cmpKv` reads `val` for `VALUE` and `num` otherwise (`cache/v3/InvEtcdTxn.lean:110-127`).
  So no result loses a heap it covered.
- **The `ufWire` pin does lose heaps.** It drops heaps whose permission holds invalid unknown bytes.
  Go's decoders never build such heaps (Q3), and those are exactly the heaps on which the old
  `MarshalIRR` was false.

Checked:

1. `etcdserver.txn_readonly` (`etcdserver/Results.lean:793`), pre `txn.txnRequestIs r t`: positive,
   through `compareIs`. Same heaps; the post is in `runTxn`'s terms.
2. `etcdserver.txn_applied` (`:842`): as 1.
3. `txn.txn_runTxn` (`txn/Results.lean:206`), pre `txnRequestIs rt t`: as 1.
4. `txn.txn_serializable_iff` (`txn/Results.lean:275`): as 1; the post `t.linearizable` reads no
   operand.
5. `v3rpc.roleGrantPermission_end_to_end_on` (`v3rpc/Results.lean:828`), pre
   `apply.authRoleGrantPermissionIs r (name, w)`: positive, through `ownPermW`'s `ufWire`. It loses
   only heaps Go's decoder never makes. Its callers get the request from the gRPC model's `recv`
   (`pbAuthRoleGrantPermissionRequestT_reqSat`, `PerTypeAuth.lean:264`, frozen with `ufWire_nil`).
6. `client/v3.etcd_txnHandlerM` (`client/v3/Results.lean:1693`): `recv r t = txnRequestIs r t ∗
   txnWireOk r t` sits on the left of the handler contract `grpcHandlerOkMd`, which is the result's
   conclusion. A stronger `recv` gives the handler more, so the result is not weakened. It is
   discharged by `pbTxnRequestT_reqSat` (`PerTypeTxn.lean:1238`), whose sender side `comparesAt_wireNorm`
   gets the pin from the client's `compareAt`.
7. `client/v3.txnReq_of_requestIs` (`client/v3/Results.lean:335`): an entailment from `txnRequestIs`,
   whose left side is stronger; it is used by 6.
8. `kvRegsV` (`client/v3/KVService.lean:2544`), the premise of the cache and k8s roots through
   `isGrpcRpcMd`: `isGrpcRpcMd` names only `Req.wire` (type, model, tree; no heap,
   `InvGrpc.lean:34-37`) and the spec. `etcdTxnSpecV` (`KVService.lean:2475`) asks `TxnModel.plain t ∧
   txnModelIn t` and names no compare predicate. **Not strengthened.**
9. The registrations `pbTxnRequestT_reg` and `pbAuthRoleGrantPermissionRequestT_reg`: one equation
   each for the opaque `grpcReqModelOf` (`git grep`: no second registration of either type). Both
   models' `ReqSat` are proved, so the registrations are consistent. Their `send`/`recv` now carry
   the pin and `ufWire`.
10. Example specs `txnwork.cmpOf`/`cmpsFor` (posts `cmpAt c' (linkv.cmpOf m)`): the definition pins:
    `.val` has `num = 0` and `.ver`/`.mod` have `val = []` (`txnwork/TxnModelKV.lean:72`). These
    are posts, not premises.

None of the ten has a premise that the pin strengthens in a way that loses a heap real Go reaches.
Not checked: the full list of exported results (`etc/tcb-report.py` needs a build), and whether the
branch builds at `6b84692f7d` (no Lean run).

## Attacks tried that failed

- **Two models from one heap or one bytes string:** blocked as in Q1.
- **Faking a declared permission field through its unknown fields:** blocked by `Routed`.
- **Invalid unknown bytes that would fail the decode:** blocked by `ufWire`.
- **Non-minimal outer tags:** the decoder re-minimizes them, and `ufWire` demands minimal ones.
- **Group depth off by one:** 10001 decodes and 10002 does not, in Go and in `WVal`.
- **Field numbers at the top versus inside a group:** `2^29` versus `2^31`.
- **Merging repeated `perm` records:** stays `ufWire`.
- **A oneof set twice:** last wins, one wrapper.
- **Out-of-order records.**
- **The depth boundary off by one.**
- **The `Header`-set-but-empty case.**
- **A nil element in a repeated message:** excluded by the predicates.
- **`Physical` and the unmodelled fields:** forgotten consistently.
- **Size caches written by Marshal:** unobservable to Go code outside the package, and outside the
  model by design.
