# `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` as fixed for F1: the `resp` part survives; the stringer premise is false (grpc lead 9 s9v, 2026-12-05)

Non-author review (`axiom` skill) of the approved F1 fix. Read-only: no Lean built, nothing committed; the Go program
and its test output are in the grpc track's scratch notes (`s9v/cx/`).

## The axioms

`txn.WarnOfExpensiveRequest.wp_proof`, `txn.WarnOfFailedRequest.wp_proof`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOf{Expensive,Failed}Request.lean`), in the text approved for the
fix (`WARN-FIX.md` §1, coordinator-E's decision recorded in `notes/axiom-review/warn-request-size-frame.md`; not yet
on any branch: `origin/grpc-s8r3/2026-12-05` and `origin/lean` still carry the old text):

```
pre:  isPkgInit txn ∗ zapLoggerOk lg ∗
      (∃ sp p, ⌜req = *InternalRaftStringer sp ∧ p ≠ null⌝ ∗ sp ↦ InternalRaftStringer.mk p) ∗     -- unchanged
      P ∗ (⌜resp = nil⌝ ∨ ∃ T l, ⌜resp = *T l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P))               -- new
post: P                                                                                           -- was True
```

`txn.sizeOk m P` (`Proof/.../txn/InvWarn.lean:55`): `□ {{ isPkgInit proto ∗ P }} proto.Size #m {{ n, RET #n; P }}`.

Go at the pin (etcd `d60ae0595`): `server/etcdserver/txn/util.go:29-53` (the two), `:92-103` (the generic logger),
`:105-107` (`isNil`); `api/etcdserverpb/raft_internal_stringer.go:30-73` (`InternalRaftStringer.String`) and its
helpers `:82-187`; caller `server/etcdserver/apply/uber_applier.go:94-103`. zap: `zapLoggerOk` is a `zap.NewNop()`
logger (`Spec/go_uber_org/zap/Defs.lean:43-71`).

## Verdict

- **The F1 fix (the `resp` part): survives.** Every attack on `P`/`sizeOk`/the `resp` disjunction failed (below).
- **The axioms as a whole: refuted on the Go side (missing premise; Lean triple not built).** The stringer premise,
  unchanged from B4b (`notes/audit.md` row 439), asks only `p ≠ null` of the request, but
  `InternalRaftStringer.String()`, which both functions call eagerly (`util.go:49`, `:98`, argument evaluation, so even
  with a nop logger), dereferences nested pointers of the request that may be nil. Not a bug of etcd (below).

## The counterexample (Go)

`s9v/cx/cx_test.go` (a module replacing etcd's `api`, `server`, ... by `.lake/go-src/etcd`, the pin), run with
`GOTOOLCHAIN=go1.27.3` (`etc/goose.py`'s `GO_TOOLCHAIN`), each test alone, every run:

| test | request (`p`, non-nil) | call | Go |
|---|---|---|---|
| `TestWarnFailedNilOp` | `&InternalRaftRequest{Txn: &TxnRequest{Success: []*RequestOp{nil}}}` | `WarnOfFailedRequest(zap.NewNop(), time.Now(), &InternalRaftStringer{Request: p}, nil, nil)` | nil dereference, `raft_internal_stringer.go:122` (`as.Op.Request`) |
| `TestWarnFailedNilPut` | `Success: []*RequestOp{{Request: &RequestOp_RequestPut{}}}` | same | nil dereference, `:172` (`request.Key`, `NewLoggablePutRequest(nil)`) |
| `TestWarnFailedNilCompareValue` | `Compare: []*Compare{{TargetUnion: (*Compare_Value)(nil)}}` | same | nil dereference, `:149` (`cv.Value`) |
| `TestWarnExpensiveNilOp` | as the first | `WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), …, nil, nil)` (`time.Since(now) > d` always) | nil dereference, `:122` |
| `TestWarnFailedOk` (control) | a well-formed put in a txn, `resp` a `*PutResponse` | both | `ok` |

Every premise of the new text holds in each panicking case: `lg = zap.NewNop()` (`zapLoggerOk`, by `NewNop`'s proved
spec), `req` a fresh `&InternalRaftStringer{Request: p}` with `p ≠ null` (the allocation gives `sp ↦ mk p`),
`P := True`, `resp` the nil interface (first disjunct), any `err`. The Lean triple is a single `wp_apply` of the spec
after the allocations; it was **not built** (read-only brief), so this is a Go-side refutation in the sense of
`notes/audit.md`'s "Lean not built" rows. The old text is false the same way (the stringer part is unchanged).

**Not an etcd bug.** `dispatch` stringifies requests decoded from raft entries (`Unmarshal` never yields a nil
element of a repeated message field, nor a oneof wrapper with a nil payload, nor a typed-nil oneof wrapper), and
`dispatch`'s proof holds `internalRaftRequestIs p rq` (`apply/InvRequest.lean:529-534`, inside `irrWrapperIs`).
`InternalRaftStringer` is an exported type of `etcdserverpb`, so a `nonissues/` entry (precondition etcd meets, not
documented) is the right record if the lead wants one.

**Proposed restatement (not applied).** Replace the stringer conjunct by the siblings' `txn.stringerOk req`
(`InvWarn.lean:43`, as `WarnOfExpensiveReadOnly{Range,Txn}Request.spec` take it), with `dispatch` obtaining it for
`&InternalRaftStringer{Request: p}` from what it holds of `p` (`internalRaftRequestIs p rq`, read-only): a proved or
trusted `InternalRaftStringer.String` triple over a decoded request (the SpecPlan has its shape:
`repair-grpc-v3rpc.md`, "a stringer for `InternalRaftStringer`", `stringerAt` from `Proto.msgAt InternalRaftRequest.ty
r DFrac.discard c`). Minimal alternative: keep the conjunct and add a pure/persistent "decoded shape" premise on `p`
(no nil element in `Compare`/`Success`/`Failure`, recursively through nested `RequestTxn`; no nil oneof payload),
which `internalRaftRequestIs` should give. Either way it also fixes the two gaps below for the request side. Needs a
ledger entry and coordinator-E's OK (a trusted statement).

**Related semantic gaps of the same stringer (not refutable by a program; F1's class, request side).**
`String()` reads every field of the request it walks with no permission in the pre (a concurrent writer is a race the
axiom allows), and the generated `String()`/`ProtoReflect()` of the messages it formats (`as.Request.Header.String()`,
`c.String()`, `as.Op.String()`, the default `as.Request.String()`) store the message info into each message's `state`
(`raft_internal.pb.go:51-61`, `StoreMessageInfo`), a cell the triple does not own. As F1 said of `sizeCache`, only
protobuf's runtime reads `state`, so no counterexample; a `stringerOk` route over read-only views with the `pbMsg`
witnesses (R-W's vocabulary) closes both.

## Attempts on the F1 part (each failed)

1. **`resp` a non-pointer `proto.Message`** (a struct with value-receiver `ProtoReflect`; a named map/slice/func/chan
   type with the methods). `isNil` would call `reflect.ValueOf(msg).IsNil()` (`util.go:106`), which panics on a struct
   kind. Excluded: the pre's disjunction admits only the nil interface or a `*T` (`PointerType T`); a map/slice/chan/
   func value is neither (and `IsNil` would not panic on those anyway). A named pointer type cannot carry methods, so
   every `*T` reaching `proto.Message` is `PointerType T`, Ptr kind: `IsNil` is defined.
2. **Typed nil of a non-pointer kind**: not admitted (above); typed nil `*T` (`l = null`): `IsNil` true, `Size` not
   called, `P` untouched. Matches `txn.isNil.spec`.
3. **Nil interface**: `msg == nil` short-circuits (`:106`), no reflect, no `Size`.
4. **`P` that does not cover what `Size` reads/writes**: `P` is whatever the caller's `sizeOk resp P` triple takes;
   if that triple is true, `Size` needs nothing outside `P` (plus `isPkgInit proto`), so framing the rest is sound.
   A `sizeOk` true of the model but not of protobuf-go is the `Size` model's/`proto.Size.spec`'s fault
   (`TrustedCode`'s `Size.impl` → `PbModelSize`; `Spec/google_golang_org/protobuf/proto/Size.lean`), not this axiom's.
   The Warn text says nothing about protobuf, which is the point of the fix.
5. **`sizeOk` for one message, `resp` another**: impossible: the pre names `txn.sizeOk resp P` of the same `resp` the
   call passes, and `util.go:35,43` pass `respMsg` to `proto.Size` unconverted (static type `proto.Message` both).
6. **`Size` panicking on a malformed message** (typed-nil oneof wrapper, nil list element): a `sizeOk` asserting no
   panic would be false, and its falsity belongs to the `Size` triple that produced it.
7. **Concurrent writers / readers**: `P` is held by the call for its duration; whatever another thread holds is
   disjoint from `P`, so a race on the cells `Size` touches is excluded exactly as far as the `Size` triple excludes it.
8. **`time.Since` early return** (`:30`): returns before `isNil`; post `P` = the lent `P`. Fine. `d` negative forces the
   slow path (used above); no claim depends on `d`.
9. **Two calls in a row** (`dispatch`: Expensive, then Failed when `!success`, same `ar.Resp`): the first returns `P`,
   `sizeOk` is persistent, so the second has its pre. `Size` running twice is the `Size` triple's business.
10. **`isPkgInit proto`** for `sizeOk`: from `isPkgInit txn` (txn imports proto), as the P4 proofs do.
11. **`fmt.Sprintf("size:%d", int)`**, **`zap.String`/`zap.Duration`**, **`slowApplies.Inc()`** (`:102`): no panic
    for any value; unchanged from the old text.
12. **zap with the stringer/`err`**: `zapLoggerOk` is a nop logger: `Warn` encodes nothing, so `err.Error()` is never
    called (and zap's `encodeError` recovers a panicking `Error()`, `zapcore/error.go:47-62`). The stringer, however,
    is evaluated by Go before `Warn` (argument evaluation): that is the refutation above.
13. **The proved siblings**: `WarnOfExpensiveReadOnlyRangeRequest.spec` takes `P ∗ (⌜resp = null⌝ ∨ … ∗ txn.sizeOk
    (*RangeResponse resp) P)`, post `P`: the same shape (it fixes `T`, the new text quantifies it); the read-only Txn
    sibling likewise. Their stringer is `txn.stringerOk req` (a `String` triple), which is why they do not share the
    stringer gap.

Not tried: a Lean build of the counterexample; `etc/tcb-report.py --roots` (needs a build) for the results that rest on
the two axioms (they are `uberApplier.dispatch`'s callees, so every apply-path result).

## Final-text check (s10c, 2026-12-05)

Against the final text (`ed1177b056`: F5's `∃ rq, apply.internalRaftRequestIs p rq`, F1's `P`/`txn.sizeOk`): the
nil-nesting counterexamples above are closed (every set request, `Compare` and `RequestOp` is non-nil with a typed,
non-nil payload, recursively), and the reply side still survives (re-checked, plus malformed unknown fields on the
reply: `proto.Size` does not panic). **The request side is still false, by a different hole:** no conjunct constrains
the messages' hidden `unknownFields`, and `InternalRaftStringer.String()` formats the request, its header and nested
`Compare`/`RequestOp`s with prototext's `Format` (`EmitUnknown = true`), whose `marshalUnknown` panics on malformed
bytes. `p := &InternalRaftRequest{}; p.ProtoReflect().SetUnknown(protoreflect.RawFields{0x80});
txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &InternalRaftStringer{Request: p}, nil, nil)` panics
(`slice bounds out of range [-1:]`, `prototext/encode.go:310`), as do the same with the header's (LeaseGrant branch),
a `RangeRequest`'s or a `Compare`'s unknown fields, and `WarnOfExpensiveRequest` with a negative duration
(`nonissues/etcd-internal-raft-stringer-nil-nested/unknown_test.go`); every premise holds. A Go-side refutation: the Lean triple needs a spec of
`SetUnknown`, which nothing has today. Not an etcd bug (`proto.Unmarshal` validates unknown fields; `dispatch` only
stringifies decoded requests). Fix: take the request as decoded (the decoder's content, unknown fields included, or a
well-formedness conjunct on every reachable `unknownFields`, read-only), via the `txn.stringerOk` route proposed above. Recorded as F7 (`warn-request-size-frame.md`).
