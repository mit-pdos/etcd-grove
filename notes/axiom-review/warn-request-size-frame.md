# `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` frame the reply's size caches; `proto.Marshal` at `KeyValue` ignores unknown fields (grpc lead 8 s8w, 2026-12-05)

Found by the reply-producer survey of #81 (`PRODUCERS.md` §5, F1 and F2, in the grpc track's scratch notes),
confirmed here by reading the Lean proofs and the pinned code (etcd at the fork's pin, protobuf-go v1.36.12). No Lean
counterexample was built (below, "Why no counterexample").

## F1: `txn.WarnOfExpensiveRequest.wp_proof`, `txn.WarnOfFailedRequest.wp_proof`: **false as stated; fixed 2026-12-05 (route R-W, below)**

**The axioms.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOf{Expensive,Failed}Request.lean`: for any
`resp : GoInterface`, from `isPkgInit txn ∗ zapLoggerOk lg ∗` the stringer, the call returns. Nothing is taken for
`resp`.

**What Go does.** `txn/util.go:29-50`: if `!isNil(respMsg)` (Expensive: only when the call was slower than
`warningApplyDuration`, which no proof can rule out; Failed: always), `proto.Size(respMsg)`. protobuf-go's
`sizePointerSlow` (`internal/impl/encode.go:118-129`) stores the size into the message's `sizeCache` with
`atomic.StoreInt32`, and recurses (through the codec's field functions) into every non-nil sub-message, storing
theirs: for etcd's replies, the reply, its `Header`, and the nested messages (`PrevKv`, `Kvs[i]`, `Responses[i]`
and their replies). `ProtoReflect` (generated) stores the message info into a fresh message's `state`.

**Who frames those cells across the call.** The callers are the three proofs of `uberApplier.dispatch`
(`apply/uberApplier__dispatch.lean`, `apply/DispatchKVL.lean`, `apply/DispatchAdmin.lean`), in the deferred
metrics (`ok_path`/`err_path`, `wp_apply hWER $$ [Hs1]`, `wp_apply hWFR $$ [Hs2]`): only the fresh stringer is
passed, so everything else in the context (the joined `Hpost`, which holds the reply's view) is framed.

| reply (dispatch arm) | what the proof holds of it at the defer | whole-struct points-to framed? |
|---|---|---|
| Compaction (`uberApplier.dispatch.wp_proof`) | `cmpRespOk rp` (`apply/Chain.lean:2138`): `rp ↦ cv ∗ cv.Header' ↦ hv`, owned | **yes**: both structs, `state'`/`sizeCache'` included |
| Authenticate (`dispatch.wp_admin`) | `AdminReq.result`'s `authnOut` (`apply/AuthStepsX.lean:1424`): `rp ↦ v ∗ ⌜v.unknownFields' = nil⌝ ∗ tokIssued γa v.Token' name`; carried out as `authnAnsM` (`ReqOn.lean:306`) | **yes**: the reply struct (its header is not kept) |
| Put, DeleteRange, Range, Txn | `putAnswerIs` etc.: field-wise `↦□` of the program fields (`putResponseIs`, `kvIs`, `responseOpIs`, ...) | no (cells dropped at allocation) |
| LeaseGrant, LeaseRevoke | `grantRespIs`, `revokeRespIs`: field-wise `↦□`, the header's ids (`respHdrOwn`) | no |
| AuthEnable, UserAdd, RoleAdd, UserGrantRole, RoleGrantPermission, the other admin replies | `⌜err = nil → r ≠ null⌝` only | no |
| cluster setters, `DowngradeVersionTest` | `resp = nil` | n/a |
| LeaseCheckpoint, Alarm (not admitted, `rqOk`) | nothing | n/a |

So the frame rule keeps `rp ↦ cv` (Compaction) and `rp ↦ v` (Authenticate) unchanged across a call that, in Go, may
write `rp.sizeCache` (and `rp.state`, and the Compaction header's `sizeCache`). The triple is false as stated. Only
`WarnOfExpensiveRequest` is reached with an owned reply: `WarnOfFailedRequest` runs only when `!success`, and both
owned replies come with `err = nil` (their error arms have `rp = null`, a typed nil, which `isNil` skips). The
generic statement of `WarnOfFailedRequest` is false the same way (any caller may frame a reply's cells).

**Not a Go bug.** No etcd code reads `sizeCache`/`state`; only protobuf's runtime does, and it tolerates any value
(`sizeCache` is a cache it recomputes; `state` is set idempotently to the same message info).

**Why no counterexample.** A refutation needs a program whose behaviour depends on the cell `Size` wrote while the
proof holds its old value: only code of package `etcdserverpb` (or protobuf's runtime) reads the cells, and no axiom of
this repository reads them for a `CompactionResponse`/`AuthenticateResponse` (`MarshalOptions{UseCachedSize}` has no
spec at these types). The falsity is semantic (a store to a cell the triple does not own), the kind
`proto-size-wrap.md` and `proto.Size.spec`'s header call "not modelled".

**Why not fixed here.** A true triple must own, for whatever `resp` is, the runtime cells of every message `Size`
writes (the reply, its header, the nested messages), and give them back with unknown values; `resp` is an interface
reaching the defer at every reply type of the table. The candidate statement (for the review of R-W):

```
pre:  … ∗ txn.warnRespRt resp
post: txn.warnRespRt resp
txn.warnRespRt resp :=  ⌜resp = nil ∨ resp is a typed nil pointer⌝
                      ∨ ∃ T l, ⌜resp = interface.mkOk (PointerType T) #l ∧ l ≠ null⌝ ∗ <the runtime cells of l and of
                        every message reachable from it, owned> (or, under R-W, the persistent `pbMsg T l _` witness)
```

What each caller has:

- Compaction: has the cells (`cmpRespOk` owns both structs; its `∃ cv, ∃ hv` re-packs after the call).
- Authenticate: has the reply's cells (`authnOut`'s `∃ v`, re-packable keeping `Token'` and `unknownFields'`), **not the
  header's**: they are dropped inside `applierV3backend.newHeader` (its post `apply.hdrFields h`: the four ids only),
  so the header part needs `newHeader`'s post to give them (R-W's D3).
- Put/DeleteRange/Range/Txn (and their KeyValues and nested `ResponseOp`/`TxnResponse`/headers), LeaseGrant/Revoke
  (header via `newHeader`), the admin replies (`auth.respOk` keeps only `Header ↦ h`; `newHeader` again): **cannot**;
  the cells are dropped at allocation (`put.lean`, `deleteRange.lean`, `asembleRangeResponse.lean`,
  `newTxnResp.lean`, `executeTxn.lean`, `applierV3backend__newHeader.lean`, the `authStore` literals). Each needs
  R-W's definitions D1-D9 (`PRODUCERS.md` §3).

A spec that asked for the cells only at the two owned types (and nothing elsewhere) would stop the two framings found,
but would still be false at every other type (a caller may hold a `PutResponse` whole), so it was not made: per the
brief, F1's fix stops here and waits for route R-W, under which the cells are in `pbMsg`'s invariant before the
defer and the triple can take the persistent witness.

## F2: `proto.Marshal.wp_proof` (`KeyValue`): **false as stated; fixed**

`Spec/google_golang_org/protobuf/proto/Marshal.lean`: for any `x : mvccpb.KeyValue` at `p` matching `kv` on its six
program fields, `Marshal` returns `kvEncode kv` of length at most `key + value + 128`, and `p ↦ {x with sizeCache' :=
sc}`. Two claims were false:

- **unknown fields**: `x.unknownFields'` was unconstrained, but `marshalAppendPointer` appends the unknown bytes after
  the known fields (`internal/impl/encode.go`, `getUnknownBytes`), so with any the output is not `kvEncode kv` and the
  length bound fails (audit's row: "suspect (low)");
- **`state'` kept**: the generated `(*KeyValue).ProtoReflect` stores the message info in `x.state` when it is unset,
  which is the case for every fresh literal (both callers'), while the post kept `state'` unchanged.

Fix (ledger 2026-12-05): the precondition's pure conjunct gains `x.unknownFields' = slice.nil`; the post gives
`∃ st sc, p ↦ {x with state' := st, sizeCache' := sc}`. The callers, `storeTxnWrite.put` and `storeTxnWrite.delete`
(`&mvccpb.KeyValue{…}` literals, `unknownFields'` the zero slice), discharge it by `rfl` and re-pack `mvcc.kvPtrIs`,
which already quantifies `st`. Unreachable before the fix (only fresh literals are marshalled), so no result changes.

## Self-check of the fixed `proto.Marshal.spec` (`axiom` skill, attempts)

- *Unknown bytes*: excluded by the premise.
- *Error return*: `KeyValue` has no `string` field (no UTF-8 check) and no required field (proto3): `Marshal` cannot
  fail; the post's `nil` error holds.
- *Non-determinism*: no map field, so the encoding is a function of the six fields (`kvEncode`, opaque, of `kv`).
- *Length*: six fields, each at most a one-byte tag and a 10-byte varint, plus the two byte fields' bytes: at most
  `66 + key + value`; zero-valued fields are omitted (only shorter).
- *Allocation panic*: `growcap`/`make` of the size: the key and the value are slices in memory, the size at most their
  sum plus 66; no `maxAlloc` is reachable without the slices themselves being larger.
- *Concurrent readers*: the key and value are only read (`dqk`, `dqv`); the cells written (`state`, `sizeCache`) are in
  the owned `p ↦ x` and given back existentially.
- *nil message*: `p ↦ x` implies `p ≠ null`.

No attack succeeded. F1's candidate is not a statement yet (it waits for R-W), so it was not attacked.

## F1's fix: the decision and its progress (grpc lead 8 s8r, 2026-12-05)

**Decided** (coordinator-E, #81 7430111726, on `WARN-FIX.md` of the grpc track's scratch notes): both Warn specs
gain a lent `P`: pre `… ∗ P ∗ (⌜resp = nil⌝ ∨ ∃ T l, ⌜resp = *T l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp P))`, post `P`
(the shape of the proved `WarnOfExpensiveReadOnly{Range,Txn}Request.spec`). The callers' `sizeOk` per reply type:
the admin replies and `Authenticate` frozen in the backend (`roC`, by the proved `proto.SizePb`; D9 covers all 11
admitted admin kinds); the replies whose header the gRPC layer's `fill` writes later (Put, DeleteRange, Range, Txn,
Compaction, LeaseGrant, LeaseRevoke) by **proved** size variants over the header lent (W-b), no new trusted clause.
The Warn text changes last, with `dispatch`'s three proofs.

**W-b, done** (branch `grpc-s8r/2026-12-05`): `pbCacheSt_store_lent` (`proto/PbCacheLent.lean`: a size store by a
caller holding a level's fields lent keeps the flag's claim); `ResponseHeader.PbModelSize.specLent` (`hdrLent`:
ids and `Revision` at their own fractions); `X.PbModelSize.specHdrLent` for `PutResponse` (`putRespLent`,
`PbPutResponseLent.lean`) and `CompactionResponse`, `LeaseGrantResponse`, `LeaseRevokeResponse`,
`DeleteRangeResponse`, `RangeResponse` (`PbReplyLent.lean`), and `TxnResponse` (`txnRespLent`,
`PbTxnResponseLent.lean`; its elements frozen, by `ResponseOp.PbModelSize.spec`; s8r2), all proved and closed
(`ReplyLentLinked.lean`). **`sizeOk` per reply type** (s8r2, `txn/WarnSizeOk.lean`): `sizeOk_of_modelSize`
(generic), `sizeOk_roC` (a frozen `PbCodecOk` reply, by `proto.SizePb.spec`), `sizeOk_xLent` for the seven lent
replies. **D3** (s8r2, ledger 2026-12-05): `applierV3backend.newHeader.spec`'s post gains the header's `pbMsg`.
**Left**: the bridges from each R-W view (with its owned header ids) to `xLent`/`roC`; the R-W definitions D1-D2,
D4-D11 and their allocation sites (the KV replies need T1 first: the trusted `proto.Unmarshal` (KeyValue) post
must own the unknown fields' bytes, or no mvcc `KeyValue` can be frozen); the Warn text and `dispatch`.

**Follow-up (recorded per the decision)**: the same variants prove `proto.Size.spec`'s clauses 2 (a `RangeResponse`
whose header ids are lent: `rangeRespLent`) and 3 (a read-only `TxnResponse`, with `TxnResponse.specHdrLent`), and
clause 1 (a `PutRequest`) through its instance's `PbModelSize`; once the R-W views carry the witnesses, the axiom
`proto.Size.wp_proof` (`Proof/google_golang_org/protobuf/proto/Size.lean`) can be retired in favour of those proofs.

## F1 fixed (grpc lead 10 s8r11, 2026-12-05)

The decided text is in both specs (ledger 2026-12-05, "the Warn specs' reply lent with its `Size` triple and the
stringer's decoded request"): pre `… ∗ P ∗ (⌜resp = nil⌝ ∨ ∃ T l, ⌜resp = *T l⌝ ∗ (⌜l = null⌝ ∨ txn.sizeOk resp
P))`, post `P`. `dispatch`'s three proofs (`uberApplier.dispatch.wp_proof`, `wp_kvL`, `wp_admin`) lend, after the
join, what their result holds of the reply (`apply/WarnLend.lean`): `warnLend_ans` from `dispatchAnswer` (and
`revokeAnsR` for a revocation) for every kind whose answer names the reply (`warnKind`: put, delete, range, txn,
compaction, revocation, the cluster setters, the twelve admin kinds), `warnLend_grant` from `grantRes`,
`warnLend_admin` (`DispatchAdmin.lean`) for `Authenticate` from `adminDone`'s `authnOut`; the reply's way back is
the lent view's wand, so nothing of the reply is framed across the call. The size triples are one law
(`apply.warnLend.law`: `proto.SizePb`, the seven `PbModelSize.specHdrLent`, thirteen `PbCodecOk`), discharged in
`WarnLendLinked.lean` from proofs only (`#print axioms`: Lean's three). Every admitted kind's error reply is a typed
nil or a lent view: the admin error arm since `adminRespRo`'s `resp = null` (ledger 2026-12-05, coordinator-E
7435036923 (d)), the grant's and revocation's since D7's extension (7434714421 (c)). The early returns (cluster
setters, `DowngradeVersionTest`, `!shouldApplyV3`) pass the nil interface. Non-author review of the text:
[warn-fix-review](warn-fix-review.md) (the `resp` part survives; it found F5).

## F5: the stringer premise (found by s9v, `warn-fix-review.md`; fixed with F1, coordinator-E #81 7433908807)

**False as stated (Go-side refutation; Lean triple not built).** Both functions evaluate
`InternalRaftStringer.String()` eagerly (`util.go:49`, `:98`), which dereferences the request's nested elements and
oneof payloads without nil checks (`api/etcdserverpb/raft_internal_stringer.go:122, :149, :172`). The premise (B4b,
`notes/audit.md`) asked only `p ≠ null` of the request: `&InternalRaftRequest{Txn: &TxnRequest{Success:
[]*RequestOp{nil}}}` meets it and panics (s9v's Go tests, copied to
`nonissues/etcd-internal-raft-stringer-nil-nested/`). Not an etcd bug: `dispatch` stringifies decoded requests
(`nonissues/etcd-internal-raft-stringer-nil-nested.md`).

**Fix (in the same commit as F1's).** The stringer conjunct gains the request's decoded view, read-only: `… ∗ sp ↦
InternalRaftStringer.mk p ∗ ∃ rq, apply.internalRaftRequestIs p rq` (persistent; every field of the request `↦□`, and
its nested requests their `*Is` views, which describe decoded messages: no nil element, no nil oneof payload).
`dispatch` holds it of its request (`irrWrapperIs`'s `internalRaftRequestIs ip rq`) and passes it at each call; it
is not consumed. It also covers the read side of the semantic gaps s9v noted (`String()` reads fields the old
triple took no permission for).

**Left (recorded): the store of message info into each nested message's `state`** by the generated `String()`s that
`InternalRaftStringer.String` reaches (`as.Request.Header.String()`, `c.String()`, ...): only protobuf's runtime reads
`state`, as F1 said of `sizeCache`; the view does not carry the nested messages' `pbMsg` witnesses. **Retirement
path:** a proved spec of `InternalRaftStringer.String` over `internalRaftRequestIs` (with the nested messages' `pbMsg`
in the view, as R-W did for the replies), and then the two functions proved over the model, as unit P4 proved
`WarnOfExpensiveReadOnly{Range,Txn}Request` (the spec would take `txn.stringerOk req` like those): the two axioms
retire.

## F7: the request's unknown fields (found by s10c's final-text check, `warn-fix-review.md`; **false; fixed 2026-12-05**)

**False as stated, on `lean` and in the F1/F5 text (Go-side refutation; Lean triple not built).** The pre's request
view `apply.internalRaftRequestIs p rq` (F5) constrains no message's hidden `unknownFields`, and `String()` formats the
request, its header and nested `Compare`s/`RequestOp`s with prototext's `Format` (`EmitUnknown`), whose
`marshalUnknown` panics on malformed bytes. `p := &InternalRaftRequest{}; p.ProtoReflect().SetUnknown(RawFields{0x80})`
meets every premise and panics in both functions (Go tests:
`nonissues/etcd-internal-raft-stringer-nil-nested/unknown_test.go`). The pre also grants no read access to any
level's `unknownFields` (a concurrent `SetUnknown` is a race the axioms allow). Building the Lean triple needs a spec of
`SetUnknown`, which nothing has; the claim is false of a real Go program all the same. Not an etcd bug: `proto.Unmarshal`
keeps only well-formed unknown fields and `dispatch` stringifies decoded requests
(`nonissues/etcd-internal-raft-stringer-nil-nested.md`).

**Fix direction (to decide, coordinator-E #81).** The decoder's post (`irrDecSt p c`) holds every level's unknown
fields `↦* c.uf`, and the apply thread already establishes `irrUfValid c` (each level's unknown fields parse as protowire
fields) when it converts the decoded message (`apply.irrDecSt_is`, `IrrDecoded.lean`): the Warn pre would also take the
decoded content's unknown fields, read-only and well-formed (`∃ c, <every level's uf ↦*□> ∗ ⌜irrUfValid c ∧ irrOfC c =
rq⌝`), carried by `dispatch` from the decode; or the retirement path above (`txn.stringerOk req` from a proved
`InternalRaftStringer.String` spec over the decoded content).

**Fixed (grpc lead 10 s10f, 2026-12-05; coordinator-E #81 7436185886; ledger 2026-12-05, "the stringer's request also
with its unknown fields at every level").** The first direction: both specs' stringer conjunct is now `… ∗ ∃ rq,
apply.internalRaftRequestIs p rq ∗ apply.irrUfIs p rq`, where `apply.irrUfIs p rq := ∃ c, EtcdPb.irrUfRo p c ∗
⌜irrUfValid c ∧ irrOfC c = rq⌝`: the decoded content `c`, every level's unknown fields read-only at `c`'s bytes
(`irrUfRo`, `etcdserverpb/PbIrrUf.lean`: the request's own and each sub-message's tree, a transaction's comparisons and
operations recursively, the checkpoints, options, permission and attributes; each level `pbUfRo`, protobuf's `pbMsg`'s
middle conjunct), well-formed at every level's schema (`irrUfValid`). Every level, not the branch-dependent subset
`String()` formats (the default branch formats the whole request). The decoder gives it: `apply.irrDecSt_is` persists
each level's unknown fields as it consumes the decoding state (the etcdserverpb elimination laws now return them; the
frozen levels through `pbMsg_ufRo`), `irrDecodeC_valid` gives `irrUfValid`; `pbutil.MustUnmarshalMessage.specIRR`'s post
carries `irrUfIs` out, `apply.Apply` puts it into `irrWrapperIs`, and `dispatch`'s three proofs pass it to both warnings.
Reach: `irrWrapperIs` reaches only four of the seven axioms of the R-W correction entry (`leaseTimeToLive`,
`rangeStream`, `NewPeerHandler_dist`, `Serve_dist`, through `apply.uberKVC`'s `Apply` triple in their pre: they claim
more), the Warn specs only themselves. It also closes the read-permission gap on the unknown fields (a concurrent
`SetUnknown` is no longer allowed: the cells are `↦□`). Still left (as F5 said): the `state` stores of the generated
`String()`s at the levels whose hidden-field invariant the view does not carry. **False again (F8, below; fixed
2026-12-05):** `irrUfRo` said nothing of an absent level, so the content `c` could disagree with memory on a level's presence
where `irrOfC` forgets it.

## F8: an absent level of `irrUfIs`'s content (found by s10g's non-author check of F7's fix; **false; fixed 2026-12-05**)

**False with F7's fix (Go-side refutation; Lean triple not built).** Found by grpc lead 10 s10g's check
(`warn-uf-final-check.md`). `apply.irrUfIs p rq := ∃ c, irrUfRo p c ∗ ⌜irrUfValid c ∧ irrOfC c = rq⌝` ties its content
`c` to the request only through `irrOfC c = rq`, and `irrOfC` forgets whether a `ClusterMemberAttrSetRequest` has its
`MemberAttributes` (`name := (m.memberAttributes.map AttrsC.name).getD []`, the same for `clientURLs`), while `irrUfRo`
constrained an absent level not at all (`optUfRo U p none := True`). So `c` may say "no attributes" of a request whose
`MemberAttributes` is a non-nil empty `Attributes` (`memberAttrSetIs` even requires it non-nil): that level's unknown
fields are then unconstrained, and `String()`'s default branch formats it with prototext. `a :=
&membershippb.Attributes{}; a.ProtoReflect().SetUnknown(RawFields{0x80})`, the request `{ClusterMemberAttrSet:
{Member_ID: 1, MemberAttributes: a}}` meets every premise and panics in both functions (`slice bounds out of range
[-1:]`, `prototext/encode.go:310`; wire type 6: `:337`; Go tests `TestF8*` in
`nonissues/etcd-internal-raft-stringer-nil-nested/f8_test.go`, at the pin, go1.27.3). The same gap, harmless, at a
`RequestOp`: `reqOpUUfRo iv none := True` let `c` say "no member" of a `RequestOp` holding an empty `RequestTxn`
(`reqOpOfC ⟨none, _⟩ = .txn [] [] []`; `txnRequestStringer` formats nothing of it). Not an etcd bug: the decoder's
content has a level exactly when its pointer is non-nil. The defect was the definition (this repository's).

**Fixed (grpc lead 10 s10h, 2026-12-05; coordinator-E #81 7436969403, option (i); ledger 2026-12-05, "an absent level pins
its pointer nil").** An absent level pins its pointer: `EtcdPb.optUfRo U p none := ⌜p = null⌝` and the oneof's
`EtcdPb.reqOpUUfRo iv none := ⌜iv = interface.nil⌝`, so `c`'s shape is the memory's at every level, wherever `irrOfC`
forgets it; the Warn specs' text and `irrUfIs` are unchanged. The decoder gives it: an absent level's pointer is nil in
its decoding state (`optDecO`, `optUaoDec`, `optGrPermDec`, `optAttributes`: `⌜p = null⌝` at `none`), and a decoded
`RequestOp` always has a member (`reqOpCOk`). Not chosen: the fallback (ii), `⌜irrRepr c⌝` in `irrUfIs` (it pins only the
presences `irrRepr` names). Reach: as F7's (the ledger entry).

**Known not covered (race class and the `state` stores).** Two classes stay outside the axioms' claim, as for F1/F5:
- *Reads with no permission.* `String()`'s default branch reads fields no conjunct gives read access to, which a caller
  may own fully and write concurrently: `CompactionRequest.Physical`, `DowngradeVersionTestRequest.Ver` (both requests are
  only `presentIs`), `AuthEnableRequest`'s and the other unread-request kinds' fields, the `RangeRequest` fields
  `txn.rangeRequestIs` omits (s10g's attack 5). A torn read of a string header could fault; s10g's `TestF9RaceVer`
  (2 000 000 calls against a writer alternating `Ver` between `""` and a 1 MiB string) did not crash. A data race the
  axioms do not exclude; F1's route R-W (read-only views of every formatted
  field) would close it.
- *Writes with no permission.* `ProtoReflect()` on every formatted message stores its `MessageInfo` into the hidden
  `state` (atomic), and the legacy wrappers of `loggablePutRequest`/`loggableValueCompare` cache in a global `sync.Map`;
  no conjunct gives those cells. Only protobuf's runtime reads them (F1's class): not accounted for.
- *Stack depth* (s10i's concern, `warn-uf-f8-check.md`'s follow-up): now covered. `String()` recurses once per nested
  transaction level, and a ≈ 1.9 M-deep transaction overflows the 1 GB goroutine stack (Perennial does not model the
  stack); since 2026-12-05 (#81 F7 follow-up, s11d) `apply.irrUfIs` also takes the decoder's depth bound
  (`∀ x, c.txn = some x → irrWTxn.marshals x`, at most protobuf-go's recursion limit less one), so the pre admits no
  request deeper than the decoder produces.
