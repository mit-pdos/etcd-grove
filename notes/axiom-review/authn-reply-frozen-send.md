# Axiom review: `pbAuthenticateResponseT_reg` with the frozen `send` (#81 R-W D10, `9a55a953db`)

2026-12-05, helper s10a of grpc track lead 10 (#81), non-author reviewer. Read-only worktree
`/shared/etcd-grove-wt/grpc-l10rv` at `9a55a953db`; no Lean run (no gap found to build a counterexample on);
Go evidence in `notes/axiom-review/authn-reply-frozen-send/` (`authn_test.go`, output `test.out`; its `go.mod` replaces etcd's api by the pinned checkout `.lake/go-src/etcd/api`, relative to the repository root).

## The claim

The trusted registration `pbAuthenticateResponseT_reg` (`Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:682`)

    grpcRepModelOf GF etcdserverpb.AuthenticateResponse.ty = some pbAuthenticateResponseT

makes `pbAuthenticateResponse` (`Proof/go_etcd_io/etcd/client/v3/InvClientAuth.lean:101`) the one model of the
Go type as a unary reply. The grpc transport's generic axioms read the registry: `grpc.Server.Serve.wp_proof`
(through `grpcServes`/`grpcRunOkMd`: a handler's success post `Rep.send resp m' ∗ Φ m'`, `grpcMethodOkMd`,
`InvGrpcBase.lean:759-780`, is handed to grpc, which marshals the reply and delivers `Φ m'` to the attempt),
`grpcInvokerOk`'s attempt (`InvGrpc.lean:858-880`: success gives `Rep.recv out m' ∗ Rep.recvOwn out m'` on the
caller's `out`, of which it took `Rep.own out`), and `grpcRepliesBounded` (`InvGrpcRun.lean:207`). What it must
prove is `ProtoMsgT.RepSat` (`pbAuthenticateResponseT_repSat`, proved).

`9a55a953db` changes only `send`:

- before: `∃ v : AuthenticateResponse, r ↦ v ∗ ⌜v.Token' = t ∧ v.unknownFields' = slice.nil⌝` (owned, nothing of
  the `Header`'s cells);
- after: `∃ c : AuthenticateRespC, authenticateRespRoC r c ∗ ⌜c.token = t ∧ c.uf = []⌝`, i.e. `r ≠ null`, the
  `Header` and `Token` fields `↦□` with the header frozen (`hdrRoC`: its five fields `↦□`, its own `pbMsg`) or
  nil, the outer `pbMsg` (`state`/`sizeCache` in protobuf's invariant `pbCacheInv` with the size-cache flag,
  `unknownFields ↦□ us ∗ us ↦*□ []`), all persistent.

`recv` (`r ≠ null ∗ Token ↦□ t`), `recvOwn` (`True`), `tree` (`Token` only), `blank`, `own` are unchanged.

In words, the trusted claims about a reply `r` with `send r t`, sent by a grpc-go v1.84 server with protobuf-go
v1.36.12 (etcd's pins, `api/go.mod:13-14`, fork `d60ae0595`):

1. grpc's send of `r` needs no more than read access to the visible fields of both levels and atomic access to
   the hidden `state`/`sizeCache` cells (no ownership), and it is safe while other goroutines read `r` (or size or
   marshal it) concurrently, and after the handler keeps `r` (the `send` is persistent: one `r` may be the reply
   of several calls);
2. the bytes grpc sends decode, on the client, into the caller's `out` with `Token = t` (`recv`), whatever the
   header (nil or frozen) and whatever the size caches held before the freeze;
3. nothing of this is vacuous: `send` is satisfiable, and false at `null`.

## Attacks tried

**A1, too little ownership for the marshal (does grpc write the reply?).** grpc-go v1.84 runs a unary handler
through `wrapUnaryHandler` (`server.go:1280-1288`) → `serverStream.SendMsg(reply)` (`stream.go:1808`) →
`prepareMsg` (`stream.go:1842,1984`) → `encode` → `codecV2.Marshal` (`encoding/proto/proto.go`): `proto.Size(vv)`
then `MarshalOptions{UseCachedSize: true}.Marshal/MarshalAppend`. protobuf-go's only writes are the size caches,
`atomic.StoreInt32` (`internal/impl/encode.go:66-67,118-128`, `cacheStore`'s two cases: `size+1`, or `0` above
`MaxInt32-1`), and the `MessageState`'s atomic message-info pointer; neither level's visible fields nor the
unknown fields are written. The tracing (`LazyLog(&payload{sent: true, msg: m})`, `stream.go:1814`) and a stats
handler's `OutPayload` keep `m` only to read it later, which a frozen message allows (better than the old owned
text, whose ownership grpc's later read would have contradicted had the handler kept writing). Binary logging
copies the bytes (`stream.go:1876`). **Fails**: grpc needs exactly what the new `send` gives.

**A2, a stale size cache (UseCachedSize reading a size computed before the freeze).** The flag-unset invariant
admits any `sc`, so a reply sized while owned (e.g. `Header` nil, or a shorter token, or header fields changed
afterwards) reaches grpc with stale caches at both levels. The codec's `proto.Size` (no `UseCachedSize`)
recomputes and stores both levels first (`sizePointer` → `sizePointerSlow`, nested sizes with the same options),
then the cached marshal reads the fresh values; a concurrent writer can store only the size of the same frozen
content. Go: `TestFrozenStaleNestedCache` (sizes, then writes `Header.Revision`, `MemberId`, a longer `Token`,
then serves 1600 calls with concurrent `Size`/`Marshal`): every decoded reply is right. **Fails.**

**A3, concurrent readers and marshals of the frozen message.** Four goroutines read `Token`/`Header` fields and
call `proto.Size`/`proto.Marshal` in a loop while 32 clients × 50 calls are served the same object.
`go test -race` (go1.27.3): clean, no panic, every client's `Token` the frozen one. **Fails.**

**A4, one reply sent by many calls (the `send` is persistent).** Same test: one `*AuthenticateResponse` is the
reply of 1600 concurrent calls. Real grpc marshals each read-only. **Fails.**

**A5, nil `Header`.** `optHdr ph none` is `ph = null`; protobuf-go skips a nil message field. `TestFrozenNilHeader`
(1600 calls, `-race`): client `Header == nil`, `Token` right. **Fails.**

**A6, unknown fields overriding `Token` on the client** (the old text's reason for `unknownFields' = slice.nil`,
the Freeze review's A2). The new text pins `c.uf = []` and `pbMsg` ties the real field to it
(`unknownFields ↦□ us ∗ us ↦*□ []`: nil or empty non-nil, both encode nothing, `getUnknownBytes`). The header's
own unknown fields (any `ufWire respHeaderSchema` bytes) are inside the header's length-delimited record and
cannot reach field 2. **Fails.**

**A7, `recv` against the real decode.** The client's codec `proto.Unmarshal` resets `out` first
(`proto/decode.go:61,95`, `*x = AuthenticateResponse{}`) and decodes `Token` by copy; the client's object is never
the server's (the test checks `out != resp`, and writes `out.Token` afterwards). `recv` claims only `out ≠ null`
and `Token ↦□ t`: true; the decoded `Header` (a fresh message in Go) is not claimed, and `RepSat`'s store writes
only `Token`. Unchanged by the diff. **Fails.**

**A8, a reply grpc cannot marshal.** An invalid-UTF-8 token: `send` admits it (as the old text did). Go
(`TestInvalidUTF8Token`): no panic; the client gets `Internal`, desc `grpc: error while marshaling: string field
contains invalid UTF-8`, a `*status.Error` that is neither in `refusalDescs` nor in `handlerDescs`, so every
conjunct of `grpcInvokerOk`'s error arm holds; the `Φ m'` is lost, which only weakens. Not new, not exploitable.
(etcd's tokens are ASCII: simple tokens and JWTs.)

**A9, the size bound.** `wireLen` stays the default `grpcMsgMax`, so `grpcRepliesBounded` cannot be met through
this model and `Serve` needs `grpcRepliesFit`; unchanged by the diff.

**A10, vacuity.** `send` is satisfiable: the backend proves it from real code (`apply.authenticateResp_roC`,
`newHdr_freeze`, `adminResp_pbMsg`, `pbMsg_alloc`), from the last write of `applierV3backend.Authenticate`
(`apply/backend.go:157-163`: `resp.Header = a.newHeader()`; `auth/store.go:362` a fresh literal;
`v3_server.go:870-921` and `v3rpc/auth.go:59-65` return it untouched, no `hdr.fill` on this method). `send null
⊢ False` is proved (`r ≠ null` in `authenticateRespRoC`). `RepSat` threads `send` back unchanged and derives
`recv` from `own` and the store alone, so a false `send` would not have made `recv` arbitrary anyway, and `recv`
did not change. **Fails.**

**A11, aliasing the client's `out` with a frozen reply in one process.** To call the invoker the caller gives
`Rep.own out` (`out ↦ v` at 1), which cannot coexist with `Token ↦□` of the same object; and grpc decodes into a
distinct object (no non-marshalling in-process transport under `dialOptsAt`). **Fails.**

**A12, cross-world and duplicate registrations.** The change adds no law with a pure conclusion about an opaque
function of a location (the new predicates are `↦□` cells, `inv`, pure facts about `c`; `cells_agree` is a
proved lemma). There is one registration of `AuthenticateResponse.ty` in the tree (grep of every
`grpcRepModelOf … AuthenticateResponse`), so the opaque registry is not equated to two models. **Fails.**

**A13, a `MessageState` of another type.** Only a whole-struct copy of the same type (needs ownership, before
the freeze) or `unsafe` can put a message-info pointer into `state`; same type, same `MessageInfo`. **Fails.**

## Supporting evidence

The restated codec model `pbAuthenticateResponseU` (F6 of the same commit) proves, with no new axiom, that a
sender holding the same frozen message (`PbHold.frozen`) meets `CodecAtE authenticateRespEncU`
(`AuthMsgCodec.lean:648`, linked in `AuthMsgCodecOkLinked.lean:63`): the codec's proof that the phase-7 W3 route
will use marshals exactly this `send`. The precedent `pbRangeResponse.send` (`rangeRespMsg`,
`InvKVConn.lean:692`) is frozen the same way.

## Not tried

- A Lean counterexample (no gap found that a Go program reaches); no VM build was run.
- grpc's server with a custom codec, compression or a stats handler that writes the payload: outside etcd's
  configuration and the existing bounds of `Serve`'s axiom (`notes/axiom-review/s2-interface.md`,
  `grpc-statshandler.md`), and none of them writes the message under protobuf-go v2.

## Verdict

**Survives.** The new `send` is true of grpc-go v1.84 with protobuf-go v1.36.12: the transport reads the reply's
visible fields and writes only the two levels' size caches and message states atomically, with the value the
frozen content fixes, which is what `pbCacheInv` admits; concurrent readers, a shared reply, a nil header and
stale pre-freeze caches all behave as claimed (`go test -race`, 4 tests PASS). It is not stronger than the old
text in any way that admits a panicking program: it asks the handler for more (the header's cells, which the old
text let the transport read without owning) and gives grpc less (no ownership, which the marshal never needed).
`recv` still matches the client's decode. No Go bug, no false axiom found.

