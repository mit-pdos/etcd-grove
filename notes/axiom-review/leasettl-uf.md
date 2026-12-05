# T2: `EtcdServer.leaseTimeToLive.spec`, the reply's and header's unknown fields (helper s9t2, lead 9, #81). 2026-12-04

(Landed with T2 on branch `grpc-s9l/2026-12-05`, 2026-12-05: the text of §3 is the axiom's; the Go test is
`leasettl-uf-gotest/` (`uf_test.go.txt`, `go.mod.txt`: rename to run; its `replace`s point at `.lake/go-src/etcd`).)

Read-only. Repository: `origin/lean` `dfeb0e0c60` (read with `git show`). Go: etcd fork pin `d60ae0595`
(`etc/goose.py:597`, `.lake/go-src/etcd`, clean). protobuf-go **v1.36.12** (`server/go.mod:42`, `api/go.mod:14`),
source `/root/go/pkg/mod/google.golang.org/protobuf@v1.36.12` (`$PB` below). Toolchain go1.27.3 (`etc/goose.py:76`).

**Verdict: T2 SURVIVES.** Both new conjuncts hold on every Go path that returns a reply. I found no attack and
no Go bug. T2 needs no new premise: `ufWire` holds for every successful decode, so it does not lean on
`leasePeersOk`. A Go test confirms the forwarded path (§3.6).

## 1. What is there today

- The axiom: `axiom EtcdServer.leaseTimeToLive.wp_proof : EtcdServer.leaseTimeToLive.spec`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean:30`). The spec is in
  `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean`. It is listed in
  `etc/tcb-baseline.txt:4` and the collections `server.txt:27` and `v3rpc.txt:25`.
- Its success arm gives `resp ↦ w` and `w.Header' ↦ hv`. Those are the struct cells only; the struct points-to
  holds the slice header `w.unknownFields'`/`hv.unknownFields'`, not its bytes. It gives `⌜w.Header' ≠ null⌝`,
  `⌜w.ID' = v.ID'⌝` and the owned keys. **Nothing** is said of the unknown-field bytes.
- The only caller that uses it is `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseTimeToLive.lean`.
  It has two `wp_apply (hTTL …)` sites, `:125` (with `Keys`) and `:247` (without), and two destructuring
  patterns, `:128` and `:250`. Linked in `etcdserver/Link.lean`.
- The vocabulary T2 needs:
  - `ufWire` is `Proof/google_golang_org/protobuf/proto/UfWire.lean:84`. It is an inductive over records: a
    minimal outer tag (`TagOk true`, number `1 .. 2^29-1`), a value accepted by `ConsumeFieldValue`
    (`WVal 10001`), and `Routed s num wt` (the number is undeclared, or declared without `wt`).
  - `pbMsg` is `Proof/go_etcd_io/raft/v3/InvPbCore.lean:78`. `pbMsg_alloc` (`:118`) needs `state`,
    `sizeCache`, `unknownFields ↦ us`, `us ↦* uf` and `ufWire (pbSchemaOf T) uf`. For these etcd types
    `pbSchemaOf T = []` (`pbSchemaOf_leaseTTLResp`, `PbLeaseTimeToLiveResponse.lean:37`; `pbSchemaOf_respHeader`,
    `PbRespHeader.lean:42`). `ufWire_toNil` (`PbMsgAllocFrac.lean:26`) weakens any schema to `[]`.
  - The schemas the restated models use are `EtcdPb.leaseTTLRespSchema = [(1,[2]),(2,[0]),(3,[0]),(4,[0]),(5,[2])]`
    and `EtcdPb.respHeaderSchema = [(1,[0]),…,(5,[0])]` (`Proof/google_golang_org/protobuf/proto/PbSchemaEtcd.lean:270,35`).
    These are the terms used in `leaseTTLRespRoC` (`PbLeaseTimeToLiveResponse.lean`, `⌜ufWire leaseTTLRespSchema c.uf⌝`),
    `hdrRoC` (`PbRespHeader.lean:133`), `leaseTTLRespUfValid` (`PbLeaseTimeToLiveResponseWire.lean:307`) and the
    producer route `leaseTTLRespMsgU_of_lit` (`client/v3/LeaseRespCodec.lean:252`, premise
    `hu : ufWire leaseTTLRespSchema uf` with `v.unknownFields' ↦*{du} uf`).
  - I checked the field numbers against the Go struct tags at the pin (`api/etcdserverpb/rpc.pb.go:2947-2960`,
    `:439-449`). `Header` is bytes,1; `ID`/`TTL`/`GrantedTTL` are varint 2..4; `Keys` is bytes,5 rep; the header's
    fields are varint 1..5. The schemas match.
- Imports: `PbSchemaEtcd` (and `UfWire`) are already in the spec file's import cone. The chain is `… ← LeaseRead ←
  spec` via `PbPutRequestWire`, computed over `origin/lean`. So T2 needs no new import. An explicit
  `public import Proof.google_golang_org.protobuf.proto.PbSchemaEtcd` would be robust and tier-legal
  (spec → defs), but it is optional.

## 2. The Go paths of `leaseTimeToLive` (fork `server/etcdserver/v3_server.go:637-696`)

| path | reply | unknown fields |
|---|---|---|
| leader (`isLeader()`) | literal `&pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: r.ID, TTL: …, GrantedTTL: le.TTL()}` (`:651`), `resp.Keys = kbs` (`:658`), `return resp, nil` (`:669`) | `nil` at both levels (zero value) |
| forwarded | `resp, err := leasehttp.TimeToLiveHTTP(cctx, …)` (`:683`), `return resp.LeaseTimeToLiveResponse, nil` (`:685`) | what `proto.Unmarshal(b, lresp)` into the fresh `lresp := &leasepb.LeaseInternalResponse{}` left (`server/lease/leasehttp/http.go:269-270`); the reply is the sub-message of field 1 (`lease.pb.go:132`), the header field 1 of that |
| other | none: every other `return` is `nil, err` (`:640,648,667,679,688,694,696`) | — |

The v3rpc not-found literal (`api/v3rpc/lease.go:68-72`) is built in `LeaseServer.LeaseTimeToLive`, outside this
function. `fill` (`lease.go:74`) writes only the header's 4 id fields.

## 3. The text (exact; only the success arm and a docstring paragraph change)

### 3.1 Before (`Spec/…/EtcdServer__leaseTimeToLive.lean`, the post's success arm)

```lean
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗ (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝) ∗
          □ (leaseTTLRow s γl -∗
```

### 3.2 After

```lean
      ((⌜err = GoInterface.nil⌝ ∗ ∃ w : etcdserverpb.LeaseTimeToLiveResponse, resp ↦ w ∗
          ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = v.ID'⌝ ∗
          (∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
            ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
          (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
          (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
            [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦* k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝) ∗
          □ (leaseTTLRow s γl -∗
```

The rest is verbatim: the `□ (leaseTTLRow …)` disjunct, the error arm, the pre. The ownership is at fraction 1
(`↦*`). This is what `leaseTTLRespMsgU_of_lit` takes (`↦*{du}`), and both paths give it. The header's bytes go
inside the existing `∃ hv`, so `hv` stays bound in one place.

### 3.3 Docstring paragraph (to append before `-/`)

```
(R-W T2, 2026-12-04, #81, `notes/axiom-review/leasettl-uf.md`) The response's and its header's unknown fields are owned,
as protobuf-go's decoder leaves them at their schemas (`w.unknownFields' ↦* u`, `ufWire EtcdPb.leaseTTLRespSchema
u`; the header's at `EtcdPb.respHeaderSchema`), so that the gRPC handler can freeze the reply
(`leaseTTLRespMsgU_of_lit`). On the leader both are `nil` (the literal, `v3_server.go:651`). On a follower they are
what `proto.Unmarshal` into the fresh `LeaseInternalResponse` (`http.go:269-270`) appended
(protobuf-go v1.36.12 `internal/impl/decode.go:226-229`): for each record whose number the level does not declare,
or whose wire type the field's decoder refuses (`errUnknown`: `consumeInt64`, `consumeBytesSlice`,
`consumeMessageInfo`), it appends `AppendTag` (the minimal varint of the number and wire type) and then a copy of
the value bytes as `protowire.ConsumeFieldValue` accepted them (groups at most 10001 deep,
`encoding/protowire/wire.go:112-156`). The copy goes into the level's own slice, `nil` in a message that
`Reset` or `consumeMessageInfo` (`codec_field.go:183-186`) allocated. They are not claimed `nil`, because a
leader's reply may carry any unknown fields. Nothing else keeps them: `lresp` is local to `TimeToLiveHTTP`, and
the body buffer is copied, never aliased.
```

### 3.4 What else the change touches (for the lead; not part of T2's trusted text)

- **Caller destructuring.** `EtcdServer__LeaseTimeToLive.lean:128`:
  `⟨%He2, %w, Hw, %Hh, %Hid, Hhv, ⟨%kbs, Hks, Hkbs⟩, #Hf⟩` → `⟨%He2, %w, Hw, %Hh, %Hid, ⟨%hv, Hhv, Huh⟩, Huf,
  ⟨%kbs, Hks, Hkbs⟩, #Hf⟩`. At `:250`, `Hhv, -, #Hf` → `⟨%hv, Hhv, Huh⟩, Huf, -, #Hf`. The `iframe Hw Hhv Hf`
  at `:185,209,269` then needs `iexists hv` (or `Hhv` re-packed) until the caller's spec carries the new
  conjuncts.
- **Propagation.** This is D11 of PRODUCERS §3, with its own ledger entry. `EtcdServer.LeaseTimeToLive.spec`
  (`Spec/…/EtcdServer__LeaseTimeToLive.lean:78-79`, proved, not trusted) and then `leaseTTLOut`/`leaseHdrDone`
  (`api/v3rpc/InvLeaseRead.lean:151,174`) must pass `Huf`/`Huh` (and the keys) to the producer
  `c3/LeaseReadServed.lean`. Without D11, T2 is sound but unused. Weakening the post of a proved spec is a ledger
  change; strengthening it as here (more given) is too.
- **Bookkeeping in the landing commit.** A ledger entry (`notes/specs-only/ledger.md`, trusted text, before the
  edit) and the `notes/audit.md` row for `EtcdServer.leaseTimeToLive`. `etc/tcb-baseline.txt` is unchanged
  (same axiom name). The new conjuncts hold no invariant, ghost name or token, so `etc/axiom-tok-check.py`'s
  entries for this axiom (`etc/axiom-tok-allow.txt:67,74,93,474`) should be unaffected; rerun it in gates
  anyway.

## 4. Fresh axiom review (the `axiom` skill, steps 1-3 and 6; no branch, no Lean counterexample: none found)

### 4.1 Claims added (step 1)

- C1: on success, `w.unknownFields'`'s bytes are owned (fraction 1, disjoint from everything else in the post and
  the caller's frame).
- C2: those bytes satisfy `ufWire leaseTTLRespSchema`.
- C3: the header's unknown-field bytes are owned and disjoint from C1's.
- C4: the header's bytes satisfy `ufWire respHeaderSchema`.

The earlier verdicts on this axiom are in `notes/audit.md:290-291,579` (rows *ok* / *fixed*) and in
`notes/axiom-review/{lease-ttl-id,lease-ttl-row,f7fork-leasettl-keys-contract}.md`. None of them touches unknown
fields.

### 4.2 (a) Forwarded path: a fresh slice owned by the message, no aliasing of the HTTP body

- `proto.Unmarshal` is `UnmarshalOptions{RecursionLimit: DefaultRecursionLimit}.unmarshal` (`$PB/proto/decode.go:61-62`).
  With `Merge` false it calls `Reset(m)` (`:94-96`). The flags passed down are only `CheckRequired` (`:113-117`):
  **no `UnmarshalAliasBuffer`** (and `unmarshalOptions.AliasBuffer()`, `$PB/internal/impl/decode.go:46`, is
  false). `lresp` is in any case a fresh `&leasepb.LeaseInternalResponse{}` (`http.go:269`).
- The unknown path (`$PB/internal/impl/decode.go:218-230`):
  `u := mi.mutableUnknownBytes(p); *u = protowire.AppendTag(*u, num, wtyp); *u = append(*u, b[:n]...)`.
  `mutableUnknownBytes` (`$PB/internal/impl/codec_message.go:220-229`) returns a pointer to the message's own
  `unknownFields` field. `append` **copies** `b[:n]` into `*u`, which starts `nil` in a freshly allocated or
  `Reset` message, so the first append allocates. The result never aliases `b`, whatever the flags: the
  `AliasBuffer` flag affects only bytes fields, and even there `consumeBytesSlice` copies, `codec_gen.go:5577`.
- Sub-messages: `consumeMessageInfo` (`$PB/internal/impl/codec_field.go:175-193`) allocates the sub-message
  with `reflect.New` when nil (`:183-185`) and decodes into it with the same `unmarshalPointer`. So the TTL
  reply (field 1 of `LeaseInternalResponse`) and its `Header` (field 1 of the reply) each get their own
  `unknownFields` slice. If a field-1 record repeats on the wire, the occurrences merge into the same
  sub-message (`p.Elem()` not nil): its unknown fields are the concatenation, still in that message's own
  slice.
- Disjointness (C1 against C3, against the keys, and against `resp ↦ w`): the three are separate allocations
  (two appends from `nil`; keys are `append(emptyBuf[:], v...)`, and an empty key is the 0-capacity global
  `emptyBuf[:]`, owning nothing). The struct points-to covers the slice *header*, not the backing array.
- No lazy path: `lazyOffset` is valid only for Opaque-API `[lazy=true]` fields
  (`$PB/internal/impl/decode.go:113-118`, `proto/decode.go:51-53`). The etcd types are `protogen:"open.v1"`
  (`rpc.pb.go:2948`, `lease.pb.go:131`). There are no message sets.

### 4.3 (b) Each stored record is a well-formed field outside the schema, as `ufWire` requires

`ufWire s` asks for a sequence of records `tag ++ v` with `TagOk true num wt tag`, `WVal 10001 num wt v` and
`Routed s num wt`:

- **Tag.** The decoder rejects `num ∉ [1, 2^29-1]` with `errDecode` (`decode.go:154-156`), and re-encodes the
  tag as `AppendTag(*u, num, wtyp)` = `AppendVarint(EncodeTag(num, wtyp))` (`$PB/encoding/protowire/wire.go:162-164,534-536`):
  the minimal varint of `num*8+wt`, even when the wire's tag was padded (tested, §4.8). That is
  `TagOk true`. A top-level end-group tag (wt 4) gives `errDecode` (`decode.go:161-166`, `groupTag = 0`,
  `num ≥ 1`). Wire types 6/7 fail `ConsumeFieldValue` (`errCodeReserved`, `wire.go:157-158`) and so give
  `errDecode` (`decode.go:223-225`).
- **Value.** `n = protowire.ConsumeFieldValue(num, wtyp, b)` with a negative result giving `errDecode`
  (`decode.go:223-225`); the stored value is `b[:n]` verbatim. `ConsumeFieldValue` =
  `consumeFieldValueD(…, DefaultRecursionLimit = 10000)` (`wire.go:28,112-114`). It is a fresh budget,
  **independent of the message depth** (`opts.depth`), so the reply sitting at message depth 1 and the header
  at depth 2 do not lower it. A group recurses with `depth-1` and fails at `depth < 0` (`:130-156`), so at most
  10001 nested groups, matching `ufWire`'s measured `WVal 10001`. Inner tags are taken by `ConsumeTag`
  verbatim, and the end tag must match the number (`:141-145`), as `WVal.group`/`TagOk false` say.
- **Routed** (the record reaches the unknown path only through `err == errUnknown`, `decode.go:218-222`):
  - The field number is not declared: `f == nil`, and with no extension range (`extensionOffset` invalid,
    proto3) `exts == nil` gives `break` with `errUnknown` (`decode.go:196-213`).
  - The field is declared but the wire type is wrong. Each decoder returns `errUnknown` exactly when the wire
    type differs, and any other failure is a real error that fails the whole `Unmarshal`:
    - `consumeInt64` (`ID`/`TTL`/`GrantedTTL`, coder `coderInt64NoZero`, `codec_gen.go:1856-1859,1908-1913`)
      takes only `VarintType`;
    - `consumeBytesSlice` (`Keys`, `codec_gen.go:5568-5572`) takes only `BytesType`;
    - `consumeMessageInfo` (`Header`, `codec_field.go:176-178`) takes only `BytesType`;
    - the header's `uint64`/`int64` fields take only `VarintType`.

  So a routed record is exactly one whose `(num, wt)` is not in `[(1,[2]),(2,[0]),(3,[0]),(4,[0]),(5,[2])]`,
  which is `Routed leaseTTLRespSchema`. The singular proto3 scalars accept no packed form, so `[0]` (not
  `[0,2]`) is right. A schema that over-declared a wire type would make C2 *stronger* than Go; here the schema
  is exact.
- **Concatenation.** Records are appended one after another, so the list is a `cons` chain. A merged
  sub-message's list is the concatenation of two such chains, which is again `ufWire` (by induction on the
  first chain).

### 4.4 (c) The header's unknown fields

The header is decoded by the same `unmarshalPointer` with `ResponseHeader`'s coder table
(`consumeMessageInfo` → `f.mi.unmarshalPointer(v, p.Elem(), 0, opts)`, `codec_field.go:186`). So the same
argument gives `ufWire respHeaderSchema uh`, in the header's own slice (C3, C4). On the leader the header is the
literal `&pb.ResponseHeader{}`: `nil`.

### 4.5 (d) Nothing else keeps or writes the slices after return

- `TimeToLiveHTTP` (`http.go:223-277`) holds `lresp` in a local variable and returns it. Its body buffer `b`
  (`readResponse`, `:287-299`) is copied, never aliased (4.2). Go's HTTP client goroutines hold the response
  body, not the decoded message.
- `leaseTimeToLive` returns `resp.LeaseTimeToLiveResponse` (`v3_server.go:685`) and drops `lresp`. The
  `LeaseInternalResponse`'s own `unknownFields` is a different slice, not claimed.
- The leader path's `resp` is local.
- The callers write no unknown field. `EtcdServer.LeaseTimeToLive` (`v3_server.go:698-…`) only reads `Keys`.
  `LeaseServer.LeaseTimeToLive` does `fill(resp.Header)` (4 id fields, `header.go:57-60`; nil panics `:54-55`). etcd's unary
  interceptor only calls `proto.Size` (runtime cells).
- protobuf-go itself writes `unknownFields` only while decoding or merging *into* the message (`Merge`/
  `Unmarshal` with this message as destination). No etcd code does that to the reply (PRODUCERS F5).

### 4.6 (e) The leader path's `nil`

`v3_server.go:651` is a composite literal that names neither `unknownFields` field, so both are the zero
`nil`. `ownSlice_nil` (`.lake/packages/perennial/Perennial/Golang/Theory/Slice.lean:129`:
`⊢ slice.nil ↦*{dq} []`) and `ufWire_nil` give both conjuncts. They are duplicable, so the two `nil`s do not
conflict under `∗`. Tested (§4.8, `TestLeaderLiteralNil`).

### 4.7 Attacks tried (step 3), each fails

1. **Too much ownership: the reply's `unknownFields` aliases the HTTP body**, so writing the body would change a
   frozen reply. Blocked: `append` copies (`decode.go:228`). Tested: overwriting the body leaves both levels'
   unknown fields unchanged.
2. **The reply's and the header's slices share a backing array** (two `↦*` of one array). Blocked: two
   independent appends from `nil`. Tested: flipping a byte of the reply's unknown fields leaves the header's
   unchanged.
3. **A false pure fact: a non-minimal tag on the wire** (C2's `TagOk true` requires the minimal tag). Blocked:
   the decoder re-encodes the tag (`AppendTag`). Tested with the padded tag `a0 86 00` for field 100, stored
   as `a0 06`.
4. **A declared field with the wrong wire type** (would `Routed` be violated if the decoder kept such a field
   as known?). Blocked: `errUnknown` routes it to the unknown fields (4.3). Tested: `Keys` (5) as a varint and
   `member_id` (2) as `LEN` both land in the unknown fields.
5. **A group nested deeper than `WVal 10001` allows, at a sub-message level** (if `ConsumeFieldValue`'s budget
   were shared with message depth, the bound would differ by level). Blocked: a fresh budget per call
   (`wire.go:113`); the bound is level-independent.
6. **Repeated field-1 records** (merging): the result is the concatenation, still `ufWire` and still owned (4.3).
7. **`nil` claimed where Go has bytes**: T2 does not claim `nil`, which is F4's point (a leader's reply decoded
   on a follower may carry unknown fields).
8. **A cross-world entailment** (the skill's `crossWorld` check): not applicable. The new facts are owned
   resources and a pure fact in a per-call post, with no entailment from persistent cells and no opaque function
   of a pointer.
9. **An interaction with `proto.Size`/`Marshal` axioms writing the reply's cells**: those write `state`/
   `sizeCache` (already in `resp ↦ w`, a pre-existing concern of PRODUCERS F1, not new here), never
   `unknownFields`' bytes.

Not tried: a Lean counterexample (nothing to refute); configurations other than protobuf-go v1.36.12 and
go1.27.3.

### 4.8 Go test (run, passes)

`notes/axiom-review/leasettl-uf-gotest/uf_test.go.txt` (module `s9t2test`, `replace`s to
`.lake/go-src/etcd/{api,server,…}`). Command:
`GOTOOLCHAIN=go1.27.3 GOFLAGS=-mod=mod GOPROXY=off go test -count=1 -v ./...` (output `leasettl-uf-gotest/out.txt`):

```
=== RUN   TestForwardedUnknownFields
    uf_test.go:58: reply uf  = a0 06 03 ab 06 08 01 ac 06 28 09
    uf_test.go:59: header uf = 48 05 12 02 61 62
--- PASS: TestForwardedUnknownFields (0.00s)
=== RUN   TestLeaderLiteralNil
--- PASS: TestLeaderLiteralNil (0.00s)
PASS
```

The test decodes a `LeaseInternalResponse` exactly as `http.go:269-270` does. The reply level carries a
non-minimal-tag varint (field 100), an unknown group (101), and `Keys` with the wrong wire type; the header
carries an unknown varint (field 9) and `member_id` as `LEN`. The test then checks:

- the minimal re-encoding;
- no aliasing of the body (the body is overwritten after decoding);
- no sharing between the two levels' slices;
- the round trip through `proto.Marshal`/`Unmarshal`.

## 5. Abstraction (spec PRINCIPLES, "Preferences: abstraction")

T2 states raw protobuf internals (`unknownFields'` bytes, `ufWire`), as the axiom already does for `resp ↦ w`
(the struct including `state`/`sizeCache`). That is consistent with today's text and with what E OK'd, and it is
exactly the form `leaseTTLRespMsgU_of_lit` consumes.

The abstraction-respecting alternative is the instance's own vocabulary. The success arm would be
`∃ c, leaseTTLRespDecSt resp c ∗ ⌜leaseTTLRespUfValid c ∧ c.id = v.ID' ∧ c.header.isSome⌝`
(`PbLeaseTimeToLiveResponse.lean:235`, `PbLeaseTimeToLiveResponseWire.lean:307`), the decoded state the
proved codec produces. Its `leaseTTLRespDecSt_freeze` then gives `leaseTTLRespOwnC`. It differs from T2 in
two ways:

- the header becomes **decoded/owned** (`optHdrDec`) and the keys **frozen** (`keysFz`, `↦*□`), whereas T2 keeps
  the keys owned (`kb ↦* k`, the F7 fork's text, which `checkLeaseTimeToLiveKeys.spec` consumes);
- it brings `ownSliceCap`.

Switching the axiom to that vocabulary would also drop raw struct cells from a trusted statement. But it changes
the keys' ownership, which callers rely on, and it is more than E OK'd. I record it as an option for the
axiom's next restatement or for its retirement (§6), not as a T2 defect.

## 6. Retirement path

The forwarded decode is already provable: the `LeaseInternalResponse` codec is proved
(`Proof/go_etcd_io/etcd/server/v3/lease/leasepb/LeaseInternalResponse__PbModel{Decode,DecodeField,Unmarshal,…}.lean`,
`PbLeaseInternalResponseCodecOk(Linked).lean`). Its decoded state for the reply is `leaseTTLRespDecSt`
(`v.unknownFields' ↦* c.uf`, `leaseTTLRespUfValid c`), exactly T2's two conjuncts and more. What blocks
retiring the axiom is not the decode but the rest of `leaseTimeToLive`:

- the leader's lessor reads (`waitAppliedIndex`, `Lookup`, `Remaining`, `Keys`, `Demoted`, under the leveled
  pools);
- the follower's `waitLeader` and `leasehttp.TimeToLiveHTTP` (net/http client, `s.peerRt`), with
  `leasePeersOk`;
- the lease-TTL-row argument.

A narrower step: translate `leaseTimeToLive` with its body and give `leasehttp.TimeToLiveHTTP` its own
trust-boundary spec (SpecPlan already has `SpecPlan/Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/TimeToLiveHTTP.lean`).
That spec's post would be the decoded `LeaseInternalResponse` *through the proved codec* (the `proto.Unmarshal`
call inside it then proved, not assumed, once `TimeToLiveHTTP` itself has a body over a net/http model). T2's
forwarded conjuncts would then follow from the codec, and the leader's from the literal (`ownSlice_nil`,
`ufWire_nil`). Until then, T2's two conjuncts are the only new trusted content, and they are §4's facts about
protobuf-go.

## 7. Side findings

- No Go bug.
- No soundness finding against T2 or the current text beyond PRODUCERS F1 (pre-existing: exact `resp ↦ w`
  across `Size` writes; not reached here, since `leaseTimeToLive` runs no `Warn*`/`Size` between its allocation
  and its return).
- A stale doc nit: the axiom file's header (`Proof/…/EtcdServer__leaseTimeToLive.lean:4-5`) still says
  "nothing is claimed of the response", but the spec has claimed the header, the ID, the keys and the TTL facts
  since 2026-11-01..26. Fix it when T2 lands.
