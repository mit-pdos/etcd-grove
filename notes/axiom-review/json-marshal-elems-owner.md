# Owner's review: the encoding/json model's marshal element dispatch (#85 M1), against the decode side

The JSON model owner's review, 2026-12-05, of worker-b57933be's M1: branch `json-marshal-elems/2026-12-04` at
`02dccb9b2b` (model `models/encoding/json/model.go`, `marshalElems` called by `marshalAny`; Lean
`Spec/encoding/json/Codec/marshalElems.lean`, `Proof/encoding/json/{Codec/marshalElems,Codec/nesting,SliceMarshal,
MarshalElemsDefs}.lean`; the author's review `json-marshal-elems.md`, CX1 to CX4). Not the author. No Lean build:
the Lean side was read, the Go side run (go1.27.3, `~/sdk/go1.27.3`, real build and model overlay, as
`models/internal/jsonstreamtest/run.sh`).

Verdict:

**Survives** (the model as fixed at `02dccb9b2b`). CX4 is confirmed and still open, pre-existing, on every marshal route.

## 1. Against real Go `encoding/json` for `[]*T`

Re-run: `run.sh -run TestDispatchMarshalElems` passes in both builds (424 golden lines from the real build, and the
stuck cases). Case by case:

| case | Go (go1.27.3) | model | evidence |
|---|---|---|---|
| nil slice | `null` | `null` (`rv.IsNil()`) | golden `nil []*Member`, `nil Members` |
| empty, capacity-only | `[]` | `[]` | golden `empty …`, `empty cap 3` |
| nil elements | `null`, no method call (`makePointerArshaler`) | `null` without a call | golden `[nil]`, `[m1 nil m2]`, `[]*Wrap{nil}` |
| an element's error | `Marshal` errors, no bytes; `Encode` writes nothing | `return true, nil, err`; `Encode` returns before `Write` | author's scratch `[]*VM`, `[]*PM` |
| element nesting (CX1) | element nesting 9999 ok, 10000 a depth error (one level added by `[`) | 9999 the same bytes; 10000 stuck (`nesting(eb) >= maxNesting`) | golden `[]*Raw depth 9999`; `TestDispatchMarshalElemsStuck` `depth 10000` |
| `MarshalJSON` on `*T`/`T` (elements) | called; output validated, compacted, HTML-escaped | jsongen's `JSONModelMarshalPtr` = `Marshal(*T)`: `jencValue` validates (`jsoncodec.Valid`), depth-checks, compacts (`AppendCompact`, stuck where it would differ); `marshalElems` appends it as is, already compact | `models/json/jsongen_core.py`:1309-1318; author's `[]*VM`, `[]*PM` |
| named slice type, no methods | encoded as the unnamed one | taken (Go side); the Lean route case states only the unnamed `[]*T` | golden `Members` |
| slice type with `MarshalJSON`/`MarshalText`/`AppendText` (CX2) | the method | not taken (guards), stuck with no codec | `TestDispatchMarshalElemsStuck` `msMarshalJSON`, `msMarshalText`, `msAppendText`, `nil msAppendText` |
| `MarshalJSONTo` (CX3) | the method | taken: outside the claim, stated in the comment; untranslatable (`jsontext`) | comment of `marshalElems` |
| `[]T`, `[]**T`, `[][]*T`, `[]P` (`type P *T`), `[]any`, `[1]*T` | encoded | not taken, stuck with no codec | `TestDispatchMarshalElemsStuck` |
| HTML/U+2028 escaping under `Marshal` and a default `Encoder` | escaped | escaped (the element method's) | golden `[esc]`, 400 random cases |

No difference found. Two things checked beyond the author's review:

- **No nested call of the route.** `marshalElems` runs only from `marshalAny` (top level): jsongen's generated
  encoders never call `json.Marshal` (grep of `json_model_gen.go`, `jsongen_core.py`), so the one level the route
  adds (`[`) is the only one, and CX1's bound `nesting(eb) < 10000` is exact.
- **etcd's call is the route's Lean case.** `peerMembersHandler.ServeHTTP` (`etcdhttp/peer.go`:118-120 at the
  etcd pin) encodes `ms := h.cluster.Members()`, declared `[]*Member` (`Members` returns its `MembersByID` converted
  to `[]*Member`, `membership/cluster.go`:123-132), so the dynamic type is the unnamed `[]*membership.Member` the
  spec's `.2` covers; `nil` when the cluster has no member (`null\n`), else clones (no nil element).

## 2. Against our decode side

**In Go: the route's output parses back through the slice route to the same elements.** New test
`models/internal/jsonpkgtest/dispatch_marshal_rt_test.go` (`TestDispatchReviewRoundTrip`, run by `run.sh`'s
`TestDispatch*` in both builds): 300 seeded `[]*Member` (nil, empty, 1-5 random members with nil elements, nil and
empty URL lists, every escape of the golden), each `Encode`d, the bytes written (trailing newline included, as a
peer's `io.ReadAll` gets them) `Unmarshal`ed into a nil `[]*Member`, and the result `Encode`d again: never stuck in
the model, the decode never errs, the re-encoding is byte-identical (so every nil element comes back nil, `null`
peer URLs nil, `[]` empty), and the transcripts of the two builds are identical. Passes in both.

**In Lean: the framing matches `arrElems`; the bridge lemma is not written yet** (finding F1).

- `sliceBytes s bss` is `null` or `[` ++ `bss` joined by `,` ++ `]`, with no whitespace; `Encode` appends one
  `\n` after it. `arrElems` (`ArrElems.lean`) starts the first element after `[`'s whitespace (none here) and each
  later one right after the `,` (an element keeps whitespace after the comma: none here), cuts each element at
  the end `JSONModelScan(data[k:], true)` finds, and stops at the `]`: the `\n` after it is never read. So, for
  elements that are each one JSON value whose scan ends at their last byte when followed by `,` or `]` (true of
  objects and `null`), `arrElems (arrBytes bss ++ [10]) = some bss`. A nil slice's `null\n` gives
  `arrElems = none`, where `membersElemsOk` is vacuous; `[]\n` gives `some []`.
- `membersElemsOk` then asks `memNoStuck (memberM0 zero) e` of each non-`null` element. With
  `e = memberEncB pn mm`, `memNoStuck_encB_zero` gives it (`memNoStuck_encB_any`: from any start member). The
  marshal side gives each non-nil element's bytes as `Member.JSONModelMarshalPtr.spec`'s `memberJson m ps cs`
  (`Spec/…/membership/Member__JSONModelMarshalPtr.lean`), through `elemEnc`. `elemPre`'s non-null case also
  asks `elemShallow (memberJson …)` (last byte `}`, nesting 3).

What the peer handler's proof will need, none of it on the branch (no proof uses `marshalElemsAt`/`sliceBytes`
yet: today the deployment's mux answers `GET /members` with a 404, `Stream.lean`'s `raftProto` comment, so no
proved result rests on M1):

1. `arrElems_arrBytes`: `arrElems (arrBytes bss ++ t) = some bss` for elements each scanning whole before a
   following `,`/`]`, not starting with whitespace, and nonempty (the scan lemmas of `ScanAppend.lean`/`ElemsScan.lean`
   should give it);
2. `memberJson m ps cs = memberEncB pn mm` for the decoded record (or `memNoStuck` of `memberJson` directly);
3. `elemShallow (memberJson m ps cs)`, and that `memberJson` scans whole (`JsonMemberScan.lean`'s
   `memValid_encB`, if (2) holds).

None of these is in doubt (the Go round trip above is their content), but until (1)-(3) exist `membersElemsOk` is
not discharged at etcd's members handler. Severity: **medium, an open obligation, not a defect of M1**.

No framing mismatch: no whitespace inside, one `\n` after, which `arrElems` and Go both ignore; a client reading
only a prefix of the answer is covered by `membersElemsOk_prefix`.

## 3. CX4: `SetEscapeHTML(false)` ignored

**Confirmed** (measured with this review's test before the CX4 lines were taken out of it, both builds):

```go
esc := &Member{ID: 3, MemberAttrs: MemberAttrs{Name: "<a&b> ", ClientURLs: []string{"x<y"}}}
enc := json.NewEncoder(&buf); enc.SetEscapeHTML(false); enc.Encode([]*Member{esc})
// real:  [{"id":3,"peerURLs":null,"name":"<a&b> ","clientURLs":["x<y"]}]
// model: [{"id":3,"peerURLs":null,"name":"<a&b> ","clientURLs":["x<y"]}]
```

The same for `Encode(esc)` (the per-type route). `Encoder.Encode` (`v2_stream.go`:282-301) never reads
`enc.escapeHTML`, and the `Encoder`'s doc comment ("changes nothing the codec writes: the codec writes no string with
'<', '>' or '&'") is false of the generated methods. Severity: **low** (pre-existing, every route; no translated
program calls `SetEscapeHTML`), but it is a model claim that is false today.

**"Stuck when `!escapeHTML`" is right**, placed in `Encode` (not in `SetEscapeHTML`: `SetEscapeHTML(true)` after
`false` restores Go's default, which the model does model), before the `Write`, on every route. Un-escaping
instead would not be enough: with escaping off Go still writes U+2028 as ` ` (above), and what it does to
`<` that a `MarshalJSON` or `RawMessage` writes itself is another question to measure. Stuck is the safe
direction and needs no new claim. The fix touches `Encoder.Encode`'s proofs (`Encode_conn`, `Encode_resp`): they
need `escapeHTML = true` in the encoder's ownership, which `NewEncoder` gives.

## Findings

| # | severity | finding |
|---|---|---|
| F1 | medium (open obligation) | No Lean lemma yet links the route's bytes to the decode route's elements (`arrElems (arrBytes bss ++ [\n]) = some bss`, `memberJson` = `memberEncB`, `elemShallow` of a member): needed before etcd's members handler can discharge `membersElemsOk`. The Go round trip shows they hold |
| F2 | low (pre-existing) | CX4 confirmed: `SetEscapeHTML(false)` ignored on every marshal route, the `Encoder` doc comment false; fix: stuck in `Encode` when `!escapeHTML` |
| — | none | CX1 and CX2 fixed as the author's review says; no other difference from Go found |

## Re-review after fixes

A non-author's check of the fixes, for the land queue (#8 7428770417); also in `json-marshal-elems.md`.

- **CX1 fixed in the model.** `marshalElems` gets stuck when `nesting(eb) >= maxNesting` (10000) and appends otherwise.
  Go errors exactly at element nesting 10000 inside the slice and succeeds at 9999. `nesting` is a copy of
  `jsoncodec.Nesting` with a proved spec (`Codec/nesting.lean`), and `elemPre` carries `elemShallow`.
- **CX2 fixed in the model.** `textAppender` (`AppendText([]byte) ([]byte, error)`) is in the guard, before
  `textMarshaler`. The proof takes the new return (`Codec/marshalElems.lean`:47, 315).
- **The Go test covers those cases:**
  - nil vs empty (`nil []*Member`, `empty []*Member`, `empty cap 3`, `nil Members`);
  - nil elements (`[nil]`, `[nil nil]`, `[m1 nil m2]`, `[]*Wrap{nil}`);
  - escapes (`[esc]`, and the 400 random cases drawn from the escape strings);
  - the `textAppender` guard (`msAppendText`, `nil msAppendText`, stuck in the model);
  - CX1 (`[]*Raw depth 9999` in the golden, `depth 10000` stuck).

  It passes in both builds (re-run 2026-12-05).
