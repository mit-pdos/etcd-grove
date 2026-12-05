# Review: the encoding/json model's marshal element dispatch (`marshalElems`)

An independent adversarial review, 2026-12-04, of the trusted `encoding/json` model's new marshal
route (#85 M1): `models/encoding/json/model.go`, `marshalElems`, and where `marshalAny` calls it (after
the value's own `JSONModelMarshalPtr`/`JSONModelMarshal`, before the codec). Model at
`44df933f88` (`git log -1 --format=%h -- models/encoding/json/model.go`), plus the working tree's
uncommitted edit of that file at the time (the guard reads `reflect.TypeOf(v)` before
`reflect.ValueOf(v)`; the behaviour is the same).

**The claim under review**: for every `v` that `Marshal(v)` / `Encoder.Encode(v)` sends down this
route (a slice, named or not, of a pointer `*T` whose method set has the generated
`JSONModelMarshalPtr`, with no `MarshalJSON` or `MarshalText` of the slice type's own), the bytes, the
error's nil-ness and the panics are those of real `encoding/json` in go1.27.3 (`etc/goose.py`'s
`GO_TOOLCHAIN`), given that each `JSONModelMarshalPtr` is faithful to real `Marshal` on a `*T`; and no
`v` real `encoding/json` treats otherwise takes the route. The Lean side
(`Spec/encoding/json/Codec/marshalElems.lean`) states the route only for an unnamed
`go.SliceType (go.PointerType T)`, its element contract `elemEnc` (the method returns `bs` with a nil
error), and `marshalElemsNone` for the other shapes.

## Verdict

**Refuted.** Three measured differences on values the route takes:

- **CX1 (nesting depth; in the Lean spec's scope).** The element's encoding is computed by its
  `JSONModelMarshalPtr` as at the top level (depth 0), but in Go it sits inside the slice's `[`:
  one level deeper. An element whose own `Marshal` nests exactly 10000 deep succeeds in the model
  and errors in Go. The unnamed `[]*T` case of `marshalElems.spec` is therefore false of Go for such
  a `T`.
- **CX2 (`encoding.TextAppender`).** The guard asks only for `MarshalJSON` and `MarshalText`. A slice
  type with only a value-receiver `AppendText` is taken. Go calls `AppendText` and writes a JSON
  string.
- **CX3 (`MarshalJSONTo`).** The same for encoding/json/v2's `MarshalerTo`. Go calls it. This needs
  `encoding/json/jsontext`, which no translated program can import (no Goose translation of it),
  so it is a Go-level caveat, not a Lean-reachable one.

A pre-existing difference, not specific to the route but reached through it: **CX4**,
`Encoder.SetEscapeHTML(false)` is ignored, so the model escapes `<`, `>` and `&` where Go does not.
The `Encoder`'s doc comment says the setting "changes nothing the codec writes: the codec writes no
string with '<', '>' or '&'", which is false of the generated methods' strings.

Everything else attacked survives (below). No proved result is reached, as far as this review can
see. CX2 and CX3 are named slice types, outside the Lean spec's route case. CX1 needs an element type
whose encoding can nest 10000 deep (a `json.RawMessage` field, or a `MarshalJSON` whose output nests).
The route's one consumer, etcd's `Encode([]*Member)`, nests at most 3 deep. No translated program
calls `SetEscapeHTML` (grep of `Code/` and the parts' `Code/`). No bug in Go's `encoding/json` or in
etcd (nothing for `issues/`).

## Method

`models/` was copied to a scratch directory (`/home/ubuntu/.claude-csail/jobs/b57933be/tmp/review/models`)
with a new package `internal/review`. Its `types.go` has jsongen roots:

- `Raw`: a `json.RawMessage` field;
- `VM`: value-receiver `MarshalJSON` (outputs with whitespace, HTML characters, an error, a panic);
- `PM`: pointer-receiver `MarshalJSON`, with an error case;
- `Str`: a string;
- `Node`: recursive, `K []*Node`;
- the non-root `Holder`, embedding `*Str` by pointer.

Their methods come from `models/json/jsongen.py internal/review/json.toml internal/review --pkg review`.
`review_test.go` (`TestReview`) writes a transcript of `Marshal`, `Encode` and `Encode` after
`SetEscapeHTML(false)` for each case, each run under `models/internal/stuck.Run` (returned / panicked /
stuck). It ran in both builds, as `internal/jsonstreamtest/run.sh` does:

- **real**: `go test -run TestReview ./internal/review/`, go1.27.3 (`GOTOOLCHAIN=local`, the
  worktree's `.lake/go1.27.3`), whose `encoding/json` is the v2-backed one (`go list` gives
  `v2_*.go`);
- **model**: `-overlay $(python3 goroot.py overlay … --pkg encoding/json) -tags netmodel`.

The two transcripts were diffed. Of 92 lines, 51 are identical; of the 41 that differ, the CX1 to
CX4 lines are counterexamples and the rest are stuck in the model (the safe direction). The existing evidence passes in both builds:
`TestDispatchMarshalElems` and `TestDispatchMarshalElemsStuck` in `internal/jsonpkgtest`. No test
file was added to the repository; the scratch package is the evidence and can be copied into
`models/internal/` if wanted. No Lean counterexample was built: the difference is measured in Go,
and the fix is in the model.

## Counterexamples

### CX1: the element's nesting depth is one too shallow

```go
type Raw struct{ R json.RawMessage `json:"r"` }   // a jsongen root
r := &Raw{R: json.RawMessage(strings.Repeat("[", 9999) + strings.Repeat("]", 9999))}
json.Marshal(r)          // real: ok (20004 bytes)   model: ok (20004 bytes)
json.Marshal([]*Raw{r})  // real: error              model: ok "[{\"r\":[[[…]]]}]" (20006 bytes)
json.NewEncoder(w).Encode([]*Raw{r})   // real: error, nothing written; model: ok, 20007 bytes written
```

Measured for `k = 9996 … 10000` (`[` repeated `k` times):

| `k` | real `*Raw` | model `*Raw` | real `[]*Raw` | model `[]*Raw` |
|---|---|---|---|---|
| 9996 to 9998 | ok | ok | ok | ok |
| 9999 | ok | ok | **error** | **ok** |
| 10000 | error | error | error | error |

Cause: jsontext's encoder fails past `maxNestingDepth = 10000` open containers
(`jsontext/state.go`:53, 308). The generated method starts its depth counter at 0
(`jencA_Raw(…, x, 0)`), and the RawMessage check `d + Nesting(x) > MaxDepth` then misses the slice's
level. The same holds for a `MarshalJSON` field whose output nests (jsongen's `jencValue` check).
The 1000-deep cycle point has the same off-by-one, which is harmless: the codec is stuck there
(measured, `[]*Node` chains 497 to 501 and a cycle: the model is stuck where Go succeeds or errors,
never a value where Go errs). `[][]*Raw` is not a route (stuck in the model).

### CX2: a slice type with `AppendText`

```go
type atS []*Str                                        // Str a jsongen root
func (s atS) AppendText(b []byte) ([]byte, error) { return append(b, "own"...), nil }
json.Marshal(atS{&Str{S: "x"}})  // real: "\"own\""   model: "[{\"s\":\"x\"}]"
json.Marshal(atS(nil))           // real: "\"own\""   model: "null"
```

Go's `makeMethodArshaler` checks, in order, `MarshalText` (`v2/arshal_methods.go`:176),
`AppendText` (204), `MarshalJSON` (229) and `MarshalJSONTo` (261). The last one set wins, and so
does `AppendText` alone. A pointer-receiver `AppendText` (`ptS`) is not called on a `Marshal`
argument, and there the model agrees with Go (bytes; CX4 aside).

### CX3: a slice type with `MarshalJSONTo`

```go
type toS []*Str
func (s toS) MarshalJSONTo(e *jsontext.Encoder) error { return e.WriteToken(jsontext.String("own")) }
json.Marshal(toS{&Str{S: "x"}})  // real: "\"own\""   model: "[{\"s\":\"x\"}]"
```

`marshalElems`' comment notes that `MarshalJSONTo` "names encoding/json/jsontext's Encoder, which
no program of the model can" (name). That holds for Goose-translated programs, since nothing
translates `jsontext`. It does not hold for the Go model, which compiles and runs such a program
with the wrong bytes. A caveat, not reachable from Lean.

### CX4 (pre-existing, every marshal route): `SetEscapeHTML(false)`

```go
enc := json.NewEncoder(w); enc.SetEscapeHTML(false)
enc.Encode([]*Str{{S: "<a&b>"}})  // real: [{"s":"<a&b>"}]   model: [{"s":"<a&b>"}]
```

The same holds for `*Str` (the per-type route), for `[]*VM` whose `MarshalJSON` writes `"<x>"`, and
for the slice types that take the codec. `Encode` (`v2_stream.go`) never reads `enc.escapeHTML`.

## Attacks that failed (model = Go, or the model stuck)

Every line below was measured in both builds, the bytes compared exactly.

- **nil, empty and element shapes**: nil slice `null`; empty and capacity-only `[]`; nil elements
  `null`; mixed; a sub-slice; 100000 elements (1 MB). Also the existing golden: 422 cases, with
  random members and escape-heavy strings.
- **HTML and Unicode escaping under `Marshal` and the default `Encoder`**: `<`, `>`, `&`, U+2028.
- **Element methods.**
  - `*T` with a value-receiver `MarshalJSON` (`[]*VM`, `VMs`): compact output identical. Output
    that needs compaction with an HTML character is stuck in the model (`jencValue`), which is safe.
  - `*T` with a pointer-receiver `MarshalJSON` (`[]*PM`): `[null,"pm"]` in both.
  - A nil element whose `*T` implements `Marshaler` gives `null` in both: Go writes `null` for a nil
    pointer without calling (`makePointerArshaler`), and so does the model.
- **An element's error**: `[]*VM{{0},{-1}}`, `[]*PM{{-1}}`. Both builds give an error, no bytes from
  `Marshal`, and nothing written by `Encode`.
- **An element's panic**: `[]*VM{{99}}` panics with `vm99` in both (Go's v1 API does not recover a
  method's panic).
- **Slice types with methods of their own.**
  - Value `MarshalJSON` / `MarshalText`: not taken, stuck with no codec (the existing
    `TestDispatchMarshalElemsStuck`).
  - Pointer-receiver `MarshalJSON` (`psJSON`), `MarshalText` (`psText`) or `AppendText` (`ptS`):
    not called on a non-addressable argument, so the route's bytes are Go's.
  - A `MarshalJSON` of another signature (`wrongSig`): not a `Marshaler`; bytes identical.
- **Shapes not taken** (stuck with no codec, existing test): `[]T`, `[]**T`, `[][]*T`, `[]P` with
  `type P *T`, `[]any`, `[1]*T`.
- **Promotion**:
  - `[]*Wrap`, where `Wrap` embeds a root by value: taken. Its elements are stuck; a nil one is `null`.
  - `[]*Holder`, where `Holder` embeds `*Str` by pointer, so `*Holder` has `JSONModelMarshalPtr` by
    promotion: taken, and stuck, including when the embedded `*Str` is nil (the promoted call on a
    nil receiver reaches the method's type check, which is stuck). No wrong bytes.
- **Indentation**: `SetIndent("", " ")` and `MarshalIndent` are stuck. `SetIndent("", "")` gives the
  same compact output as Go.

## Suggested fixes (not applied: this review edits only notes)

1. **CX1.** Fail an element whose own encoding's nesting reaches `MaxDepth`. After `eb` is computed:
   `if jsoncodec.Nesting(eb) >= 10000 { return true, nil, <error> }`. Only nil-ness is observed, and
   Go's `Marshal` of the element alone succeeded, so its nesting is at most 10000. The bound must
   travel with the elements' contract into `marshalElems.spec` (`elemEnc` with a nesting bound below
   10000, or the route's error arm). Alternatively, jsongen could emit a depth-taking variant
   (`JSONModelMarshalPtrAt(v, d)`) and `marshalElems` could call it with `d = 1`.
2. **CX2.** Add `AppendText([]byte) ([]byte, error)` (encoding.TextAppender) to the guard: an
   interface the model can name without importing `encoding`, as `textMarshaler` already is.
3. **CX3.** Either check for a method named `MarshalJSONTo` (jsongen refuses such types by name), or
   state in the comment and in `models/README.md` that the claim covers only programs that do not
   import `encoding/json/jsontext`, which Goose cannot translate anyway.
4. **CX4.** In `Encoder.Encode`, be stuck when `!enc.escapeHTML` (as for `SetIndent`), or
   un-escape `<`, `>` and `&` outside strings' other escapes. Correct the `Encoder`'s
   doc comment. This affects every marshal route, not only this one.
5. Doc: the route's comment says "an unnamed *T". The code also takes a named slice type, and a
   `*T` whose method is promoted (`*Wrap`, `*Holder`), which is then stuck. Say so, and list
   `AppendText`/`MarshalJSONTo` among the slice-type methods that exclude the route.

## Fixes (2026-12-05, worker-b57933be, the change's author)

- **CX1, fixed (stuck, not an error).** `marshalElems` computes each element's nesting with `nesting`
  (`model.go`, a copy of `jsoncodec.Nesting`: a standard-library package cannot import it) and is stuck
  when it reaches `maxNesting` (10000); below that Go succeeds (the element sits one level down: a total
  of at most 10000, as measured above: 9998 inside `Raw` succeeds, 9999 errors). Stuck rather than an
  error: the error is not otherwise modelled, and stuck is the safe direction. Lean: `elemPre`'s non-null
  case carries `elemShallow bs` (the bytes do not end in a backslash, and `nestRun` of them is below
  10000; `MarshalElemsDefs.lean`), `nesting.spec` is `jsoncodec.Nesting.spec` at the copy (proof copied,
  `Proof/encoding/json/Codec/nesting.lean`), and `marshalElems.wp_proof` takes it. A caller proves
  `elemShallow` of its elements' encodings (etcd's `Member`: nesting 3).
- **CX2, fixed.** `textAppender` (encoding.TextAppender's method set) is in the guard, before
  `textMarshaler`; the proof handles the new early return.
- **CX3, excluded.** The route's comment states that a slice type with `MarshalJSONTo` is outside the
  model's claim (it names `encoding/json/jsontext`'s `Encoder`, which no program of the model can import).
- **CX4, not fixed here (pre-existing, every marshal route).** Raised on #85 as its own item: the fix
  (`Encode` stuck when `!escapeHTML`, the `Encoder`'s doc comment corrected) changes `Encoder.Encode`, so
  `Encode_conn`'s and `Encode_resp`'s proofs. Done on the follow-up branch `json-escapehtml/2026-12-05` (coordinator-E's OK,
  #85 7428732763): `Encode` is stuck when `!enc.escapeHTML`, after a successful marshal; the doc comment
  says so; `encOkModel` asks `escapeHTML' = true`; test `TestEncodeEscapeHTMLOff`.
- **Doc (item 5), fixed.** The comment says a named slice type is taken and a promoted method is taken
  and stuck.

Tests added to `models/internal/jsonpkgtest` (a jsongen root `Raw` with a `json.RawMessage` field):
`[]*Raw` at element nesting 9999 (the golden, identical to Go's), at 10000 (`TestDispatchMarshalElemsStuck`:
Go errors, the model is stuck), and `msAppendText`, nil and not (Go `"own"`, the model stuck: not taken,
no codec). `models/internal/jsonstreamtest/run.sh` passes in both builds.

## Re-review after fixes (2026-12-05, the JSON model owner's reviewer, not the author)

Verdict:

**Survives** (the model as fixed at `02dccb9b2b`). CX4 stays open: it was there before M1 and affects every marshal route.

- **CX1 fixed in the model**: `marshalElems` gets stuck when an element's `nesting(eb) >= maxNesting` (10000) and
  appends the bytes otherwise. Go errors exactly at element nesting 10000 inside the slice and succeeds at 9999.
  `elemPre` carries `elemShallow`, and `nesting` has a proved spec.
- **CX2 fixed in the model**: `textAppender` is in the guard, before `textMarshaler`. The proof handles the new early return.
- **The Go test covers those cases** (`dispatch_marshal_elems_test.go`):
  - nil vs empty: `nil []*Member`, `empty []*Member`, `empty cap 3`, `nil Members`;
  - nil elements: `[nil]`, `[nil nil]`, `[m1 nil m2]`, `[]*Wrap{nil}`;
  - escapes: `[esc]`, and the 400 random cases;
  - the `textAppender` guard: `msAppendText`, `nil msAppendText`;
  - CX1: `[]*Raw depth 9999` (golden) and `depth 10000` (stuck).

  It passes in both builds (re-run).
- Details, the decode-side check (a new round-trip test, `dispatch_marshal_rt_test.go`) and CX4's confirmation:
  `json-marshal-elems-owner.md`.

## CX4 follow-up review (2026-12-05, the JSON model owner's reviewer, not the author)

Branch `json-escapehtml/2026-12-05` at `282009cce7`: `Encode` is stuck when `!enc.escapeHTML`, after a successful
marshal; `encOkModel` asks `escapeHTML' = true`.

Verdict:

**Survives.** The change makes the model claim less: it removes no Go behaviour, and no proved or translated program reaches it.

- **Placement.** Go's `Encode` (go1.27.3 `v2_stream.go`) has the same shape as the model's: the sticky error, then
  marshal, then indentation, then `Write`. `SetEscapeHTML` only joins `jsontext.EscapeForHTML(on)` into
  `enc.opts`. Measured in the real build, with escaping on and off: a depth-10000 element, an invalid `MarshalJSON`
  output, `NaN` and a `chan` all error in both settings, and nothing is written. A value with `<`, `&` or `>` gives
  the same error nil-ness and different bytes. With escaping off, Go even rewrites a `MarshalJSON`'s own `<`
  to `<`, so un-escaping in the model would not have been a simple reversal. Escaping changes bytes, never errors, so
  "stuck after a successful marshal" excludes exactly the runs that were mis-modelled, plus the runs with no HTML
  character (lost coverage, not lost soundness). A marshal error, and the sticky write error, still return as Go's do.
- **Re-enabling.** The check reads the field at `Encode` time. `SetEscapeHTML(true)` after `false` sets it back, and
  Go's output after off-then-on is byte-identical to a fresh encoder's (measured), so that path stays modelled.
- **`SetIndent`.** It was already stuck on a non-empty prefix or indent, checked just before. Both settings together
  are stuck at the first check, and `SetIndent("", "")` with escaping on is unaffected.
- **Callers.** No caller of `SetEscapeHTML` outside the model and its tests: grep of the `.lean` trees (only
  `Code/encoding/json.lean`) and of the Go sources (`examples/`, `models/`, `third_party/`, every
  `.lake/go-src/*` checkout, tests and vendor excluded). `encOkModel`'s new conjunct is produced only by
  `NewEncoder` (`&Encoder{w: w, escapeHTML: true}`) and consumed and given back unchanged by `Encode_conn` and
  `Encode_resp`. It sits behind the abstract `EncoderRep` (`encRepModel`), so no client (vr's `Link`, `ToWriter`)
  sees it, and every statement is unchanged.
- **Weakening.** Nothing that Go does and the model did correctly is removed. The newly stuck runs either wrote
  wrong bytes (HTML characters) or are runs no program in the trust base makes.
- **Tests.** `run.sh` passes in both builds at `282009cce7`: the stream test without `SetEscapeHTML(false)` keeps
  its golden, and `TestEncodeEscapeHTMLOff` checks the real output unescaped and the model stuck.
- **Nit (no build was run here).** The three `try wp_auto; try rw [Hesc]; try wp_auto` lines in
  `Encoder__Encode_{conn,resp}.lean` hide which step takes the new `If`. A wrong step would still fail at the
  following `wp_bind`, so the gates' build catches it. Explicit steps would read better.
