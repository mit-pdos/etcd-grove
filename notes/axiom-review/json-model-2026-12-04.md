# Review: the `models/json` change of 2026-12-04 (element dispatch, string decoder, `JSONModelScan`)

The `axiom` skill's review of the combined change to the trusted `encoding/json` model
(`notes/json-model.md`), with an independent adversarial pass (a fresh agent given the model's code and
the claim, not the author's conclusions), on branch `json-model-lean/2026-12-04`, 2026-12-04.

**The claim under review** (`models/README.md`, rows `jsoncodec/`, `json/`, `encoding/json/`): every
behaviour of Go 1.27.3's `encoding/json` that a program observes (values, error-or-not, panics) is one
of the model's; what the model does not model is stuck, never a wrong value. The three parts:

1. `models/encoding/json/model.go`, "The element dispatch" (`unmarshalElems` and its helpers, called by
   `Unmarshal` and `Decoder.Decode`);
2. `models/jsoncodec/jsoncodec.go`'s string and key decoder (T3a: escapes, surrogates, U+FFFD) and
   `FoldEq` as `strings.EqualFold`;
3. `models/json/jsongen_core.py`'s new reserved method `JSONModelScan` per root.

## Verdict

- **Part 1 refuted as first written, fixed on this branch** (CX1, CX2; CX3 a caveat of the same
  cause). After the fix: survives every attack below.
- **Part 2 survives.**
- **Part 3 survives**, one cosmetic caveat.

No counterexample reaches a proved result: the Lean side states only the dispatch's no-route case
(`Spec/encoding/json/Codec/unmarshalElems.lean`), and every shape the counterexamples use was a route
case. No bug found in Go's `encoding/json` or in etcd (nothing for `issues/`).

## Method

The adversary copied `models/` to a scratch directory (`.claude-E/jobs/94365971/tmp/advjson/`), added a
package of jsongen roots, and ran one transcript test in both builds (the real go1.27.3, and the
model through `goroot.py`'s overlay with `-tags netmodel`), diffing the transcripts. Of 128 cases, 113
were identical, 2 were stuck in the model (the safe direction), and 13 differed: the three
counterexamples below. Each was measured in Go. No Goose translation or Lean proof of a
counterexample was written: the triple of a program reaching them would be over the route cases,
which have no spec yet. A soundness hole in a trusted model is refuted by the measured difference,
and the fix is in the model.

## Part 1: the element dispatch

### CX1: a slice type's own decoding method was ignored

`unmarshalElems` took "any slice type, named or not" whose element `*T` has the generated methods,
without asking whether the slice type has its own `UnmarshalJSON` or `UnmarshalText`. Go calls those
first: `lookupArshaler` → `makeMethodArshaler`, `v2/arshal_methods.go`. Before the dispatch existed,
such a `*Ms` went to `getCodec`, which was stuck with no codec.

```go
type Ms []M                                  // M a jsongen root; Ms is not a root
func (s *Ms) UnmarshalJSON(b []byte) error { *s = Ms{{ID: 42}}; return nil }
var s Ms
json.Unmarshal([]byte(`[{"id":1}]`), &s)
if s[0].ID != 1 { panic("CX1") }   // real: 42, panics; model: 1, no panic
```

Transcript differences (12 lines):
- `Ms null`: real `ok [{ID:42}]`, model `ok nil=true`.
- A type `Mt []*M` that has only `UnmarshalText`, given an array: real `err`, model `ok [&{ID:1}]`. The model succeeded where Go errs.
- A value-receiver `UnmarshalJSON` that writes `s[0].ID = 77`: real 77, model 1.

**Fix.** `unmarshalElems` returns "no route" when `v` asserts to `Unmarshaler` or to `textUnmarshaler`
(`encoding.TextUnmarshaler`'s method set). The assertion is on `v`'s dynamic type `*Ms`, whose method
set includes the value-receiver methods.

Go's third method, v2's `UnmarshalJSONFrom`, takes `*jsontext.Decoder`. `encoding/json/jsontext` is
neither modelled nor translated, so no program of the model can declare it. This is argued, not
measured.

The dispatch's own shapes (`**T`, unnamed `*[]*T`, a named slice type without methods) are unchanged.

### CX2: the copy-back of a `*[]T` element changed values

An element `T` was decoded at a new `*T` holding a copy, then copied back. The documented deviation
said "only the address differs". It does not: when a pointer field of the element points into the
element, the decoder's writes through that pointer land in the slice's element, and the copy-back then
overwrites them.

```go
s := []M{{}}                       // M{ID int `json:"id"`; P *int `json:"p"`}, a root
s[0].P = &s[0].ID
json.Unmarshal([]byte(`[{"id":6,"p":5}]`), &s)
if s[0].ID != 6 { panic("CX2") }   // real: ID=5, panics; model: ID=6, no panic
```

Measured: real `ID=5 *P=5`, model `ID=6 *P=6`. The two agree with the members in the other order,
and on `**M` with the same aliasing (`**M` decodes in place). jsongen's "WHERE THE CLAIM STOPS"
excludes only JSON methods that reach the value; nothing there excludes data that points into itself.

### CX3: a panic recovered mid-element (caveat)

A field's `UnmarshalJSON` panics, and the program recovers. Go has already set the earlier members in
place; the model discards the copy.

```go
s := []PM{{ID: 1}}                // PM{ID int; F F}; (*F).UnmarshalJSON panics on "boom"
func() { defer func() { recover() }(); json.Unmarshal([]byte(`[{"id":5,"f":"boom"}]`), &s) }()
if s[0].ID != 1 { panic("CX3") }  // real: 5, panics; model: 1
```

Measured in Go. Whether a Perennial proof could follow the recover path through a user method's panic
is argued, not checked.

**Fix for CX2 and CX3.** A slice of non-pointer `T` is no longer taken by the dispatch (`unmarshalElem`
and the copy are gone). It goes to the codec, or is stuck with none, until Perennial models
`reflect.Value.Addr`; then it can decode in place at `sv.Index(i).Addr()`. etcd's uses are `**Member`
and `*[]*Member`, which decode in place and agreed in every case tried.

### The fix's evidence

- `models/internal/jsonpkgtest/dispatch_elems_test.go`: the `*[]Member`, `*[]Rec`, `*[]token` and
  nil `*[]Member` cases moved from the golden transcript (129 lines left, the rest unchanged) to
  `TestDispatchElemsStuck`, with three slice types with their own `UnmarshalJSON`, `UnmarshalText` and
  value-receiver `UnmarshalJSON`. These run in Go and are stuck in the model.
- `models/internal/jsonstreamtest/run.sh`: all pass in both builds.
- `Code/encoding/json.toml` (no `unmarshalElem`); the translation is regenerated.
- `Spec`/`Proof` `unmarshalElems` are re-proved for the new code: the two assertions, and
  `ElemsNone.slice` without the `modelElem` premise.

### What survives in part 1

Real and model identical, or stuck in the model (the safe direction):
- **Validation order.** A nil `v` is an error before validation. Leading and trailing whitespace is
  accepted. Trailing data is an error and leaves the target unchanged: `x`, `[`, `]`, `\v`, U+00A0, a
  BOM, NUL. So are 18 malformed arrays (`[1 2]`, `[,]`, `01`, `1.`, `-`, `1e`, a raw tab in a
  string, `\x`, `\u12`, `tru`, `nul`, `[{1:2}]`, ...).
- **Nesting depth inside an ignored member.** The limit falls at the same place in both: `*[]M`
  decodes ≤9998 and errors at ≥9999; `**M` decodes ≤9999 and errors at ≥10000.
- **`null`.** On the pointer, the slice and the elements; nil elements; merging into existing pointers
  and into stale elements within capacity.
- **Errors mid-array.** The first error is kept and decoding goes on; lengths and partial elements
  agree.
- **Slice shape.** A non-array leaves the slice unchanged. Capacities after growth agree for start
  capacities 0, 1 and 3 and for 1–17 elements (3→6→12→24).
- **Duplicate and case-folded keys.** `{"id":1,"id":2,"ID":3,"Id":4}` gives 4 in both.
- **`Decoder.Decode`.** A stream of `*[]*M` and `**M` with `null`, a wrong kind and a truncated tail
  agrees.

## Part 2: the string and key decoder

**Survives.**
- 1,000,000 random strings from a generator independent of the repository's: random bytes, malformed
  UTF-8 sequences of 2–4 bytes, `\u` escapes biased to surrogates, and bad escapes. `Valid` agreed
  with real `Unmarshal`'s error-or-not on every one, and `Str` was byte-identical on all 832,777 valid
  ones.
- Key matching agreed: the Kelvin sign U+212A ↔ `k`; ſ ↔ `s`; an exact match before a fold; the first
  field in field order among folds; `ab` ≠ `a_b`; escaped keys; keys with invalid UTF-8; and
  `\ud800A\udc00\ud800𐀀` → `�A��𐀀`.
- From the source: v2's `foldName` narrows the candidates, then v1's `MatchCaseSensitiveDelimiter`
  requires `strings.EqualFold`, which is `FoldEq`.

## Part 3: `JSONModelScan`

**Survives.** A root with a `JSONModelScan` method on `*T` or `T`, or one promoted by embedding, is
refused (reserved).

Caveat: a root with a *field* named `JSONModelScan` is not refused by jsongen. The generated code then
fails to compile (field and method of one name), which is safe, with a poor message.

Not tested: non-root user code declaring the reserved methods itself (it relies on the gates).

## Error values (non-claim, unchanged)

The model leaves `Offset` at zero, and an element's error is jsongen's `*jsoncodec.Error`, not
`*UnmarshalTypeError`. A program can see this by a type assertion. `model.go` and the README state it as
a non-claim (only the error's nil-ness is claimed). This stays sound while no Lean spec reveals an error's
dynamic type, which none does today.
