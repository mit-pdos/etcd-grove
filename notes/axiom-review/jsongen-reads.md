# Review: jsongen's READS change (commit `928d3bc778`, branch `jsongen-addr/2026-12-03`)

**Target.** `models/json/jsongen_core.py` at `928d3bc778` ("jsongen READS: encode at the value's
address, read only encoded fields"): `Schema.exact`, the widened `Schema.sensitive`, and the new
READS section of the module docstring. The claims under review:

1. for every accepted set of types the emitted code still behaves as Go 1.27.3's encoding/json
   (bytes, error-or-not, decoded values, user methods called in order on the same receivers), and the
   change alters none of that;
2. (READS, new) where the value being encoded has an address, the emitted code reads no memory cell
   the real encoder does not read: no accepted program in which a goroutine writes some cell
   concurrently with `Marshal` is race-free with real encoding/json and racy with the emitted code.

**Method.** An independent reviewer, given the commit and Go's source
(`$GOROOT/src/encoding/json/v2/arshal_default.go`, `arshal.go`), not relying on the author's tests.
Experiments in a temporary package `models/internal/jsonrevx` (same-package mode, and a codec-mode
subpackage `codec/`), removed afterwards; Go 1.27.3, `GOWORK=off go test [-race] -tags netmodel`.
The old core (`928d3bc778^`) was run from a scratch copy
(`/home/ubuntu/.claude-C/jobs/fd2397cc/tmp/review/oldcore/`) on the same inputs for comparison.
The test programs are reproduced below in short form.

## Findings (confirmed by running)

### F1. READS is false for `exact` structs: a copy reads the same cells, but earlier than Go (claim 2 refuted; also claim 1)

`exact` argues that copying an exact struct is harmless because the copy reads "the same memory". It
is the same set of cells, read at a different time. Go reads each field in place when it reaches it
(`makeStructArshaler`, `arshal_default.go`:1145-1153, `va.Field(f.index0)`), so user code that runs
while an earlier field is encoded (a MarshalJSON method) comes before the read of a later field.
The emitted `jenc_T(b, *x, d)` reads every field when it makes the copy, before any method runs. A
non-sensitive struct type is copied at every addressable position: the root pointer
(`JSONModelMarshalPtr`, jencAny's `case *T`), a pointee (`jenc_P_T`'s `*v`), a slice element
(`for i, x := range v`), and a by-value field inside `jencA_` (`jenc_F(b, p.F, d)`).

Input (accepted, `TA` exact, `Hook`'s value-receiver method does not make it sensitive):

```go
type Hook int
func (h Hook) MarshalJSON() ([]byte, error) { if hook != nil { hook() }; return []byte("1"), nil }
type TA struct { A Hook `json:"a"`; B int `json:"b"` }
type TB struct { L []TA `json:"l"`; P *TA `json:"p"`; V TA `json:"v"` }
```

- *Race (claim 2).* A writer goroutine stores `g.B` in a loop until it sees `stop` closed;
  `hook = func() { close(stop); wg.Wait() }`; then `Marshal(g)`, `g := &TA{}`, 50 times. Real
  encoding/json reads `B` only after the method returned, which is after the writer's last store
  (ordered by the WaitGroup), so `go test -race` reports nothing (`ok`). The generated
  `(*TA).JSONModelMarshalPtr`'s `jenc_TA(make([]byte, 0), *x, 0)` reads `B` before calling the
  method: `WARNING: DATA RACE` in `(*TA).JSONModelMarshalPtr`.
- *Bytes (claim 1), one goroutine.* `hook = func() { g.B = 7 }`:

  | position | real | generated |
  |---|---|---|
  | root `&TA{}` | `{"a":1,"b":7}` | `{"a":1,"b":0}` |
  | slice element `&TB{L: []TA{{}}}`, hook writes `g.L[0].B` | `"l":[{"a":1,"b":7}]` | `"l":[{"a":1,"b":0}]` |
  | pointee `&TB{P: &TA{}}`, hook writes `g.P.B` | `"p":{"a":1,"b":7}` | `"p":{"a":1,"b":0}` |
  | by-value field `&TB{}`, hook writes `g.V.B` | `"v":{"a":1,"b":7}` | `"v":{"a":1,"b":0}` |

Not introduced by this commit: the old core gives the same differences and the same race. But the
commit adds the READS claim, and the race above contradicts it as stated. Any user code reached
inside an exact struct triggers it: a value-receiver MarshalJSON field, a pointer field `*U` whose
type has a pointer-receiver method (a pointer field does not make the struct sensitive), a `[]Hook`
field, an `any` field. (Only the `Hook` case was run. The others follow from the emitted code: none
of these fields makes the struct `sensitive`.)

**Suggested fix.** Either (a) encode every struct that is encoded by default at its address wherever
it has one (`sensitive` true for all of them, so `exact` is no longer needed). The reads are then
those of `struct_enc_body` with base `p`: each field read when it is reached, in Go's order. Or (b)
make `exact` also require that no encoded field except the last can run user code (no type with
`menc` and no `any` in the field's type closure, through pointers and slices). In either case, state
in the doc that the claim covers timing as well as the set of cells read.

### F2. Slice elements are read through a copy of the slice header (claim 1; pre-existing)

Go's slice encoder takes `n := va.Len()` once and then reads `va.Index(i)` per element
(`arshal_default.go`:1505, 1529-1530), which reads the slice header from memory again each time.
`jenc_S_T(b, v []T, d)` takes the header by value. Input `&TB{L: []TA{{}, {}}}`, where the hook (first
call only) sets `g.L = []TA{{B: 5}, {B: 6}}`: real `"l":[{"a":1,"b":0},{"a":1,"b":6}]`, generated
`"l":[{"a":1,"b":0},{"a":1,"b":0}]`. If the method shortens the slice, Go's `Index` panics and the
codec does not. The generated code reads less here, never more, so READS is not affected. **Fix:**
encode a slice reached at an address through a pointer to its header (`(*p)[i]` per element, with
the length taken once), or make it a precondition (below).

### F3. Decoding: the target slice is grown in place by Go, and only stored at the end by the codec (claim 1; pre-existing)

Go's slice decoder grows the target field itself (`va.Value.Grow(1)`, `va.SetLen(cap)`,
`arshal_default.go`:1571-1583). The codec appends to a local `s` and stores `*p = s` at the end.
Input `TD{L []UH}` with `func (*UH) UnmarshalJSON` recording `len(g.L)`, decoding `{"l":[1,2,3]}`:
the methods see lengths real `[1 2 4]` and generated `[0 0 0]`. The final values agree. The codec
writes the target less often and later, so a race-free program cannot become racy through this. It
is a behaviour difference observable by a method.

**F2 and F3 share a cause:** user methods that observe or modify the value being encoded or decoded.
A precondition in WHERE THE CLAIM STOPS would cover them most cheaply: "a JSON method does not read
or write, nor synchronize with a goroutine that reads or writes, memory of the value Marshal or
Unmarshal is processing". F1's race needs the "synchronize" clause. F1 is the only one that falsifies
the new claim, so it should be fixed in the code (fix (a) or (b)), not only documented.

## Checked and consistent

- **`exact` on layout** (same-package mode, `jencA_` vs `jenc_` in the emitted code checked by hand):
  - Not exact, as expected:
    - a struct embedded twice whose second copy's fields are dominated (`D1{Inner; C1}`, `C1{Inner}`);
    - an unexported embedded struct with an unexported field (`S2{inner}`);
    - an embedded pointer whose fields are all dominated (`S3{X int; *P3}`);
    - an unexported embedded non-struct (`S5{myint; X int}`);
    - two embedded structs with equal-depth colliding names (`S9`);
    - a self-embedding through a pointer (`S15{X int; *S15}`).
  - Exact, as expected:
    - an embedded empty struct (`S6`);
    - an embedded pointer reached through to a pointee with an unexported field (`S10{*P10}`): only
      the pointer is copied, and the pointee's fields are encoded at `&v.P10.X` (`faddr` from
      `nil_conds`);
    - an embedded empty struct with a JSON name (`S16`).
  - Unexported fields have type id -1 in the dump (`jsondesc.go`:201) and make the struct not exact.
  - `exact` is a whitelist: every case it does not understand returns False, which is safe.
- **READS on cells, under -race.** A writer stores every cell Go does not read in all of these shapes
  (dominated fields, `inner.z`, `myint`, the unreached embedded pointers `S3.P3` and `S15.S15`,
  `P10.y`) while `Marshal` runs on `&R` and on pointers to each field. Real: no race. New core: no
  race. Old core: 13 race reports, so the test can detect the bug the commit fixes.
- **Codec mode** (`codec/`, roots `Holder{A any; Q *S2; QS []*S2; SS []S2; NS NamedS}`, `S2`, `D1`):
  under -race with concurrent stores of `S2.inner.z` and `Marshal` of `&Holder` with `A` holding `*S2`
  and with `A` holding `**S2` (jencAny's `case **S2` → `jenc_P_S2(*x)` → `jencA_S2(v)`), of `*S2`,
  `**S2`, `*[]S2`, `*NamedS`, and of a `[]*S2` value, there is no race. Real is race-free too.
- **Copies that remain are Go's own:**
  - jencAny's `case T: jenc_T(x)` copies an `any`'s boxed value, which no program can write;
  - jencAny's `case **T` copies only the `*T` cell, which Go reads too;
  - slices of pointers, `any` or slices copy pointer, interface or header words, which Go reads too;
  - a value-receiver MarshalJSON or UnmarshalJSON copies the whole value, and Go does the same
    (`va.Interface()` or the method wrapper);
  - `JSONModelMarshal`'s value receiver copies only out of an interface box. The model asserts
    `JSONModelMarshalPtr` first (`models/encoding/json/model.go`:118-125), which has a pointer
    receiver.
- **Decoder:** it never reads or writes a whole struct. Fields are decoded through `&p.F`, a nil
  pointer is replaced by `new(T)`, as Go does, and the slice elements are zeroed inside a fresh local
  slice. The only difference found is F3's timing.
- **Pointer-receiver method calls are unchanged.** A struct that is newly sensitive has no field with
  a pointer-receiver method reached without an embedded pointer, since such a field would have made
  it sensitive before. So its `jencA_` passes `&p.F` only to field types whose sensitivity also comes
  from READS, and these have no method calls of their own. In the commit's regenerated files
  (jsonetcd, jsondifftest, jsonpkgtest) no line with `MarshalJSON`/`UnmarshalJSON` changes; only
  `jenc_T(*x)` becomes `jencA_T(x)`. The generated regression tests pass for the experiment's types in
  both modes.
- The random differential test (`models/internal/jsongenrand`, `JSONGEN_RAND_TYPES=8`,
  `JSONGEN_RAND_SEED=7000`) with the new core: passes (`ok`, 1331 s). This is the author's harness and was run as a check, not
relied on as evidence.

## Verdict

**Unsound** (claim 2, READS, as stated). F1 gives an accepted program that real encoding/json runs
race-free and the emitted code runs with a data race, and the same mechanism changes the bytes in a
single goroutine. The change itself is a strict improvement: every race it targets is gone, and it
introduces no new difference. Its new guarantee becomes true with fix (a) or (b) of F1. F2 and F3 are
older behaviour differences that a method can observe, best stated as a precondition.

## The author's response (2026-12-03, upamanyus worker, session fd2397cc)

- **F1, F2 and F3 are made a stated precondition** (WHERE THE CLAIM STOPS, "a JSON method ... that
  reaches the value being encoded or decoded"), as were the previous review's findings that are
  behaviours of a method observing the value. The argument that this covers F1's race: without such a
  method nothing in the encoding orders a concurrent write between the codec's reads and the real
  encoder's, so a write to an encoded cell races with real encoding/json as well; and a cell the
  encoder does not read is never read by the codec (the fix). A concurrent writer released by a
  method is the case the precondition excludes.
- **Fix (b) of F1 was implemented and tried, then not kept.** `exact` also required that no encoded
  field before the last can run user code (its own MarshalJSON, or an `any`). That makes go-vsr's
  `DoViewChange`, `StartView` and `NewState` sensitive (a `log.Logs` field, which has a MarshalJSON,
  before the last), which changes the generated `jencAny` that `Vr`'s `PayloadEnc.lean` proves, and
  so vr's Goose translation and the proof. With the precondition stated for F2/F3 in any case, (b)
  bought nothing a program meeting it can observe. Fix (a) (every struct sensitive) also changes
  `membership.Member`'s generated code, which etcd's proofs cover. Either is a follow-up if the
  precondition is to be lifted, together with F2's per-element slice header read.
- With (b) the F1 program was a regression test that failed on the old core (`{"a":1,"b":0}` for
  real `{"a":1,"b":10}`) and passed on (b); it is not committed, since it breaks the precondition.
- The generated files are unchanged by the response (only the core's documentation changed);
  `membership.Member`'s and go-vsr's same-package files stay byte-identical to `lean`'s.
