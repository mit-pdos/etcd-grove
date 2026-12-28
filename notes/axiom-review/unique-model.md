# The model of `unique` (`models/unique/handle.go`): review (2026-12-24)

An independent reviewer, without Lean, ran Go programs against go1.27.3's `unique` and the model. **Verdict: faithful for the one type a
verified program makes handles of, `net/netip`'s `addrDetail{isV6 bool; zoneV6 string}`; not for every type.**

## Differences a program can see (none reachable from a verified program)

| Program | Go | Model |
|---|---|---|
| `Make(0.0)` dropped, garbage collection, `Make(-0.0).Value()` | -0 | +0 |
| a pointer in a dropped handle, with `runtime.AddCleanup` | the cleanup runs | never |
| the same, a `weak.Pointer` to it | becomes nil | never |
| the same, with `runtime.SetFinalizer` | runs | never |
| `Make(unsafe.String(buf))`, then `buf` changed | the handle keeps its value (Go clones strings) | the value changes |

Cause: Go's entries are weak and its strings cloned; the model's entries are permanent and keep the value as given. For `addrDetail` neither
shows: `==` is identity on it, and it holds no pointer that a program can watch. `unique.Make` is called in translated code only by `net/netip`, and the
proof's keys (`unique.detailKeys`) are that type's only. Another package of the programs calls it in Go, `k8s.io/apimachinery`'s
`meta/v1/fieldsv1_string.go`, on strings; its type `FieldsV1` is opaque in the translation, so nothing reaches the model. **A new user of `unique`
in translated code must be checked against this table.**

## What agreed

79 transcript lines (type identity, NaN, zeros, embedded and blank fields, map keys, formatting, reflection); 13 values without a hash, with
the same panic values; 400,000 random pairs; 16 goroutines with panics and collections, plain and `-race`; Go's own tests of `net/netip` and
`net/url` over the model. `etc/goose.py --check` found the netip functions translated from Go's own source.

Initialization order moves: `net` now initializes `net/netip` first. No dependence on that order was found, by reading only.

## The tests

15 broken versions of the model were tried on `models/internal/uniquedifftest`. Its first version missed five, caught one in some runs and one
only with `-race`. Cases were added for each, and `run.sh` runs `-race` too. A first version of the model itself (values not boxed with
their type) had been wrong, and was found by the tests.

Not checked: Go's internal tests of `unique` on the model; other platforms than linux/amd64; all schedules.
