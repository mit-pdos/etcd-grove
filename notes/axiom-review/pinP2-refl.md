# #94 pinP2, helper refl (2026-12-16): reflect/reflectlite models and the four reflection axioms

Perennial branch `pinP2-refl` (off the pinP2 batch, `859c606ed` + the lead's `790438fc2`); etcd-grove branch
`p2-pinP2-refl/2026-12-16` (first commit: temporary pin bump to it). Go evidence is go1.26.11 (Perennial's std-lib).

## Perennial

1. **`reflect.Value.{Int, Uint, UnsafePointer}`** (and `CanInt`, `CanUint`): modelled
   (`goose/model/overlay/reflect/getters.go`, real `reflect/value.go:1444-1472`, `:2530-2563`, `:2597-2637`), so
   the translate-closure rows `*reflect.Value.Int/Uint (via fmt.intFromArg)` (`fmt/print.go:935`) and
   `*reflect.Value.UnsafePointer (via *fmt.pp.fmtPointer)` (`fmt/print.go:550`) are pinned. Int/Uint: the
   indirect data loaded and converted to its underlying predeclared type (`ConvertAt`), asserted at the type the
   kind names. UnsafePointer: modelled for kinds Pointer and UnsafePointer (the data converted to
   `unsafe.Pointer`); stuck on Chan, Map, Func, Slice, String (less defined than Go). The model's own stub functions
   (`makeMethodValue`, reached from `valueInterface` on fmt's paths; `valueMethodName`; reflectlite's `methodName`)
   are now translated with their `gomodel.Stuck()` bodies (`goose/model/overlaytools/unmodelled` no longer excludes
   them), so they are pinned too. Evidence: `goose/model/reflect/harness/diff/getters_test.go` (819 comparisons
   with the real reflect).
2. **`internal/reflectlite.Value.Len`**: modelled (real `internal/reflectlite/value.go:337-355`: arrays, slices,
   strings; channels and maps stuck), with a proved spec (`Perennial/Proof/internal/reflectlite/Value__Len.lean`:
   a Slice-kind `Value` held in a box `q ↦ s` gives `len(s)`). **`sort.SliceIsSorted`** is translated over it (the
   opaque `TrustedCode/sort.lean` is gone; `sort` imports `internal/reflectlite`, its initializer runs
   reflectlite's: `sort.initialize'` re-proved). Evidence: `diff/reflectlite_len_test.go`.
3. **`reflect.Copy`**: modelled on slices (`goose/model/overlay/reflect/copy.go`, real `reflect/value.go:2812-2867`):
   a memmove of `min(len)` elements as a copy through a fresh slice (the same final contents when the slices
   overlap); an array dst or src, a string src, and `typesMustMatch`'s panic (its message needs `rtype.String`)
   stuck. Translated; the opaque `Copy.impl` is gone. Evidence: `diff/copy_test.go` (counts and contents against
   `reflect.Copy`, all lengths 0..4, five element types, overlapping slices at every offset -3..3).
   Review rework (2026-12-16, review-trusted): Go reads dst's and src's slice headers once
   (`reflect/value.go:2852`, `:2859`); the model re-read `*ds` at each `SliceIndex`, so a copy overwriting the
   variable that holds dst's own slice went elsewhere (`type S []S; outer[0] = outer; Copy(ValueOf(outer).Index(0),
   ValueOf(S{x, y}))`). Fixed: the model indexes a snapshot (`Box(Load(slicePtr()))`); `copy_test.go` gains that
   case (the old model fails it) and `type T struct{ X []T; N int }`. Witnesses land.sh runs:
   `Perennial/Proof/reflect/Copy.lean` (Copy of two `Slice|flagIndir` Values of one slice type, disjoint
   elements: the first `min(len)` elements copied, `min(len)` returned; the k8s `growSlice` shape) and
   `Perennial/Proof/reflect/Value__{Int,Uint}.lean` (the getters at kinds Int64/Uint64 of named integer types),
   Real-use of the getters fixed to `(*EtcdServer).leaseTimeToLive` (reaches `fmt.intFromArg`).
   **`reflect.DeepEqual`: not modelled (infeasible over reflectcore).** `deepValueEqual` (`reflect/deepequal.go`)
   needs, for the two axioms' values, map iteration and lookup (`Value.MapKeys`/`MapIndex`: reflectcore has no map
   primitive, and its helpers are instantiated only at the shapes `self`/`deref self`, so a generic helper over a
   map's key and element types cannot be reached) and struct field addresses (`Value.Field`: no primitive). Adding
   them is a change to the reflection extension (`Perennial/GooseLang/Ext/Reflect/Impl.lean`: new `Shape`s or
   operations), a trusted semantics change outside this batch. A model stuck on maps would make
   `implOk_pgidSet` (two maps) and `implOk_k8s` (maps, structs) false of the body, so `DeepEqual` stays opaque.

## The four axioms (etcd-grove)

| axiom | outcome | evidence |
|---|---|---|
| `EtcdGrove.sort.SliceIsSorted.implOk` | **proved** (retired): `sort.SliceIsSorted.wp_proof` over the translated body, from Perennial's `internal.reflectlite.ValueOf.spec` and `Value.Len.spec` | `sort/slice.go:52-61` |
| `EtcdGrove.reflect.Copy.implOk` | **proved 2026-12-28** (`Value.holds` in place of the opaque `reflSliceV`; Perennial's `reflect.wp_Copy`). At the time, partial: the body is now the translated model (no opaque); the axiom stays, a statement about that body (true of it: the model copies `min(len)` elements of `v`'s slice into `w`'s and returns the count) | `reflect/value.go:2820` |
| `EtcdGrove.reflect.DeepEqual.implOk_pgidSet` | **option (a)**, unchanged: needs map primitives in reflectcore (above) | `reflect/deepequal.go` |
| `EtcdGrove.reflect.DeepEqual.implOk_k8s` | **option (a)**, unchanged: needs map and struct-field primitives | `reflect/deepequal.go` |

**`SliceIsSorted`'s spec** gains two premises (ledger entry: `/shared/tmp/ps2/pinP2/refl/ledger.md`):
`isPkgInit pkg_id.sort` (reflectlite's specs need its `isPkgInit`) and `0 ≤ sint.Z s.len` (true of every Go slice;
without it the loop's `n-1` wraps for the Lean-only length `-2^63`). The one caller, bbolt's `hashMap.Init`,
discharges both. Its results now carry `[HasExt reflectExt]` (the reflectlite model runs on the reflection
extension; `etc/gen-link.py` adds the binder to every Link above it; the robustness statements' `goExts` has the
instance, `Robustness/GoExts.lean`).

**What remains for `Copy.implOk`.** Perennial now proves `reflect.Copy.spec` (`reflect.wp_Copy`) for Values of
the form `Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #q) (23 ||| 128)` with `q ↦{dq} s`, so once
`reflSliceV` says that much, `Copy.implOk` is an instance of it. Its premise `reflSliceV w Obj sd` (`Proof/reflect/Values.lean`) is an opaque
pure predicate (G-5: it may not be set to `True`). The model reads `sd` through `w.ptr`, a pointer-any to the box
variable `MakeSlice`/`Append` allocate, so the proof needs `reflSliceV w T s` to become
`∃ q, ⌜w = Value.mk (go.tok (SliceType T)) (interface.mkOk (PointerType (SliceType T)) #q) (23 ||| 128)⌝ ∗ q ↦□ s`
(an `IProp`, no longer pure): a spec-vocabulary change of `Spec/reflect/{MakeSlice,Append,Value__Set,Copy}.lean` and
`Proof/k8s_io/apiserver/pkg/storage/etcd3/ListDefs.lean` (three uses) and the k8s list proofs over them, with
`MakeSlice`'s axiom then provable from Perennial's `reflect.MakeSlice.spec` (its box `q ↦ sl`, persisted), and
`Append`'s and `Set`'s axioms restated (Perennial has no `Append` spec). Then `Copy.implOk` is a loop proof over
reflectcore's `SliceLen`/`SliceIndex`/`Load`/`Store`/`MakeSliceAt`/`Box` specs.

No axiom added. No false axiom found.

**Builds** (VM): Perennial `lake build Perennial` plus all 105 `Link`/`Results` modules green (7613 jobs) at
`825f94288`; etcd-grove full `lake build` green (78351 jobs); `gen-link` (every mode), `gen-init`,
`gen-driver-boottable`, `gen-gryff-boot`, `gen-specs-pkginit`, `gen-k8s-deep`, `gen-raft-tla` `--check`,
`tier-check --check`, `bounds-check --check` ok. The `[HasExt reflectExt]` binder reached about 90 hand-written
linking modules (`mvcc` `Results`/`ApiResults`, `etcdserver` `Results`, the `dist/crash` `*Linked`); no top-level
statement changed (`etcd/all/TopLevelRobustness`'s proof gets `etcdNetExts_hasReflect` as a local instance).
`etc/tcb-baseline.txt`/collections not touched (the lead's): `EtcdGrove.sort.SliceIsSorted.implOk` leaves them.
