# pinC helper "pstd": Perennial standard-library keys of the #94 closure rows (2026-12-16)

The translate-closure rule (`etc/PinCheck.lean`, "The translate-closure rule") found names-only entries of
Perennial's standard library called by translated bodies that axioms of this repository pin. All are now
pinned in Perennial (branch `pinC-stdlib`, commit on top of the pin `8cc0b761b`; this branch's first commit is
the temporary pin bump to it). Go sources: go1.26.11 (Perennial's standard library).

| KEY | via | outcome | Go |
|---|---|---|---|
| `strings.CutPrefix` | grpc `Server.handleStream` | translated (over `internal/stringslite.CutPrefix`, translated too) | `strings/strings.go:1281`, `internal/stringslite/strings.go:115` |
| `strings.trimLeftUnicode` | `strings.TrimLeft` | translated (over `utf8.DecodeRuneInString`, already translated, and `strings.ContainsRune`, translated now, over the `IndexRune` model) | `strings/strings.go:1029`, `:72` |
| `slices.Contains[...]` | net/http `Server.shouldConfigureHTTP2ForServe` | translated (with `slices.Index`) | `slices/slices.go:117`, `:96` |
| `math.Float32bits` | `encoding/binary.encodeFast` | translated (as `Float64bits`) | `math/unsafe.go:24` |
| `sync.poolCleanup` | `sync.init.0` | translated, with the zero-initialized package variables `allPools`, `oldPools` it moves (`sync.initialize'` now allocates them; Perennial's `Proof/sync/initialize.lean` gains two `wp_GlobalAlloc` steps). Never called: the model's `runtime_registerPoolCleanup` records nothing (`goose/model/overlay/sync/pool.go:106`) | `sync/pool.go:257`, `:289`, `:293` |
| `sync/atomic.OrUint64` | `*atomic.Uint64.Or` | trusted opaque `OrUint64.impl` (`TrustedCode/sync/atomic.lean`): no Go body (`doc_64.go:79`; `asm.s:114` jumps to `internal/runtime/atomic.Or64`), no fetch-or primitive in the semantics | `sync/atomic/type.go:203` |
| `runtime.Stack` | net/http `conn.serve` | trusted opaque `Stack.impl` (`TrustedCode/runtime.lean`): `getg`, `systemstack`, `traceback` are runtime internals | `runtime/mprof.go:1701`; caller `net/http/server.go:1900` |
| `encoding/binary.dataSize` | `encoding/binary.Write` | trusted opaque `dataSize.impl` (new `TrustedCode/encoding/binary.lean`): reflection the reflect model lacks (`Type().Elem()`, `NumField`, `structSize` `sync.Map`) | `encoding/binary/binary.go:698` |
| `*encoding/binary.encoder.value` | `encoding/binary.Write` | trusted opaque `encoder.value.impl` (same file): reflection walk (`Field`, `CanSet`, `Int`/`Uint`/`Float`/`Complex`) | `encoding/binary/binary.go:914` |

New frontier: the translated bodies call only entries already pinned by the same package classes (checked by
the full gate run below); the four opaques stop the walk.

Classes added: `binary.WriteUint8.wp_proof` (`Proof/encoding/binary/WriteUint8.lean`) takes
`[_root_.Perennial.math.Assumptions]` besides `encoding.binary`'s (`encodeFast` calls `math.Float32bits` and
`Float64bits`; `encoding/binary`'s `Assumptions` do not include `math`'s). Its one caller,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/Link.lean`, gets the instance from the etcdserver package's.
The other axioms' binders for these keys (grpc, net/http, bridge, etcd_dist) are the grpc and http helpers'.

No spec changed (premise or post), no axiom added or retired, nothing found false.

## Trusted changes (Perennial), verbatim

`Perennial/Code/sync/atomic.toml`, in `trusted`:

```
  # `OrUint64` (assembly, asm.s: a jump to internal/runtime/atomic.Or64): an `opaque` body
  # (TrustedCode/sync/atomic.lean), nothing claimed; `Uint64.Or` calls it (etcd-grove#94)
  "OrUint64",
```

`Perennial/Code/runtime.toml`:

```
# `Stack` (mprof.go: stops the world and walks goroutine stacks with the runtime's traceback): an
# `opaque` body (TrustedCode/runtime.lean), nothing claimed; net/http's `conn.serve` calls it on a
# handler panic (etcd-grove#94).
trusted = ["Gosched", "callers", "buildVersion", "Stack", ...]
```

`Perennial/Code/encoding/binary.toml`:

```
# `dataSize` and `(*encoder).value` (binary.go), `Write`'s reflection path for a value the fast path
# (`intDataSize`) does not cover: they walk the value by `reflect` (`Kind`, `Type().Elem()`,
# `NumField`, `Field`, the `structSize` cache, a `sync.Map` keyed by `reflect.Type`), which the reflect
# model does not provide. `opaque` bodies (TrustedCode/encoding/binary.lean), nothing claimed
# (etcd-grove#94).
trusted = ["dataSize", "encoder.value"]
```

The `opaque` declarations (each docstring ends with the standard sentence of `TrustedCode/strings.lean`:
"**An `opaque` body, not a model**: nothing here says what it does. ... Perennial claims nothing about it: a
client that calls it states what it relies on as its own trust-boundary assumption."):

- `opaque OrUint64.impl [GooseExts] [GoGlobalContext] : val` — "`OrUint64(addr *uint64, mask uint64) (old
  uint64)` (go1.26.11 `sync/atomic/doc_64.go:79`, no Go body; `asm.s:114`: a jump to
  `internal/runtime/atomic.Or64`, an atomic fetch-or): `Uint64.Or` calls it (`type.go:203`). Not modelled: the
  semantics has no fetch-or primitive, and no program verified with Perennial is known to call it."
- `opaque Stack.impl [GooseExts] [GoGlobalContext] : val` — "`Stack(buf []byte, all bool) int` (go1.26.11
  `runtime/mprof.go:1701`): formats the calling goroutine's stack trace (with `all`, every goroutine's, after
  `stopTheWorld`) into `buf` with the runtime's `traceback`, and returns the number of bytes written. Not
  translated: `getg`, `sys.GetCallerPC`/`GetCallerSP` (compiler intrinsics), `systemstack` and the traceback
  walk over the binary's tables are runtime internals the semantics does not have. net/http's `(*conn).serve`
  calls it when a handler panics (go1.26.11 `net/http/server.go:1900`)."
- `opaque dataSize.impl [GooseExts] [GoGlobalContext] : val` — "`dataSize(v reflect.Value) int` (go1.26.11
  `encoding/binary/binary.go:698`): the encoded size of a value of fixed size, or -1; `Write` calls it on its
  reflection path (`binary.go:424`), for data the fast path (`intDataSize`) does not cover. Not translated: it
  switches on `v.Kind()`, takes `v.Type().Elem()` and `v.Len()`, caches struct sizes in `structSize`, a
  `sync.Map` keyed by `reflect.Type` (`binary.go:692`), and `sizeof` walks the type's fields (`NumField`,
  `Field`): reflection the reflect model does not provide."
- `opaque encoder.value.impl [GooseExts] [GoGlobalContext] : val` — "`(*encoder).value(v reflect.Value)`
  (go1.26.11 `encoding/binary/binary.go:914`): encodes `v` into the encoder's buffer by reflection, `Write`'s
  reflection path (`binary.go:431`). Not translated: it switches on `v.Kind()` and walks arrays, structs
  (`NumField`, `Field`, `CanSet`, `Type().Field(i).Name`) and slices, reading the scalars with `v.Bool()`,
  `v.Int()`, `v.Uint()`, `v.Float()`, `v.Complex()`: reflection the reflect model does not provide."

Commit trailer: `Semantics-Witness: none (narrowing: names-only entries become translated real bodies or opaque
bodies that claim nothing)`; no `Real-use` (no behaviour is modelled).
