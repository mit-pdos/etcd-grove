# #94 pinP (helper e1): the standard-library axioms over Perennial's new opaque bodies (2026-12-16, zeldovich-proving-2)

Perennial's branch `pinP-stdlib-pins` (`faf012e57`, the design #94 7757947606, approved by coordinator-E
7757960341) makes the functions below goose `trusted` with `opaque X.impl [GooseExts] [GoGlobalContext] : val`
in `Perennial/TrustedCode/<pkg>.lean`, and the packages' generated `Assumptions` pin their table entries to
them (`X_unfold : FuncUnfold X [] X.impl`; `sync`'s `Map.TypeAssumptions.ptr_M_unfold : MethodUnfold (ptr
Map.ty) "M" Map.M.impl`; `time`'s `Time.TypeAssumptions.Format_unfold : MethodUnfold Time.ty "Format"
Time.Format.impl`). Perennial claims nothing about them.

**The N recipe, here.** In each axiom's file, `X.implSpec impl` is the old spec with `impl` where the table
entry was (a method's: `App (Val impl) (Val #recv)` applied to the arguments, as `MethodUnfold` gives it); the
axiom is `X.implOk [<pkg>.Assumptions] : X.implSpec X.impl` (the old binders, `go.Semantics` included, plus
the package's `Assumptions`); the old `X.wp_proof` is a theorem from it (`func_unfold`, or `wp_start`/
`method_unfold` and the call step), which takes the package's `Assumptions` (every caller has it through its
own package's `Assumptions`). No statement a caller uses changed: no spec change, no ledger entry.

**Proved instead?** None of these functions is translated (each is an opaque in Perennial for the reason its
docstring gives: `genSplit`'s `len(s)+1` overflow, `unicode` tables, `reflectlite.Value.Len`,
`internal/sync.HashTrieMap`, `godebug`/`goto`, `appendFormat`, `fmt`'s scanner, `os.Stdout`), so none can be
proved over its body.

| axiom (new) | was | Go (go1.26.11, Perennial's std-lib) | outcome |
|---|---|---|---|
| `EtcdGrove.strings.SplitN.implOk` | `EtcdGrove.strings.SplitN.wp_proof` | `strings/strings.go:333` (`genSplit`, `:290`) | witness `λ s sep n, nil` (`genSplit`'s `n == 0` result, `:291-292`); post `∃ xs, sl ↦* xs` by `ownSlice_nil` |
| `EtcdGrove.strings.ToLower.implOk` | `EtcdGrove.strings.ToLower.wp_proof` | `strings/strings.go:727` | option (a): no witness |
| `EtcdGrove.sort.SliceIsSorted.implOk` | `EtcdGrove.sort.SliceIsSorted.wp_proof` | `sort/slice.go:52` | option (a): no witness |
| `EtcdGrove.sync.Map.Load.implOk` | `EtcdGrove.sync.Map.Load.wp_proof` | `sync/map.go:47` | option (a): no witness |
| `EtcdGrove.sync.Map.Store.implOk` | `EtcdGrove.sync.Map.Store.wp_proof` | `sync/map.go:52` | option (a): no witness |
| `EtcdGrove.sync.Map.Delete.implOk` | `EtcdGrove.sync.Map.Delete.wp_proof` | `sync/map.go:76` | option (a): no witness |
| `math.rand.Seed.implOk` | `math.rand.Seed.wp_proof` | `math/rand/rand.go:400` (`if randseednop.Value() != "0" { return }`, `:401-402`) | witness `λ seed, ()` |
| `EtcdGrove.rand.Float64.implOk` | `EtcdGrove.rand.Float64.wp_proof` | `math/rand/rand.go:468`, `(*Rand).Float64` `:189` | witness `λ _, 0` (the `float64` 0.0, in `[0, 1)`); the post is `∃ x : w64, True` |
| `EtcdGrove.time.Time.Format.implOk` | `EtcdGrove.time.Time.Format.wp_proof` (unused by any result) | `time/format.go:639` | witness `λ t layout, ""` |
| `EtcdGrove.time.Time.Format.implOkBroken` | `EtcdGrove.time.Time.Format.wp_proofBroken` | `time/format.go:639` | witness `λ t layout, ""` (the same model: `timeStampOk ""`, no `/`, no NUL) |
| `EtcdGrove.fmt.Sscanf.implOk` | `EtcdGrove.fmt.Sscanf.wp_proof` | `fmt/scan.go:113` | option (a): no witness |
| `EtcdGrove.fmt.SscanfWalName.implOk` | `EtcdGrove.fmt.SscanfWalName.wp_proof` | `fmt/scan.go:113` | option (a): no witness |
| `raxos.hyp.fmt.Println.implOk` | `raxos.hyp.fmt.Println.wp_proof` | `fmt/print.go:314` | witness `λ a, (0, nil)` (the slice given back); QuePaxa calls Perennial's `fmt.Println` |

The witnesses (`X.implOk_witness`, in the axiom's file) are the statement with the opaque replaced by the
closed `λ` term, over the file's section classes only (no class the axiom lacks), resting on Lean's three
axioms (`#print axioms`, below).

## Option (a) findings (coordinator-E 7742572960): "witness needs a shared model of ..."

- **`strings.ToLower`**: witness needs a shared model of `strings.ToLower` computing `strings.lowersTo`
  (`Proof/strings/Lower.lean`): a closed lowering loop over the string's bytes that maps `A`-`Z` to `a`-`z`,
  `C4 B0` (`İ`) to `i`, `E2 84 AA` (KELVIN SIGN) to `k`, keeps other ASCII bytes and leaves a byte `>= 0x80`
  elsewhere in the result (so it is no `lowerWord`), with the pure lemma that its result is `w` exactly when
  `lowersTo s w` for every `lowerWord w`. Not written in this batch (a recursive GooseLang string loop and
  its Löb induction); a Go model of `ToLower` in Perennial (`goose/model`, ASCII path plus those two runes)
  would serve every client.
- **`sort.SliceIsSorted`**: witness needs a shared model of `reflectlite.Value.Len` (or `SliceIsSorted`
  itself): the loop `for i := n-1; i > 0; i-- { if less(i, i-1) { return false } }` needs `n`, the length of
  the slice behind the `any` argument `interface.mkOk (SliceType t) #s`, for EVERY element type `t` (the
  axiom quantifies over `t`). A closed term cannot read it: `TypeAssert`/`TypeAssert2` name one type,
  `TypeAssertUnderlying2` has semantics only at integer and string types, and the reflection extension
  (`internal/reflectcore`'s `SliceLen` over `FuncResolveAt`) is not among the axiom's classes (only
  `[GooseExts]`, no `HasExt reflectExt`). A Go model of `SliceIsSorted` over Perennial's `reflect` model, or
  `reflectlite.Value.Len` in the reflectlite model (today `!Value.Len`), would make it translatable and
  provable.
- **`sync.Map.Load`/`Store`/`Delete`**: witness needs a shared model of `syncMapOwn` (`Proof/sync/MapDefs.lean`,
  an opaque `IProp` defined as `True`): `Load`'s post returns `M !! k` through the atomic update, so a model
  body must keep the map's contents, and `syncMapOwn` must then be its ownership, jointly with
  `syncMap_own_zero` (the zero value's points-to becomes the empty map) and `syncMapOwn_timeless`. That is
  the `goose/model` Go model of `sync.Map` (a mutex and a `map[any]any`) coordinator-E asked for as a
  separate follow-up (7757960341 item 1), over which the three axioms become theorems.
- **`fmt.Sscanf`** (both axioms, one opaque `fmt.Sscanf.impl`): witness needs a shared model of `fmt`'s
  scanner, `fmt.scanInt` (`"%d"`, `Spec/fmt/Sscanf.lean`) and `fmt.scanWalName` (`"%016x-%016x.wal"`,
  `Proof/fmt/WalName.lean`): one body must meet both, and `SscanfWalName`'s post fixes the error and the stored
  values wherever `scanWalName str = .ok a b`, so the model must parse hexadecimal runs, the literal `-` and
  `.wal` and Go's space rule (`mayBeSpace`). (`Sscanf`'s `"%d"` alone has a degenerate witness, a body that
  always returns an error and stores nothing, which its post's error disjunct allows; it says nothing of the
  joint consistency with `SscanfWalName`, so it is not offered.)

## Files outside the axioms' own

- `etc/axiom-tok-allow.txt`: the three `trunc` lines `sync.Map.{Delete,Load,Store}.wp_proof` -> `.implOk`.
- `etc/challenges/quepaxa.toml`: the allowed-axiom entries `sync.Map.{Load,Store,Delete}.wp_proof`,
  `math.rand.Seed.wp_proof`, `raxos.hyp.fmt.Println.wp_proof` -> `.implOk`.
- Not touched (the lead's): `etc/tcb-baseline.txt`, `etc/tcb-collections/*.txt`, `etc/pin-baseline.txt` name
  the old axioms. `old/bbolt/` copies of `ToLower`/`SliceIsSorted` are not built: left.

## Checked (VM, against Perennial `faf012e57`)

- `#print axioms` of the six witnesses (`strings.SplitN`, `math.rand.Seed`, `rand.Float64`,
  `time.Time.Format`, `time.Time.Format.implOkBroken`, `raxos.hyp.fmt.Println`): `[propext, Classical.choice,
  Quot.sound]` each.
- Targeted builds, green: the 13 changed modules; their callers (`client/v3` `Link` and `InitLinked`,
  `net/url` `Results`, `zap` and grpc `encoding/proto` `InitLinked`, `authwork`, `grpcdriver`, `bbolt`, `mvcc`,
  `backend`, `v3rpc`, `wal` and `recipes` `Link`s, QuePaxa's and Gryff's `TopLevelRobustness`, Gryff's
  `RandHyps`). No caller needed an edit: each has the package's `Assumptions` through its own.
