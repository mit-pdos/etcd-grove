# Fresh review: the fixed `sync.Map` trust boundary (axioms 11-17, 2026-12-04)

By a reviewer subagent of zeldovich-coordinator, with the `axiom` skill, for coordinator-E on behalf
of Upamanyu (#50: "a fresh `axiom` review of the fixed `syncMapOwn` and of specs 11-17 ... from the
code, not from h65's conclusion"). Read from `origin/lean` at `2fb0af0870` (Perennial pin
`8ca9f0245`, Go go1.27.3 `sync/map.go`, `internal/sync/hashtriemap.go`). The verdict below was reached
before reading the earlier reviews (`quepaxa-serve-wild-syncmap.md`'s verdict sections, `syncmap-crash/`);
the comparison with them is the last section. Notes and Go tests only; no Lean file changed, nothing
built in Lean.

**Verdict: no counterexample; all seven survive.** One documentation caveat (D1, on 11's
docstring and `MapWitness.lean`'s claim of what the witness shows) and one evidence gap (E1, no full
linearizability check) remain; neither makes an axiom false.

## Targets (exact text)

The list is every `axiom` naming `syncMapOwn` or `sync.Map`'s memory (`git grep -n 'syncMapOwn'`):
`Proof/sync/MapDefs.lean` and `Proof/sync/Map__{Load,Store,Delete}.lean`; nothing else declares one
(QuePaxa's `Hyp.lean` bundles 15-17 as `MapSpecs`; `StoreInst.lean` restates `ClientBatchStore`'s
generated instances over 11/12, all proved). There is no `Swap`, `LoadAndDelete`, `LoadOrStore`,
`Range`, `Clear` or `CompareAnd*` spec (QuePaxa's `ClientBatchStore.printStore` calls `Range` and is
unproved).

The vocabulary (a definition, trusted):

```lean
opaque syncMapOwn [GooseExts] [GooseInterp] {hlc : HasLC} {GF : BundledGFunctors}
    [hG : HeapGS hlc GF] (m : Loc) (M : GMap GoString GoInterface) : IProp GF :=
  iprop(True)
abbrev strKey [GooseExts] [GoGlobalContext] (k : GoString) : GoInterface :=
  interface.mkOk go.string #k
```

- **11** `syncMapHtm_tp {hlc} {GF} [hG : HeapGS hlc GF] : TypedPointsto (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface)` (instance, high).
- **12** `syncMapHtm_ivt : IntoValTypedUnderlying (GF := GF) (internal.sync.HashTrieMap GoInterface GoInterface) (internal.sync.HashTrieMap.underlying go.any go.any)` (instance, high; its `TypedPointsto` is 11 at the section's `hG`).
- **13** `syncMapOwn_timeless (m) (M) : Timeless (syncMapOwn (hG := hG) m M)`.
- **14** `syncMap_own_zero (m) : ⊢ typedPointsto (GF := GF) m (zero_val sync.Map) (DFrac.own 1) ==∗ syncMapOwn (hG := hG) m ∅`.
- **15** `sync.Map.Load.wp_proof`: `∀ m k Φ, ⊢ isPkgInit sync -∗ (AU <{ ∃∃ M, syncMapOwn m M }> @ ⊤, ∅ <{ syncMapOwn m M, COMM Φ (PairV #((M !! k).getD interface.nil) #((M !! k).isSome)) }>) -∗ WP (m @!! *sync.Map @!! "Load") #(strKey k) {{ Φ }}`.
- **16** `sync.Map.Store.wp_proof`: the same with `∀ v : GoInterface`, post `syncMapOwn m (M.insert k v), COMM Φ #()`, call `... "Store" #(strKey k) #v`.
- **17** `sync.Map.Delete.wp_proof`: post `syncMapOwn m (M.delete k), COMM Φ #()`, call `... "Delete" #(strKey k)`.

(15-17 at `hG : HeapGS HasLC.hasLC GF`; their WPs are at the same `hG`.) Also read: the restated
instances `syncMap_typed_pointsto`/`syncMap_into_val_typed`/field accesses (identical to Perennial's
generated `sync.Map` ones, `GeneratedProof/sync.lean:247-302`, but for the instance of the field),
Perennial's `TypedPointsto`/`IntoValTypedUnderlying` classes (`Golang/Theory/PostLifting.lean:158,333`),
`typedPointsto`'s `⌜l ≠ null⌝` (`typedPointsto_unseal_eq`), `wp_GlobalAlloc`, `HeapGS`/`goose_irisGS`
(`GooseLang/Lifting.lean:759-850`), `goose_local_init` and the crash frame (`GooseLang/DistAdequacy.lean`).

## Claims, in plain words

1. The map's memory is owned through a typed points-to that only allocation (12) produces; at fraction 1 it is exclusive.
2. A zero `sync.Map` (whole points-to of `zero_val`) is an empty map; the points-to is consumed.
3. The ownership `syncMapOwn hG m M` is a resource of one process's heap (`hG`), timeless, no other law.
4. For a string key (`any(string)` only), `Load`/`Store`/`Delete` never panic and take effect at one point: `Load` returns `(M[k], true)` or `(nil, false)`, `Store` sets `M[k] := v` for any interface value, `Delete` removes `k` (no-op if absent).

## The Go code (go1.27.3)

`sync.Map` is `struct { _ noCopy; m isync.HashTrieMap[any, any] }`; every method forwards
(`sync/map.go`). `Store` is `Swap`, `Delete` is `LoadAndDelete` (`hashtriemap.go:199,359`). The paths
to a panic in the three: the key hash (`ht.keyHash`, the `map[any]any` hasher: panics on an unhashable
dynamic type, never on a `string`); `"ran out of hash bits"` in `Load` (`:82`), `Swap` (`:231`), `find`
(`:457`), `LoadAndDelete`'s pruning (`:342`) and `expand` (`:181`): each needs a path of 16 indirect
nodes, which `expand` creates only for two different hashes and stops at their first differing
nibble below the shared prefix, a full-hash collision going to the entry's overflow list (`:170-174`);
`entry()`/`indirect()` on the wrong node kind (`:708,715`), excluded by the `isEntry` checks. Values are
compared only by `CompareAndSwap`/`CompareAndDelete` (`valEqual`); `Swap`/`LoadAndDelete` pass
`valEqual = nil` (`find(key, hash, nil, ...)`, `lookupWithValue`). Keys compare with `e.key == key`
(interface equality, which panics only for two values of one uncomparable type: never two strings).
Initialization is lazy (`init`/`initSlow` under `initMu`); before it, a `HashTrieMap` is all zero
bytes, so a copy of an unused map is an independent empty map, and a copy of a used one shares
`root`.

## Attacks tried

Each with why it fails; Go tests in `syncmap-fixed-review/` (below).

**A1. Duplicate ownership by a second zero points-to at one location.** 14 consumes
`typedPointsto m (zero_val Map) (own 1)` = `structFieldRef … "_#0" m ↦ noCopy` (empty struct) ∗
`structFieldRef … "m" m ↦ htm` (11) ∗ `⌜m ≠ null⌝`. A second one needs a second `own 1` of 11's
points-to at the same location. 11 is an opaque instance: no lemma produces its points-to but 12's
`wp_alloc_def` (fresh allocation: `GoAlloc`, `wp_GlobalAlloc`'s `GoAlloc` then `AngelicExit` if not the
global's address), `DFractional` splits and joins (never above 1), and `typedPointsto_agree`. Fails in
the logic. (In the intended model it fails only because 11's points-to is the heap ownership of the
`HashTrieMap`'s cells: D1.)

**A2. Copy after first use** (copylocks). Go: a copy after even one `Load` shares the trie
(`TestCopyAfterUseShares`: `b := a` after `a.Load("x")`, `b.Store("k",1)` is seen by `a`), and storing a
zero `Map` over a used one empties it (`TestZeroStoreEmptiesUsedMap`). Both need a load or store of the
map's memory, whose points-to 14 consumed; every way Go copies a value (assignment, argument,
`range` copy, `append` regrowth, struct copy) is a `GoLoad`/`GoStore` of it or of an enclosing value
whose typed points-to contains it (`structFieldRef`, slice/array elements). No proof reaches it. A copy
before first use is fine in both (`TestCopyBeforeUseIndependent`).

**A3. The zero value.** `zero_val Map` is the only Map value a proof can hold (12's load returns the
points-to's value; every Map value enters memory from an allocation of `zero_val` or a load of one);
Go's zero `Map` is empty in every place it can live: local, package variable, `new`, `&sync.Map{}`, a
zeroed struct's field, array and slice elements (`TestZeroValues`). A nil `*sync.Map`: 14 needs
`m ≠ null` (`typedPointsto`'s `⌜l ≠ null⌝`), so no `syncMapOwn null M`.

**A4. Crash/restart and several machines (the `HeapGS` indexing).** The WP of 15-17 is
`goose_irisGS` of `hG.goose_globalGS`/`hG.goose_localGS`: the state interpretation is the process's
heap. `syncMapOwn` and 11 take the same `hG`. A restarted process (the crash frame quantifies over the
restart's `L'`, `DistAdequacy.lean:626-633`) and each machine (`goose_local_init` allocates a fresh
heap name, `na_heap_init`) get their own `GooseLocalGS`, so a generation-1 or machine-1
`syncMapOwn ⟨G, L₁⟩ (globalAddr M) M₁` kept in an invariant is not an argument of generation 2's
`Load` (whose AU is over `syncMapOwn ⟨G, L₂⟩`), and 15 instantiated at `⟨G, L₁⟩` gives a WP over
`L₁`'s state interpretation, which generation 2's adequacy does not use. Restart in Go:
`TestRestartEmpty` (the package variable is empty again in every process).

One sub-attack the indexing does not syntactically block: the obligation is `∀ L'` (and the nodes'
`HO` is `∀ L`), so a proof may case-split `L' = L₁` classically and, in that branch, use the stale
ownership. That branch is unrealizable in a model where `syncMapOwn hG m M` is the ownership of `m`'s
cells in `hG`'s heap: with `L' = L₁` the stale ownership and generation 2's own `globalAddr M ↦` (or
the new heap's authoritative state, which lacks or zeroes those cells) are two `own 1` fragments of one
ghost location, so the resources are invalid and whatever the branch proves is vacuous; adequacy's
actual `L'` is freshly allocated. No counterexample.

**A5. Non-string keys.** 15-17 take `#(strKey k)` only, `interface.mkOk go.string #k`. A named string
type is another key in Go (`TestNamedStringIsAnotherKey`) and its `any` carries its own type, not
`go.string`, so no spec applies to it; an unhashable key panics in Go (`TestUnhashableKeyPanics`) and
has no spec. Equal byte strings are one key in both (`GoString` is the bytes). Since every specified
call uses a string key, the map holds only string keys, which `M` describes entirely; no comparison of
two uncomparable keys can occur.

**A6. Values: nil, typed nil, interfaces, uncomparable.** `Store(k, nil)` then `Load` gives
`(nil, true)` = `(getD (some nil), isSome)`; a typed nil `(*T)(nil)` and an `error(nil)` come back
exactly as stored (`TestNilAndTypedNilValues`); uncomparable values (`[]int`) are stored and replaced
without panic, `CompareAndSwap` on one panics but has no spec (`TestUnhashableKeyPanics`).

**A7. Concurrent `Range`, other methods.** No spec for `Range`, `Clear`, `Swap`, `LoadAndDelete`,
`LoadOrStore`, `CompareAnd*`: a proof cannot call them, so `Range`'s non-snapshot iteration and the
value comparisons are unreachable. No other axiom of the trust base takes a `*sync.Map` and calls
methods on it internally (`git grep`).

**A8. Atomicity (15-17 as logically atomic).** Reads are lock-free (`root.Load`, `children[i].Load`,
overflow chain), writes take the indirect node's lock and re-check `dead`; `Swap` replaces an entry
node by a fresh one with one slot store; `LoadAndDelete` unlinks with one store and prunes empty
indirect nodes, marking them `dead` under parent and child locks. The delicate case is a `Load` that
walked into an indirect node just pruned while the key was reinserted at the parent: the `Load` read
the parent's slot before the pruning, the pruning needs the node empty (the key absent then), and the
reinsertion can only happen after the pruning, so the `Load` interval contains a point where the key
is absent. `TestPresentKeyNeverMissed` stresses the consequence (a key present throughout, only
overwritten, is never missed while other goroutines expand and prune around it; 3M loads plus 4
concurrent readers, also under `-race`): 0 misses. Not a full linearizability check (E1).

**A9. Timelessness (13).** `syncMapOwn` is the ownership of heap state (no later inside); a timeless
interpretation exists (any ghost or heap ownership of a discrete resource). Opening it from an
invariant without a later gives nothing a heap points-to does not.

**A10. Cross-world** (the skill's check). No law here is an entailment from persistent cells to a
pure fact: 14 consumes `own 1`, 13 is a typeclass fact, 15-17 are WPs. Nothing to extract in a fake
heap.

**A11. Lean consistency.** `opaque syncMapOwn … := True` is an opaque constant (not unfoldable);
11/12 are inhabited by Perennial's `sorry` instances at each heap (`MapWitness.lean`). 15-17 constrain
the behaviour of methods Perennial translates names only (`MethodResolve (*sync.Map) "Load"`: the
method set is declared, Perennial's `Code/sync.lean:2261`, no body), as every names-only trust-boundary
axiom does; not a `sync.Map`-specific gap.

## Caveats

**D1 (documentation; no counterexample).** 11's docstring says the axiom "claims only that some typed
points-to of the type exists, which any `TypedPointsto` instance of an axiomatized type satisfies …
`True` points-tos … would do … No statement about `sync.Map`'s behaviour follows from it", and
`MapWitness.lean` presents `witOwn := True` and Perennial's instance as the witnesses. True in Lean
(consistency), but not the soundness argument: jointly with 14-17, 11 must be interpreted as an
exclusive heap ownership. With a `True`-like instance, `⊢ m ↦ zero_val Map` would hold at every
non-null `m`, 14 would give two `syncMapOwn m ∅` for one live map, and `Store` through one then
`Load` through the other would prove `ok = false` where Go returns `true`. Lean cannot exploit it
(11 is opaque), but a future change that defines 11 (or Perennial defining its `HashTrieMap` instance)
must make it exclusive. Suggested wording: "11 is to be read as the exclusive ownership of the
`HashTrieMap`'s memory in `hG`'s heap (`own 1` produced only by allocation); 14-17 are sound only under
that reading". Likewise `witOwn := True` witnesses 13-14 alone: 15 over it would let a client pick any
`M`. (`MapWitness.lean` says 15-17 have no in-logic witness, which is right.)

**E1 (evidence).** Logical atomicity of 15-17 rests on reading the code and on consequence tests (the
earlier `examples/stdlib/syncmap` and A8's); no porcupine check over a map model.

## Go evidence

`notes/axiom-review/syncmap-fixed-review/` (own `go.mod`, no dependencies):

    cd notes/axiom-review/syncmap-fixed-review && GOWORK=off GOTOOLCHAIN=go1.27.3 go test -count=1 -v .
    cd notes/axiom-review/syncmap-fixed-review && GOWORK=off GOTOOLCHAIN=go1.27.3 go test -count=1 -race .

Measured 2026-12-04, go1.27.3 linux/amd64: all nine pass (`ok 0.90s`; `-race`: `ok 12.4s`).

## Comparison with the earlier reviews (read after the verdict above)

`quepaxa-serve-wild-syncmap.md`'s self-review and h65's section, and `syncmap-crash/`:

- **Agree** on the Go side (no panic for string keys; values never compared; overflow list; the
  zero map; `Store(k, nil)`), on copy after use and two owners in one heap (consumed `own 1`), on the
  named string key, and on cross-world (nothing to extract).
- **Agree** that h65's crash/multi-machine refutation is closed by the `hG` index: re-derived here
  from the WP's dependence on `hG` (A4), independently of h65's argument. Added: the `∀ L'` case split
  of the restart obligation (and of the nodes' `HO`), which the index does not block syntactically,
  and why it is still sound (A4's last paragraph).
- **Differ (D1)**: the self-review says 11 "alone has a model (a points-to that is always `False`)"
  and the docstring says any instance would do; h65 accepts 11/12 as "Perennial's own `sorry`
  statements". This review finds the set's soundness depends on 11's exclusivity, which neither the
  axiom nor its docstring states. Not a counterexample; a wording fix.
- **Added**: Go tests for typed-nil and `error(nil)` values, every zero-value location, copy before use
  being independent, copy after a `Load` alone sharing state, a zero store emptying a used map,
  restart emptiness, unhashable keys and `CompareAndSwap` on uncomparable values panicking (why the
  specs exclude them), and the pruning stress for atomicity.
