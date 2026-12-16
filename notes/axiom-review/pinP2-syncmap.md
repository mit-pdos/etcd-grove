# pinP2-syncmap: `sync.Map`'s seven axioms retired over a Go model (2026-12-16)

etcd-grove#94 pinP2, coordinator-E 7757960341 item 1 (the follow-up to option (a) of `pinP-e1.md`).
Helper syncmap of zeldovich-proving-2's pinP2 lead. Perennial branch `pinP2-syncmap`, etcd-grove branch
`p2-pinP2-syncmap/2026-12-16`.

## The model (Perennial, trusted)

`goose/model/overlay/sync/map.go` replaces `sync.Map` and its ten methods (`Perennial/Code/sync.toml`,
`[model] replaces`; `Map.Load/Store/Delete` leave the `trusted` list and their `opaque` bodies leave
`Perennial/TrustedCode/sync.lean`). A `Map` is `_ noCopy; _ [0]func(); root atomic.Pointer[mapRoot]`,
its root allocated at the first use (`mapGetRoot`: a compare-and-swap of a new root from `nil`, else a
load of the root set), as Go's trie root is (`ht.init`, `internal/sync/hashtriemap.go:30-62`, called
first by every method), so that a `Map` copied after its first use shares its contents with the
original, as in Go; `Clear` stores a new root (Go's replaces the trie's root,
`hashtriemap.go:522-528`), detaching only the cleared copy. A `mapRoot`'s `head` points to an immutable
list of entries (`key, value any; deleted bool; next *mapEntry`), newest first, a deletion being a
tombstone. A writer pushes its entry by a compare-and-swap of `head` and retries on failure; a reader
loads `head` and walks the list, which nobody writes after it is published.

(Rework after the trusted-base review, 2026-12-16: the first version kept `head` in the `Map` itself,
so a copy made after the first use shared only the immutable list; `m.Store(1,1); m2 := m;
m2.Store(1,2); m.Load(1)` gave 1 where Go gives 2. `TestSyncMapCopy` now checks Go's three results:
a store through the copy seen through the original, a new key too, `Clear` of the copy detaching it.)

- Why not a mutex and a Go map: a `Mutex`'s ownership holds an `inv`, which is not timeless, and
  QuePaxa keeps `syncMapOwn` inside an invariant and needs it timeless. `ownPointer` is timeless,
  and so are the persistent points-tos of published entries.
- The overlay's API check keeps the exported API and the type's kind and comparability. The real
  `Map` is not comparable, because `HashTrieMap` has func fields. Hence the blank `_ [0]func()`.
- Panics:
  - The key is checked by `mapCheckKey`: `probe := make(map[any]any); probe[key] = nil`.
  - `runtime.mapassign` hashes first (`internal/runtime/maps/runtime.go:226`). An unhashable key
    panics with interhash's `hash of unhashable type T` (`runtime/alg.go:185`), the same text as
    `HashTrieMap`'s hash. A lookup in a nil or empty map would give `mapKeyError`'s different text
    (`internal/runtime/maps/map.go:893`).
  - A nil receiver: every method dereferences `m` (`mapGetRoot`'s compare-and-swap of `root`) before the check, as the real
    `ht.init()` does first (`internal/sync/hashtriemap.go:64`).
- Every method is modelled, at most with Go's behaviours. Each has a MODEL: comment citing
  `sync/map.go` and `internal/sync/hashtriemap.go` (go1.26.11).
  - `CompareAndSwap` and `CompareAndDelete` compare the old value with `==`. On a non-comparable
    value this panics, as Go does.
  - `Range` skips keys it has seen, using a `seen` Go map.
- Go evidence:
  - `goose/model/overlaytests/syncmap_test.go` passes on the real library and under the overlay,
    and with `-race` in both:
    - random sequential operations against a reference map, CAS and CAD included;
    - the exact panic texts on an empty and a full map;
    - a nil receiver;
    - NaN keys;
    - Range stopping early;
    - concurrent use;
    - copies after the first use sharing the contents, `Clear` detaching, a copy of a zero map separate.
  - Go's own `sync` tests pass under the overlay (`TestMapMatchesRWMutex`, `TestMapMatchesDeepCopy`,
    `TestMapMatchesHashTrieMap`, `TestConcurrentRange`, `TestConcurrentClear`, ...), except two:
    `TestIssue40999` checks that a deleted key is collected, but the model keeps every entry, so it
    hangs; `TestMapRangeNoAllocations` counts allocations, and `mapGetRoot` allocates a root before
    its compare-and-swap. Memory, not behaviour: both are added to `etc/model-tests.sh`'s skip list,
    with their reasons.
- Real use: `raxos/replica/src.ClientBatchStore.Add` (Load, then Store); `Get` (Load), `Remove` (Delete).

## Where the proofs are

In Perennial, in its spec/proof layout (`etc/gen-link.py`): `Perennial/Proof/sync/MapDefs.lean` (the
ownership `sync.ownMap`, its laws, the atomic steps under a method's atomic update),
`Perennial/Spec/sync/{Map__Load,Map__Store,Map__Delete,mapGetRoot,mapCheckKey,mapLookup}.lean` and their
proofs in `Perennial/Proof/sync/`, linked in `Perennial/Proof/sync/Link.lean` (`sync.Map.wp_Load`, ...).
`sync.ownMap m M` is `root`'s whole `ownPointer` at `nil` with `M = ∅` (unused), or, once the root `r` is
set, `root`'s persistent `ownPointer` to `r` (the model's `Clear`, the only other writer of `root`, has no
spec) with `r`'s whole `head` and the persistent points-tos of the list from it, denoting `M`. The
`Semantics-Witness:` of the Perennial commit is `Perennial/Proof/sync/Map__Load.lean`. etcd-grove's
`syncMapOwn`/`strKey` are abbreviations of Perennial's `sync.ownMap`/`sync.mapStrKey`, its laws and the
three `wp_proof`s Perennial's results; its spec statements are unchanged.

## The seven axioms (etcd-grove)

| axiom | outcome | how |
|---|---|---|
| `syncMapHtm_tp` | retired | `Map`'s field is no longer a `HashTrieMap`. `MapDefs.lean` restates `sync.Map`'s and `mapEntry`'s `TypedPointsto` instances as the generated definitions word for word, without `sync`'s `Assumptions`, so `syncMapOwn` keeps its binders. |
| `syncMapHtm_ivt` | retired | Same reason: `IntoValTypedUnderlying` of both types by `solve_into_val_typed_struct`. |
| `syncMapOwn_timeless` | theorem | `syncMapOwn` is Perennial's `sync.ownMap` (above): `ownPointer`s and persistent points-tos, all timeless. |
| `syncMap_own_zero` | theorem | The zero `Map`'s `root` points-to is `ownPointer … null`, the unused, empty map. |
| `sync.Map.Load.implOk` | retired; `wp_proof` a theorem | Proved over the translated body. `mapGetRoot` installs or learns the root without committing; the load of the root's `head` commits with the contents unchanged; `mapLookup` walks the immutable list. |
| `sync.Map.Store.implOk` | retired; `wp_proof` a theorem | It takes effect at the successful CAS of the root's `head`, which commits `M.insert k v`. `mapGetRoot`, a load or a failed CAS leaves the update uncommitted (`mapAU_root_cas`, `mapAU_head_load_abort`, `mapAU_head_cas`). |
| `sync.Map.Delete.implOk` | retired; `wp_proof` a theorem | As Store, with a tombstone: it commits `M.delete k`. |

`Proof/sync/MapWitness.lean`, the axioms' witness, is deleted.

## Spec changes and callers

These are vocabulary changes only: `syncMapOwn` is a definition instead of an `opaque`. No statement,
premise or post changed. The ledger entry is `/shared/tmp/ps2/pinP2/syncmap/ledger.md`.

The `wp_proof`s keep their hypothesis-free signatures: they are Perennial's linked results, base tier.
QuePaxa's TopLevelRobustness passes them unchanged.

Gate data:
- `etc/challenges/quepaxa.toml`: the seven entries are dropped. Its header's axiom count was already
  stale and is left for the lead, with the tcb collections.
- `etc/axiom-tok-allow.txt`: the three `trunc` lines and their comment are dropped.
- Comments updated: QuePaxa's `Hyp.lean` and `StoreInst.lean`, and `Spec/sync/Map__*.lean`.
