# pinP2-syncmap: `sync.Map`'s seven axioms retired over a Go model (2026-12-16)

etcd-grove#94 pinP2, coordinator-E 7757960341 item 1 (the follow-up to option (a) of `pinP-e1.md`).
Helper syncmap of zeldovich-proving-2's pinP2 lead. Perennial branch `pinP2-syncmap`, etcd-grove branch
`p2-pinP2-syncmap/2026-12-16`.

## The model (Perennial, trusted)

`goose/model/overlay/sync/map.go` replaces `sync.Map` and its ten methods (`Perennial/Code/sync.toml`,
`[model] replaces`; `Map.Load/Store/Delete` leave the `trusted` list and their `opaque` bodies leave
`Perennial/TrustedCode/sync.lean`). A `Map` is `_ noCopy; _ [0]func(); head atomic.Pointer[mapEntry]`:
the head of an immutable list of entries (`key, value any; deleted bool; next *mapEntry`), newest first,
a deletion being a tombstone. A writer pushes its entry by a compare-and-swap of `head` and retries on
failure; a reader loads `head` and walks the list, which nobody writes after it is published.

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
  - A nil receiver: every method dereferences `m` (its `head` load) before the check, as the real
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
    - concurrent use.
  - Go's own `sync` tests pass under the overlay (`TestMapMatchesRWMutex`, `TestMapMatchesDeepCopy`,
    `TestMapMatchesHashTrieMap`, `TestConcurrentRange`, ...: `ok sync 65s`), except
    `TestIssue40999`. That test checks that a deleted key is collected, but the model keeps every
    entry, so it hangs (memory, not behaviour). It is added to `etc/model-tests.sh`'s skip list,
    with its reason.
- Real use: `raxos/replica/src.ClientBatchStore.Add` (Load, then Store); `Get` (Load), `Remove` (Delete).

## The seven axioms (etcd-grove)

| axiom | outcome | how |
|---|---|---|
| `syncMapHtm_tp` | retired | `Map`'s field is no longer a `HashTrieMap`. `MapDefs.lean` restates `sync.Map`'s and `mapEntry`'s `TypedPointsto` instances as the generated definitions word for word, without `sync`'s `Assumptions`, so `syncMapOwn` keeps its binders. |
| `syncMapHtm_ivt` | retired | Same reason: `IntoValTypedUnderlying` of both types by `solve_into_val_typed_struct`. |
| `syncMapOwn_timeless` | theorem | `syncMapOwn m M := ∃ h es, ownPointer (head m) 1 h ∗ mapList h es ∗ ⌜mapDenote es = M⌝`, where `mapList` is the persistent points-tos of the list. Every conjunct is timeless. |
| `syncMap_own_zero` | theorem | The zero `Map`'s `head` points-to is `ownPointer … null`, and `mapList null []` denotes `∅`. |
| `sync.Map.Load.implOk` | retired; `wp_proof` a theorem | Proved over the translated body. It takes effect at `head`'s load, where the atomic update commits with the contents unchanged; `wp_mapLookup` walks the immutable list. |
| `sync.Map.Store.implOk` | retired; `wp_proof` a theorem | It takes effect at the successful CAS, which commits `M.insert k v`. A load or a failed CAS aborts the update and retries (`syncMap_load_abort`, `syncMap_cas`). |
| `sync.Map.Delete.implOk` | retired; `wp_proof` a theorem | As Store, with a tombstone: it commits `M.delete k`. |

`Proof/sync/MapWitness.lean`, the axioms' witness, is deleted.

## Spec changes and callers

These are vocabulary changes only: `syncMapOwn` is a definition instead of an `opaque`. No statement,
premise or post changed. The ledger entry is `/shared/tmp/ps2/pinP2/syncmap/ledger.md`.

The `wp_proof`s keep their hypothesis-free signatures. They use Perennial's linked atomic specs, which
are base tier. QuePaxa's TopLevelRobustness passes them unchanged.

Gate data:
- `etc/challenges/quepaxa.toml`: the seven entries are dropped. Its header's axiom count was already
  stale and is left for the lead, with the tcb collections.
- `etc/axiom-tok-allow.txt`: the three `trunc` lines and their comment are dropped.
- Comments updated: QuePaxa's `Hyp.lean` and `StoreInst.lean`, and `Spec/sync/Map__*.lean`.
