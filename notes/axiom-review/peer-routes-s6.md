# Review: the #85 S6 peer-route axioms (`/version`, `/members/hashkv`) and `store.hashByRev.spec`

Independent adversarial review (`axiom` skill), 2026-12-05, of the drafts on `i85-rax/2026-12-05` @ `689af47a18`
(none linked yet). Go: the etcd fork `upamanyus/etcd` at `d60ae05` (`.lake/go-src/etcd`), go1.27.3. The reviewer
did not write the axioms.

| target | file | verdict |
|---|---|---|
| T1 `etcdhttp.versionHandler.wp_proofRaft` (`.specRaft`) | `Spec/…/etcdhttp/versionHandlerRaft.lean`, `Proof/…/etcdhttp/versionHandlerRaft.lean` | **survives** (attacks below) |
| T2 `EtcdServer.HashKVHandler.wp_proofRaft` (`.specRaft`) | `Spec/…/etcdserver/EtcdServer__HashKVHandlerRaft.lean` and its Proof file | **survives**; implied by T3 |
| T3 `mvcc.store.hashByRev.spec`, reviewed as if it were an axiom | `Spec/…/storage/mvcc/store__hashByRev.lean` | **survives**; the smaller trust base of the two |

No counterexample program: no attack reached a state that a Go program can build and in which Go panics.

## The claims

- T1: `versionHandler(sp, serveVersion)` returns a non-nil function. Each call, lent a reader slot of `sp.bemu`
  (`srvBemuReader sp`) and a reader token of `sp`'s store (`mvccReaders γ 1`, tied to `sp.kv` by
  `verStoreOk sp γ`), returns without a panic, gives both back and answers `405`/`200`. The panicking
  case (after `Cleanup`, etcd-io/etcd#22189) is excluded only by the store token.
- T2: `s.HashKVHandler()` returns a handler. Each request, lent `levelTok 0 ∗ mvccReaders γ 1`, returns
  and answers one of `405/400/412/200`. `srvLgReader s` is taken and given back.
- T3: `s.hashByRev(rev)` at any `rev`, with `isStore s γ ∗ storeReaderC s γ`, returns `storeReaderC` and
  an error that is `nil`, `ErrCompacted` or `ErrFutureRev`.

T3 ⊢ T2: `HashKVHandler.spec` is proved over `hashByRev.spec`, and `specRaft_of_spec`
(`RouteAxCheck.lean`) holds. So a counterexample to T2 refutes T3, and the attacks on the hashKV walk below
apply to both.

## Attacks tried

### A1. A malformed key in the `Key` bucket (T2, T3): fails

Go: `kvHasher.WriteKeyValue` calls `BytesToRev` on every key of the bucket (`hash.go:61`), and
`BytesToBucketKey` (`revision.go:98-110`) panics on a length other than 17/18, on a missing `_`, or on a
negative main or sub revision. `unsafeHashByRev` walks the **whole** bucket (`UnsafeForEach`, `hash.go:37`),
while `store.restore` ranges only over `[rev 1, max)`. So a db whose `Key` bucket holds `"\x00"` opens
under `NewStore` and then panics in `hashByRev`. That is real in Go.

The proved specs do not admit such a store:
- Every way to get `isStore` is the real-backend `NewStore` (`kb = some d`: no spec produces `kb = none`).
  Its pre `restoreImageM d γb L r` gives the full view of the bucket: in mode off,
  `kbViewC … (bucketMap L)`; in mode on, `kbViewC … (bucketOfEnts ents)` with `entsCutAt`. Through
  `keyView` (`InvStore.lean:2072`) that view is the backend's `Key` bucket **exactly**. The API
  constructors take `mvccStorageFor`, whose `snap.imageOk D L c u` (`Api/SnapImage.lean:567`) pins every
  `Key` entry of the opened file's data `D` to `bucketOfEnts ents`. Every key is therefore
  `revBytes ⟨W64 r, W64 i⟩ tomb` with `LogB L` (`r` and `i` below `2^63`), which is well formed and not
  negative.
- To write a bad key afterwards, a put session's `Unlock` needs the whole view `bView γ 1` and has to rebuild
  the lock's resource `W` (the store's `lateW`) from `relog`. A key outside `bucketMap` cannot rebuild it.
  The opener's leftover `bOpen` shares are enough to call `Lock`, but not to get through `Unlock`.
- The physical bucket is thin of the logical view (`thinV`: compaction only deletes), so the walk sees a
  subset of well-formed keys.

**Correction to the drafts' docstrings:** they say "the backend model does not track that every
`Key`-bucket key is well formed". It does: the store's view is the whole bucket. What is missing for a proof
is the read side, a spec of `UnsafeForEach` over `Key` that yields only the view's keys (`keyForEach`).

### A2. Malformed meta values (T1): fails

Go: `DetectSchemaVersion` (`schema.go:85-108`) does not panic on a malformed `storageVersion`:
`semver.NewVersion` returns an error, and `UnsafeReadStorageVersion` then returns `nil`. It also does not
panic on missing `consistent_index`/`term` (`0,0`, an error). It panics only when one of the two is
present and shorter than 8 bytes (`cindex.go:44,49`).
- The first start opens a fresh backend.
- A restart's backend is opened with `metaIs D π.m0` (`bootstrapBackend.metaSnap.law`): both keys are
  `encMeta`, absent at 0 and 8 bytes otherwise.
- `applySnapshot`'s new backend is the received image, certified by `srvImage`, a leader's own backend.
- A program cannot write the server's meta: `s.Backend()` (`EtcdServer__Backend.lean`) gives only
  `srvBeRO d`, which has no `bOpen` share, so `batchTx.Lock` cannot be called. A hook key also needs
  `hkPut`, which only the commit hooks have.
- The only writers are `UnsafeSave` (`PutUint64`) and `UnsafeSetStorageVersion` (`v.String()`).

Separately, the pre of T1 states nothing about the meta bucket. Its truth here rests on the server's
reachable states, as the docstring says, and on the (unproved) `metaSnap` law that bootstrap already takes.
That is not new trust.

### A3. Closing or swapping the backend under the read (T1, T2, T3): fails

- **`Cleanup`** (`server.go:948-968`) is the only close of the current `s.be`. `Cleanup.spec` takes
  `mvccReaders γ mvccReaderN` of the store at `srvKVAddr s ↦□ kv` (the same field as `verStoreOk` and
  `hkvSrvOk`) and gives none back. Its closed backend `d` is both `s.be` (`srvBeAddr s ↦½ d.be`, bemu's
  ghost) and the store's (`mvccBackend γ q (etcdStorage d)`). Store tokens come only from `New`/`NewStore`,
  `mvccReaderN` per fresh `γ`; `mvccReaders` is sealed, and its laws only split and join
  (`mvccReaders_split.law`) or consume all of them (`mvccClosed_rest.law`). `isMvcc kv γ` is made only for a
  freshly returned `kv`. So while a request holds a token, no `Cleanup` of that server has started.
- **`applySnapshot`** (`server.go:1071-1160`): `bemu.Lock()` is held from `OpenSnapshotBackend` through
  `s.kv.Restore(newbe)` to `s.be = newbe`. The old backend is closed after `Unlock`, after the auth store has
  moved (lines 1145-1160). A `/version` reader holds `bemu.RLock` for the whole read, so it sees one backend,
  and that backend is open.
- **hashByRev across `Restore`:** `hashByRev` releases `s.mu` before the walk (`kvstore.go:191`), so a
  `Restore` and the old backend's `Close` can start while it walks. This read is the only one that drops
  `s.mu` before its walk. It is still safe in Go. `tx.RLock()` is taken under `s.mu.RLock` (line 189), so
  before any `Restore`. `Backend.Close` → `CommitAndStop` → `batchTxBuffered.commit` takes
  `readTx.Lock()`, which waits for the walker's `RUnlock`. No interleaving gives the walk a nil `tx`. (Proof
  note: `hashByRev`'s eventual proof must account for the walker's old-backend reader across `Restore`.
  `Restore` takes back "exactly the old backend's tokens" (`retiredAt`), so the walker's share must be
  retired after its `RUnlock`. That is a provability question; the axiom's claim is true of Go.)
- **Defrag** takes `readTx.Lock()` before swapping bolt's db, so it waits for the reader too (the Go test's
  load includes defrags).
- **Other closes:** `bootstrappedBackend.Close` and NewServer's `b.Close()` (`server.go:306`) run before or
  instead of returning a server. `s.Backend().Close()` needs `bOpen 1`, which only `mvccClosed_rest` gives,
  with every token.

### A4. Other panics on the paths (T1, T2, T3): none found

- `rev` at the extremes: a `rev > 0` outside `[compactMainRev, currentRev]` is an error. `rev = 0` means
  `currentRev`, which is at most `2^63 - 5` (the revision budget), so `rev + 1` cannot overflow.
  `rev ≤ 0`, `MinInt64` included, goes to `kvindex.Keep`. There `doCompact`/`keep` (`key_index.go:238-290`)
  index `g.revs[len-1]` only for non-last generations (never empty) and `g.revs[revIndex]` only when
  `!g.isEmpty()`. Measured at `-5` and `MinInt64`, `200`.
- `unsafeForEach`'s error is only the visitor's, which is `nil`, so `hashErrOk` holds.
- T1: `ClusterVersion` goes through `semver.Must(NewVersion(v.String()))`. That round trip is stable for a
  parsed version, and it is covered by the proved `clusterVersionMono` path, not by this axiom.
  `serveVersion`'s `json.Marshal` of three strings cannot fail.

### A5. Counted resources: balanced

- T1: no counted resource in the pre. The handler's `Rs = srvBemuReader sp ∗ mvccReaders γ 1` is lent and
  returned (`handlerFnFor`: `Rs -∗ WP … {{ Rs ∗ … }}`).
- T2: `srvLgReader s` in and out. `levelTok 0 ∗ mvccReaders γ 1` is lent and returned.
- T3: `storeReaderC s γ` in and out.

Nothing is minted.

`/version`'s `readTx.RLock` uses no backend reader slot of its own. Its bound rests on the docstring's
count: thread bound `2^28` plus `httpProcSlots` `2^29`, which is below `2^30`. T1 takes no
`ThreadBoundLe` premise, whereas T2 takes `2^30`. Exceeding `rwmutexMaxReaders` would need about `2^30`
live goroutines, which no Go program reaches, so there is no counterexample here. For consistency with the
bounds plan, T1 should name its bound the way T2 does (low priority).

### A6. The hashkv blocking after `Cleanup`

`TestAfterCleanup` shows `/version` panics after `Cleanup` while `/members/hashkv` blocks. **It does not
matter:**
1. A WP is partial correctness, so a block is no counterexample.
2. The state is excluded by the store token in any case (A3).

It would matter only if the token argument failed. Then T2/T3 would at most hang there, and T1 would be
refuted by the known panic.

## Not tried

- A closed Lean counterexample. Reaching T1/T2's pre from a Go program needs a real `EtcdServer`:
  `kv`, `be`, `bemu` and `cluster` are unexported, so the only route is `NewServer` and the peer mux, itself
  under `NewPeerHandler_dist`'s axiom.
- bbolt-level page corruption: that is bbolt's `Open`/`fileHolds` trust, not these axioms.
- A malicious peer's snapshot image: the network's `srvImage` premise.

## Recommendation

All three survive. Two changes are suggested and not applied:
- T3, axiomatized instead of T2, is the smaller trust base. It is the same Go fact, one function lower, and
  it makes the proved route linked.
- Correct both drafts' sentence on the `Key` bucket's well-formedness (A1). The view does track it; the
  missing piece is the `Key`-bucket walk's spec.

## Addendum (2026-12-05): T1 with each request's resource under a later

The restatement approved by coordinator-E (#85 7432141209) changes one thing: the handler is lent
`iprop(▷ (srvBemuReader sp ∗ mvccReaders γ 1))` instead of the same resource without the later
(`etcdhttp.versionHandler.specRaftLater`, `PeerLend.lean:251`, on `i85-nph/2026-12-05`). It is lent through
`handlerFnFor`, as `Rs -∗ WP f w r {{ Rs ∗ handlerDone … }}` with `Rs` the later-guarded resource. The reason
is that the gRPC run pool's `threadPool.borrowL` gives `▷ R`, and `http.handlerFor` has no later credit to
strip it. **Verdict: survives.** The later changes nothing the review relied on.

- **Is `Cleanup` still excluded at the backend read?** Yes. `mvccReaders` is timeless (mvcc's
  `persistent.law`, `Api.lean:1093`), so `▷ mvccReaders γ 1 ⊢ ◇ mvccReaders γ 1`, and a WP removes the `◇`
  without taking a step. So the handler holds the token itself, not only a promise of it, before it executes
  anything.
  - With the token in hand, `Cleanup.spec`'s `mvccReaders γ mvccReaderN` gives one token too many. The
    `Cleanup` that A3 needs to rule out has therefore not started, and it cannot start while the handler
    keeps the token until it returns.
  - The one other outcome of the `◇` is the step-0 world (`▷ False`), which adequacy never reaches.
- **The `bemu` reader slot (`ownRWMutex`, not timeless)** needs a real step before use. The returned
  closure's application is a head step (beta), and `f`'s first statements are `ClusterVersion()`; the
  `s.bemu.RLock()` inside `StorageVersion` is many steps later. So a proof of the triple would strip the
  later at the call. The lock's invariant then arrives agreed (`▷` of the agreement, stripped by the step).
  - The post gives back only `▷ X`, which `X` implies, so it asks less of the handler than before.
  - The caller returns it to the pool with `giveBackL_later`, since the pool holds its copies under a
    later anyway.
- **Can an adversarial proof use a later-guarded resource without the handler stepping?**
  - The caller lends `▷ X` and gets `▷ X` back, so it can neither use `X` now nor keep it during the
    call: it hands the resource over.
  - Making `▷ X` without owning `X` needs `▷ False`, for example from a contradiction inside an opened
    invariant. Then the caller's own context is inconsistent one step on, and the handler's `False` after
    its first step adds nothing the caller could not already prove. Adequacy excludes that state in a real
    run.
  - So the later admits no request whose real execution lacks the token or the slot when the backend is
    read.
- **Anything else?** No other part of the statement moved: no new pure fact, and nothing is minted. The
  restated triple follows from the unrestated one at handlers whose WP begins with a step, which holds of
  `f`. That implication is not proved in Lean, and no one proved it as an addendum to this review either.
  The axiom is no stronger about Go than T1 was, so A1-A6 carry over unchanged.
