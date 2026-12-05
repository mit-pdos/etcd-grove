# `EtcdServer.StorageVersion` under `s.bemu`: what its reader needs (#85, h22, 2026-12-04)

Goal: prove `EtcdServer.StorageVersion` (`server.go:2235-2246`) over `schema.DetectSchemaVersion.spec` (h20,
`a739b456d8`) from `srvBemuReader s`, and link `etcdhttp.versionHandler`. Phase 1 (design) only: **stopped
there**, since need (2) below has no proof-internal solution.

`DetectSchemaVersion.spec` asks, of `s.be.ReadTx()`'s result: (1) a reader's token `RT` that its `RLock` takes
(`metaReadTx`), and (2) a view `View` with an opener (`metaViewOpen`) at which its consistent-index reads
are `metaReader`'s: absent or `u64Be x`. `UnsafeDetectSchemaVersion` decodes them with
`binary.BigEndian.Uint64` when `storageVersion` is absent, which panics on a value shorter than 8 bytes.

## (1) A reader slot of the current backend: feasible, about 8 proofs

h20's finding checked: `bemuP s γbe q` gives the backend `d`, `s.be` and `srvBeRO d` (`isBackend` only), and
no `rdTok`/`bOpen` of `d`. `RdPool.lean`'s header already notes that the monitor's `readTx.mu` reader holds
no `rdTok`.

- **The slot: the backend's thread pool `backend.rdPool`** (persistent; `reader_RLock`/`reader_RUnlock`).
  Put `rdPool d.γB d.P d.be` into `srvBeRO d`. Every backend the server holds has one, since the apply
  thread's `bkRPool` of it carries it. The reader borrows its slot with a **`threadTok`**. A count of
  `rdTok`s cannot go into `bemuP` itself: its readers get `bemuP rfrac`, a fraction, and the fractional
  resource cannot hold whole tokens. So `StorageVersion.spec` takes and returns a `threadTok`, and so does
  `versionHandler.spec`'s per-request `Rs` (`srvBemuReader sp ∗ threadTok`). The handler runs on net/http's
  per-connection goroutine, which holds a token in Go; `newPeerHandler` is generic in `Rs`. This is
  a spec change of both, so ledger first.
- **The open share** `RLock` takes and gives back: `bemuP s γbe q` gains `bOpen d.γB (q · rdOpen)`.
  `bOpen` is fractional, so the predicate stays fractional. Its whole share comes from one of the
  constructor's stock shares (`rdOpenRest`/`rdStockN`) and is given back to every `Close`:
  - `applySnapshot` holds `bemuP 1` and hands the old backend's share to its closing goroutine
    (`bOpen_one_pool`'s count gains one);
  - the server's final `s.be.Close()` (`server.go:961`) runs under `bemu.Lock()`, so it holds the share too.
- **Files.** The ones that build or destructure `bemuP`/`srvBeRO`: `NewServer`, `NewServerR`,
  `NewServerShared`, `SnapApply`, `SnapApplyWalk`, `EtcdServer__Backend`, `apply/Chain`, the stop proof, and
  the close goroutine's count.

## (2) A meta view of the running backend: not proof-internal

Nothing in the repository gives a `ReadTx` read of `meta/consistent_index` or `meta/term` on the running
backend any constraint on its bytes:

- the backend's proved model keeps the readers' view **off the hook's buckets**: `vData`, `rbData` and
  `rtRange` say nothing of the hook keys, whose contents live only in the writer's `hkOwn`
  (`CindexBackend.lean`'s header: "the readers' view promises nothing of the hook's buckets");
- the protocol (`consInv`, `batchLockInv`/`metaTMR`) tracks the stored pair in the **writer's** contents
  (`metaTM`), not what a reader's bbolt transaction sees, and keeps no history of it;
- the only source of `metaReadTx` for a real backend is the trusted TEMPORARY law
  `bootstrapBackend.metaSnap.law` (`BootBackendLaws.lean`). It holds only at the open (it consumes
  `bFresh`) and only in the boot window (`bootView`).

So the 8-byte fact needs one of two things:

- **(2a) a trusted law of the running backend.** Like `metaSnap.law`, but at a view that survives
  commits and `applySnapshot`'s swap: for example "every value of the two keys any `ReadTx` read
  returns is absent or 8 bytes", stated with an existential value (see below). It is true of Go:
  - the only writer is `UnsafeUpdateConsistentIndex`'s `PutUint64`;
  - a snapshot image's meta keys are `metaIs D π.m0`, which `snap_create` already takes.

  This is a new or widened trust assumption. It is not mine to add: it goes to coordinator-E and
  Upamanyu. Cost if approved: the law, its threading into `srvBeRO` (built at `NewServer`/`NewServerR`
  and at `applySnapshot`'s open, beside `#HmetaSnap`), and about 3 more proofs beyond (1).
- **(2b) the backend model tracks well-formed hook values.** A `BParams` predicate on the hook keys'
  values, required by `UnsafePut` on a hook key and by the open's data, and kept in the readers' view
  through write-back, commit and restore, so that `rtRange` on a hook key returns values that satisfy
  it. This is the honest fix with no new trust. But about 40 backend modules mention the readers' view
  (`RView`/`rtRange`/`rbData`/`vData`), so it is far past this task's 10-proof limit.

Either way, `DetectSchemaVersion.spec` should be **weakened**: it discards what it reads, so it only needs
"absent or some `u64Be x`, any `x`" (an existential `metaReader` with no `View` or opener). The current form,
a view with an opener, forces the caller to supply a linearizable view of the stored pair, more than Go needs.
This is a spec change, so ledger first. It belongs with whichever of (2a)/(2b) is chosen.

## Recommendation

Do (1) and the weakened `DetectSchemaVersion` reader only once (2) is decided. Without (2),
`StorageVersion`'s proof would stop at the term read. (2a) is the small route but trusted. (2b) is the
untrusted one, a backend-model stage of its own. No Go bug: etcd writes the two keys only as 8-byte
big-endian values.

## Decision (coordinator-E, #85 7426660907, 2026-12-04): (2c), defer the route; (2b) queued

- **No interim law (2a):** it would be a standing trusted law about backend reads rather than a per-function
  spec, for one read-only route.
- **`/version` is deferred.** `NewPeerHandler_dist`'s proof keeps `etcdhttp.versionHandler` as its one unproved
  route (a callee hypothesis of the assembly, as `store.hashByRev` is of the hashKV route), until (2b).
- **(2b) is queued as its own stage, after the current #85 work** (the hashKV handler, the lease and members
  routes, `NewPeerHandler_dist`'s assembly): the backend model tracks well-formed hook-key values. Sketch, from
  (2) above:
  1. a `BParams` predicate on the hook keys' values (`meta/consistent_index`, `meta/term`: absent or 8 bytes;
     generic in the predicate, instantiated by the server's bridge), required by `UnsafePut` on a hook key and by
     the data the backend opens;
  2. kept in the readers' view (`RView`, `rtRange`, `rbData`, `vData`) through write-back, commit and restore, so
     that a `ReadTx` range of a hook key returns values satisfying it (about 40 modules mention the view);
  3. snapshot images: `snap_create` already takes `metaIs D π.m0`; `applySnapshot`'s open gets the predicate from
     it;
  4. then `bemuP`/`srvBeRO` carry, per reader of `s.bemu`, the current backend's view with the predicate, kept
     through the apply hook's writes and `applySnapshot`'s swap; `StorageVersion` and `versionHandler` are proved
     over it and linked.
- **Going ahead now, independently of (2):** item (1), the reader slot (`rdPool` in `srvBeRO`, a `threadTok` in
  `StorageVersion.spec`'s and `versionHandler.spec`'s per-request resource, a `bOpen` share in `bemuP`; ledger
  first), and the weakening of `DetectSchemaVersion.spec` to "absent or some `u64Be x`" (ledger first).

## Item (1), the reader slot: stopped after the design (h25, 2026-12-04)

Brief: coordinator-E #85 7426660907, item (1) (`rdPool` into `srvBeRO`, a `bOpen` share in `bemuP`, a `threadTok` in
`StorageVersion.spec`'s and `versionHandler.spec`'s per-request resource). The `rdPool` and `threadTok` parts are
small. Two things are not proof-internal and small, so nothing of (1) was edited:

**(a) No open share is free.** `bOpen γ 1` is split exactly (`bOpen_one_pool`): the constructors' half (held as
`srvOpenQ E.authMode` with the stop channels, the auth kit holding the rest in mode `on`), the pool's and auth's
`rdPoolN + authRdN` shares (the apply thread's `bkRPool`, `rdPoolN + authRdN - 1` of them, and the meta reader's
`metaSlot`), and the stock's `rdStockN` (the store's `rdStockN - 2` through mvcc's API, `etcdStorage_rest`, the
apply thread's `bkRT` and the write budget's `bkRTx`). Every `Close` reassembles exactly these
(`StopCensus.stop_census_open`, `NewServer`'s error paths, `SnapApplyWalk`'s close goroutine). A share for `bemuP`
must be taken from one of them, and every choice changes a predicate shared beyond the ~8 files:

- a third stock share: the store gets `rdStockN - 3`, a change of mvcc's API laws (`Spec/.../mvcc/Api.lean`,
  `EtcdBackend.lean`: statements) and 15 files;
- one of `bkRPool`'s shares: its count, `bkRPool_intro`'s five callers (three on the boot path, which would carry the
  extra share through the boot specs into `NewServer`), the apply thread's `srvBeOwn` (in `applyConfChange.spec`);
- half of the meta reader's share: `metaSlot` (29 files, 27 unfolds, the boot path again);
- a part of the constructors' half: `srvOpenQ`'s value (`applySnapshot.spec`, `AuthSrv`'s reassemblies, both modes).

**(b) The final `Close` consumes the share, and the Go code then panics.** `Cleanup` (fork `server.go:961-963`)
runs `s.bemu.Lock(); s.be.Close(); s.bemu.Unlock()`: `Close` takes the whole open token, `bemuP`'s share with it,
so `Unlock` cannot give `bemuP 1` back. `bemuP` needs a closed case (`bOpen d.γB (q · rdOpen) ∨ bStopped d.γB`,
fractional since `bStopped` is persistent). A reader that finds the closed case has no share for `RLock`, and
that is Go's behaviour: after `Cleanup` the read transaction is `nil` (`unsafeCommit(stop)`'s `readTx.reset()`),
and `StorageVersion` reaches `bbolt.(*Tx).Bucket` on it, a nil dereference. This is etcd-io/etcd#22189 (known; the
root cause of `issues/etcd-read-after-backend-close-panic.md`). Its fix, etcd-io/etcd#22190, has two parts; the
fork has the first (`Cleanup` under `bemu.Lock`) but not the second (`StorageVersion` returns nil when `s.stopping`
is closed, checked under `bemu.RLock`). So `EtcdServer.StorageVersion.spec` (no premise) is **false of the fork**
for a call after `Cleanup`; it is only a callee hypothesis today (the `/version` route is deferred), not an axiom.
In the model the stop gathers the request path's `srvBemuReader` slots (`StopReaders.lean`, the drain premise, the
fix plan's E10), so a request holding one cannot run after the stop; a proof would have to tie that to `bemuP`'s
closed case (an exclusive witness in the closed branch), more design again.

**What would make (1) provable.** Take #22190's second part into the fork (a behaviour-changing fork change:
Upamanyu), and give `bemuP` the closed case `bStopped d.γB ∗ ` (the persistent fact that `s.stopping` is closed),
which `StorageVersion`'s `select` refutes in its read branch; the open share from one of (a)'s sources. Then
`StorageVersion.spec` stands without a premise. Decision for coordinator-E: (a)'s source, and the fork change.


**Decided (coordinator-E, #85 7428312886, 2026-12-05):** (a) the open share comes from one of the apply thread's
`bkRPool` shares (proof-level specs only; ledger entries first); (b) route (i), no fork change: `bemuP`'s closed case
holds the witness that every reader slot has been gathered (the drain, `StopReaders`), so no reader sees it. If (i)
turns out impossible (the model admits a `StorageVersion` after `Cleanup`), it goes back to coordinator-E: the recorded
upstream bug (etcd-io/etcd#22189) reaching the proof. Scheduled after the hashKV handler and `NewPeerHandler_dist`'s
assembly. `DetectSchemaVersion.spec`'s weakening is done (`metaReadTxAny`, ledger `072180e479`).

## Item (1), option B: built (2026-12-05); stage C left

**Built** (branch `bemu-live/2026-12-05`; coordinator-E #85 7434353006, 7434609142, 7434633745; ledger 2026-12-05):
- `bemuP s γbe γlv q` holds `d`'s open share `bOpen d.γB (QpMul q rdOpen)` or the closed case `dghostVar γlv □ true`.
  The share is the pool share freed from `bkRPool` (`rdPoolN + authRdN - 2`); a closed part joined with an open one is
  closed.
- The live flag `γlv` is a new `AEnv` field (default `0`), allocated at `false` by `NewServer`/`NewServerR`. The apply
  thread holds it whole (`srvBeOwn`).
- `Cleanup.spec` takes the flag. Under `bemu.Lock` it takes `bemuP`'s share (the flag refutes the closed case) for the
  census update, closes the backend, flips the flag to `true` for good and leaves the closed case. `applySnapshot`
  (`srv_be_swap`) swaps the old backend's share for the new one's.

**Stage C: `StorageVersion` and the `/version` route.** Option A (drop `RouteAxCheck`'s checks) was refused: the route
axiom keeps its "implied by the proved spec" justification.
1. `StorageVersion.spec`: pre `∃ γbe γlv r, srvBemuReaderAt s γbe γlv ∗ dghostVar γlv (own r) false ∗ threadTok`, all
   given back. Proof: `RLock`, refute the closed case, check a slot out of `srvBeRO`'s `rdPool` with the thread token,
   `ReadTx`, `DetectSchemaVersion` over `bk_metaReadTxAny` at `qo := QpMul rfrac rdOpen`.
2. `versionHandler.spec` and the route axiom `versionHandler.specRaft` lend
   `▷ (∃ γbe γlv r, srvBemuReaderAt sp γbe γlv ∗ dghostVar γlv (own r) false ∗ threadTok) ∗ mvccReaders γ 1`.
   `threadTok` is the call's (`handlerOk H a (Rs ∗ threadTok)` since S1). This narrows the axiom (it claims less), so
   it is coordinator-E's to OK: post the exact before/after. `specRaft_of_spec` and `verRouteOk_of_spec` stay proved.
3. The assembly lends the route's need from the gRPC run pool. Its item `mvccReaders E.γ 1 ∗ srvReadReader s γr ∗
   srvBemuReader s` becomes `… ∗ srvBemuReaderAt s E.γbe E.γlv ∗ ∃ r, dghostVar E.γlv (own r) false`. A named slot
   is needed because a flag part only refutes the closed case of the lock whose `γlv` it names.
   - The borrowers that take and give back `srvBemuReader s` must give back the named slot: `newBackendQuota.spec`,
     `v3rpc.Server.spec`, `etcdstart.Serve.spec`, the KV and watch runs. Generalize them over `srvBemuReaderAt s γbe γlv`.
   - The pool sits under `memberUpL`, which `Serve_dist.wp_proof` reaches: report its meaning change with polarity.
4. The flag's parts follow the store tokens. The serve stock's `srvRevokePoolN` items each carry a part, and
   `srvStopReaders E` gathers them into the whole flag. On a served member they come back through `G`
   (`GracefulStop_dist.spec`, a spec parameter, not an axiom). The flag then leaves `srvBeOwn`, and the stop hands
   `Cleanup` the gathered flag.
