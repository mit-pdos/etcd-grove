# The bootstrap axioms' `#Hmeta`: a token-free `ReadTx` contract (axiom review, 2026-11-29)

**Found** by the bootstrap restart's S1 work (upamanyus worker, session 3ed02d4d) while trying to
prove `isMetaBackend` for a freshly opened backend, and confirmed false on `lean` at `2a0f34df41`
(#34, 7253035876; coordinator-E's ask 7253066561).

## The false post

`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCindex.lean` defined

- `metaReadTx rt E View`: a persistent `{{ True }} rt.RLock() {{ True }}`, a persistent
  `{{ True }} rt.RUnlock() {{ True }}`, and `metaReader rt E View (fun _ => True)`, whose reads
  (`metaRangeSpec`: `rt.UnsafeRange(Meta, key, nil, 0)`) need no token;
- `isMetaBackend b E View`: a persistent `{{ True }} b.ReadTx() {{ rt. metaReadTx rt E View }}`.

The trusted axioms `bootstrap.wp_proofOne`, `bootstrap.wp_proofRestart`, `bootstrap.wp_proofUnserved`
and `bootstrap.wp_proof_dist` assert it of the real `*backend` in their posts: `bootOk`
(`InvBoot.lean`, `"#Hmeta" ∷ isMetaBackend bk.be' (⊤ \ ↑applyN) (readView γA)`), `bootOkR`
(`InvRestart.lean`), and the `#HmetaSnap` forms the snapshot paths carry.

## Counterexample

`(*backend).ReadTx` returns `b.readTx`, whose `RUnlock` is `rt.mu.RUnlock()`
(`server/storage/backend/read_tx.go:131` at the pin `be2e254`). From the post, a proof shows that
`be.ReadTx().RUnlock()` with no `RLock` returns; in Go it is a fatal error (not a recoverable panic):

```
fatal error: sync: RUnlock of unlocked RWMutex
sync.(*RWMutex).rUnlockSlow ... sync/rwmutex.go:132
go.etcd.io/etcd/server/v3/storage/backend.(*readTx).RUnlock ... read_tx.go:131
```

Test: `examples/axiomcx/metabackend` (`TestUnpairedRUnlockIsFatal`, a child process; go1.27.3).

Also false, by the same token-freedom: unboundedly many `RLock`s with no `RUnlock` (past the
RWMutex's `2^30` readers, the next `RLock` blocks; once a reader is held, a writer's `Lock`, the
batch transaction's commit taking `readTx.mu`, blocks forever: a stuck thread), and `UnsafeRange`
on the `readTx` with no lock held, which races the write-back on the read buffer's maps (Go:
`concurrent map read and map write`).

No exported theorem's statement was false: etcd's own code pairs `RLock`/`RUnlock` and reads
`ReadTx` unlocked only under the batch lock, and the proofs using `#Hmeta` (cindex's
`ConsistentIndex`/`UnsafeConsistentIndex`, through `ReadConsistentIndex`/`UnsafeReadConsistentIndex`)
called them that way. But the trust base held a false post: with adequacy, `False` was derivable
from it in principle.

The same form had been dropped from mvcc's `metaReadTx` on 2026-10-29 (`InvStore.lean`: "the real
backend cannot meet" it); cindex's copy (`InvCindex.lean`) kept it.

## A second hole: reads after `Close` (found by the fix's first review)

The first token-based form of the fix (2026-11-29: `metaReadTx … RT` with `RT` abstract, `∃ RT, RT ∗
isMetaBackend … RT BL`, the unlocked read under the batch lock's `token γ.pend`) was refuted by its
fresh review (`rev-meta`, UNSOUND), and the hole is in `lean`'s text before the fix as well:
`bootOk`'s resources meet `Close`'s pre and `Close` leaves the meta reads (and returns the batch
lock's token in `bStopView`), so a proof reads the consistent index after `be.Close()`:
`bootstrap(cfg); be.Close(); ci.ConsistentIndex()` (or `ci.UnsafeConsistentIndex()`). In Go both are
a nil-pointer panic: the stop commit's `readTx.reset()` sets `rt.tx = nil` and `UnsafeRange` calls
`tx.Bucket` on it (`read_tx.go:96-101`, `batch_tx.go:381-405`; tests `TestLockedReadAfterClose`,
`TestUnlockedReadAfterClose`). The review also found that no abstract `RT` is satisfiable by the
real `bootstrap` (`bootOk` hands out every reader slot and the whole open token), and that the
persistent `#HmetaSnap` wand gave unboundedly many `RT` (fatal in Go at exactly 2^30 readers plus a
writer: `TestReaderLimitFatal`).

## The fix

The meta reader owns a concrete reader slot (`mvcc.bkRTx`), which `Close` takes back:

- `metaReadTx rt E View RT`: `RLock` consumes `RT` and returns a read token, the reads need the
  token, `RUnlock` consumes it and returns `RT` (mvcc's form); `isMetaBackend b E View RT BL`: the
  locked reads under `RT`, the unlocked reads (`UnsafeConsistentIndex`, run under the batch lock)
  under `BL`.
- `applyMeta γ b` owns a slot `metaSlot γB P bl` (= `mvcc.bkRTx`) at names `γB` with `γB.opn = γ.ph.bopn ∧ γB.cls = γ.ph.bcls`; `RT` is that slot, `BL` is the batch lock's
  token `token γ.pend` with that slot. `bootOk`/`bootOkR`'s `HmetaB` and `#HmetaSnap` are wands
  consuming a slot (no persistent box duplicating slots). The boot backend's slot is the store
  open's second slot (which `boot_storage` discarded), a snapshot backend's its pool spare; the open
  share comes from `bkRPool` holding one fewer; every `Close` path gives the slot back.
- **One pure addition to the trusted posts** (coordinator-E approved two, #34 7253865189; the
  implementation needed only the first, and in a weaker form): the backend's close names are
  recorded in `ApplyPhys` (`bcls`, beside the existing `bopn`; set by `futPhys π0 γB`), and
  `bootOk`/`bootOkR` state `γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls`: `bootstrap` builds
  `γA = γ0.withPh (futPhys π0 γB)` (`bootstrapBackend.lean`, `BuildLemmas.lean`'s `futPhys`). Only
  `opn`/`cls` (not all of `BNames`, which is not countable): `bOpen` reads only those, so every `Close`
  can take the meta slot's share back (`applyMeta_share`). The planned `#HmetaSnap` premise
  `π.bnm = γB` was not needed: the wand returns `applyMetaAt` at the slot's own names and the
  snapshot path gets the equalities by `rfl` from `futPhys`.
  Without the fact a `Close` could not show the slot is the closed backend's (`applyBackend γ ci b`,
  which the exported `request_delivered` names, cannot take the names as parameters).

No exported or top-level statement's text changes (the exported `request_delivered` still names
`applyBackend γ ci b`; only the definition behind it changed). The four axioms' text is unchanged;
the only new trusted claim is the unproved hypothesis `bootstrapBackend.metaSnap.law`, whose wand
takes a `metaSlot` and gives it back inside `applyMetaAt` (it creates no slot, share or token);
`bootOk`'s `HmetaB` and `%HγB` are derived from the proved `bootstrapBackend.wp_proof`.

## The second fresh review: SOUND (2026-11-29)

An independent `axiom`-skill review of the final form (#34) checked:
- **the pure fact** `γA.ph.bopn = d.γB.opn ∧ γA.ph.bcls = d.γB.cls`: true of the construction
  (`futPhys`, `BuildLemmas.lean:116`; proved `⟨rfl, rfl⟩` at `bootstrapBackend.lean:361`), and
  enough: `bOpen` reads only `opn`/`cls` (`InvBackend.lean:396`), and both `Close` paths get the
  equalities from proved invariants (StopShutdown from `srvBeHooked`, SnapApplyWalk from
  `isServerM_names` and `srvBkTie_inj`);
- **the snapshot path**: nothing assumed (the `#HmetaSnap` premise unchanged, the names tied by
  `rfl`);
- **the holes**: unpaired `RUnlock` (needs `RLock`'s token), reads after `Close` (the reader's open
  share is in the slot, `Tok` or `BL`; `Close` needs `bOpen 1`), satisfiability (shares
  ½ + (rdPoolN+authRdN) + rdStockN and slots rdSlotsN, each handed out once: the boot slot is the
  store open's second slot, the snapshot slot the pool spare), unbounded `RLock` (each wand costs a
  counted slot);
- **the unlocked read under the batch lock**: no race (under `-race`, 11,072 unlocked reads under
  `LockInsideApply` against commits and 221,779 locked reads; the control without the lock: 15 data
  races and a nil-pointer panic);
- **the pool** from `rdPoolN − 1` slots: needs `threadBound ≤ rdPoolN`, the existing hypothesis.
