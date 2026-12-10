# Fresh non-author review of (a2) (2026-12-10)

Reviewer: a fresh spec-reviewer agent, read-only at `411d01438b`, given the (a2) diff and the Go code at fork
`94728676f` (not the author's conclusions). Scope: `bootstrap.wp_proof{One,Unserved,_dist,Restart}` and the changed
definitions they reach (`consInvAt`, `consFrozen`, `retiredInv`, `deadInv`, `batchLockInv`, `metaTMR`).

Verdict: all four sound as far as the reviewer can tell; no etcd bug.

Executions tried against the new invariant:
1. `SetRaftTerm` racing a commit: `UnsafeSave` reads the triple under `pairMu` (cindex.go:142-149), the spec lends
   `ciRaftTerm` at that read; no `SetRaftTerm` in the snapshot window (callers bootstrap.go:724, server.go:992 at the
   top of `applyAll`, the window's own goroutine).
2. Timer, `ForceCommit` and defrag commits in the window (backend.go:466-482, batch_tx.go:384) write the frozen triple:
   every `SetConsistentIndex` and lazy reload is on the apply thread (server.go:1990, 2056, 2495; 1112, 1938, 1988,
   2156; apply/backend.go:158); index or term 0 writes nothing (schema/cindex.go:83-86).
3. `CommitAndStop` on a retired backend after `applySnapshot` (server.go:1151-1159): `retiredInv`'s key is existential.
4. A restart with the key absent, term 0, or disagreeing with the WAL: the mirror is allocated at `metaRaftTermOf D`;
   a later background commit is covered by `metaTMR`'s existential `S` and its tagged case.
5. **Defrag (assumption, to revisit if defrag is ever modeled; coordinator-E #84 7589682813):** `Defragment` is not
   modeled. It copies the data, and its commit writes the frozen triple. Not a gap today.

Polarity: write side more for `metaTMR`/`batchLockInv` in `Hnew` (ghost only, allocated in Lean at bootstrapBackend.lean
`consInv_allocR`); `consFrozen` more but not active at boot; `consInvAt`/`retiredInv`/`deadInv` same (wider type,
existential key). Read side: `HmetaSnap`'s premise pins the key, same-or-less in substance. The same four rows as
before; no new axiom row. `bootstrapBackend.metaSnap.law`'s text moved (see the ledger).
