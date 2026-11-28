# Joint axiom review: `int-b2-fix/2026-11-28` @ 3ce80bc0c6 (B1, B2, `bootstrap.wp_proofRestart`, INT-2)

Requested by coordinator-E on #50 (7243348464), on kaashoek's packet 7243327652 (INT-2). Run by the etcd_safe
owner (upamanyus worker, session 3ed02d4d; not the author) through three independent `axiom`-skill reviewers in
fresh contexts, each given the code, the definitions and the list of changed rows, **not** the packet's soundness
arguments. Compared with lean `de8cdefa7f`; Go at the head's pins (etcd fork `be2e2542f`, bbolt `2f6fcfff`,
protobuf-go v1.36.12). No Lean build was used (reasoning from source); two Go tests were run.

## Verdict

**One finding: `bootOkR` (the post of the axiom `bootstrap.wp_proofRestart`, through `bootstrapRestartContract`)
is UNSOUND as stated at this head** (section A, row 4). Every other row is SOUND or SOUND WITH CONDITIONS.

| § | Row | Verdict |
|---|---|---|
| A1 | `srvTermPos` in `bootstrap.specOne`/`specDist`'s pre | SOUND (pre only) |
| A2 | `Hthr` at `m0.1` | SOUND |
| A3 | `Hrt` (`0` first start; `σ.hs.Term'` restart) | SOUND as a value |
| A4 | `isCI … (srvCITriple0 γ.cl)`, `ciPairInv` | layout matches the fork's `cindex.go` exactly; **`bootOkR` UNSOUND** (below) |
| A5 | `%Hm0`'s `metaRaftTermOf D = γA.rk0` | SOUND (`rk0` is the post's own existential) |
| A6 | `metaTMR` (raft-term key, three hook keys) | SOUND |
| A7 | `consInv γA Rw` at `TRow.triv` | SOUND (equivalent) |
| A8 | restart premise `(⌜i = 0⌝ ∨ srvCIPair …) -∗` | SOUND (claims less) |
| A9 | `NewServer_dist`'s `srvBuiltG` (`γn.t0 = 0`, `idPfxInv`, `walK`) | SOUND |
| B1 | `wal.bootOk`'s `walOpenedH … walFresh []` | SOUND |
| B2 | `snapFreeAll` durable-free | SOUND WITH CONDITIONS (2a, 2b) |
| B3 | `snapDirInvH` (`SaveDBFrom`, `ReleaseSnapDBs`) | earlier reviews do **not** cover this text; delta SOUND WITH CONDITIONS (3a, 3b) |
| B4 | `OpenBackend`'s `dbOpts` | covered by `openbackend-dbopts.md` at the new pins: SOUND |
| B5 | `MarshalPb`'s `l ≠ null → d ≠ slice.nil` | SOUND; Go test passes |
| B6 | `wp_proofRestart`'s text unchanged; `walFiles` keeps `walCommitLeFrom` | confirmed |
| C | §7 `OsFile.szCrash` (37a88a324f, trusted semantics) | SOUND WITH CONDITIONS (C1–C3); for Upamanyu with §8 |

### The finding (A4) and the fix

`bootOkR`'s rows together say "if the stored index `i` is non-zero, the WAL hard state's term is non-zero":
`Hthr` puts the cindex field at `i`, `Hrt` the raft-term mirror at `σ.hs.Term'`, and `isCI`'s pair invariant
(`srvCITriple0`) requires `k = 0 ∨ rt ≠ 0`. No premise of `bootstrapRestartContract` says anything of the hard
state's term, and Go does not check it. `examples/axiomcx/bootrestartterm0/` (`TestRestartTermZero`): a member
stopped gracefully, then one WAL `Save` of `HardState{Term: 0, Commit: <same>}` through etcd's own `wal`
package, then a restart: `bootstrap` succeeds with `consistentIndex=1 term=1 raftTerm=0`, against the post. New at
this head (lean's `isCI` had no raft-term part and no `Hrt`).

**Condition (required) A-1:** add the premise `uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0` to
`bootstrapRestartContract` (claims less: the axiom's pre stronger), or weaken the pair invariant `bootOkR`
asserts at boot. The premise holds of every WAL raft writes; the callers holding the stopped image derive it.

### Conditions (verbatim from the sections)
- **2a:** `snapFreeAll` stays in the first-start contracts only (`bootOk`, whose precondition has
  `memberAreasFresh`); it must not be added to `bootOkR` or to any contract that covers `bootstrap`'s
  unsaved-WAL discard path, where `.snap.db` orphans of a pre-first-`Save` `SaveDBFrom` can be present.
- **2b:** the member's data area is durably empty when the first generation starts (no un-synced removal of an
  earlier `member/snap/*.snap.db` that a power loss could undo): the deployment assumption behind
  `memberAreasFresh` and `crashLeaves_fresh`.
- **3a:** on the file extension's configuration C, `fsync` of a directory makes a preceding `link` in it
  durable, and `fsync` of a file makes its data durable before a later `link` of it (the
  `fileAtPend`/`fileAtDur` split rests on both).
- **3b:** `s.fsyncDir` is `fsyncSnapDir` (set in `snap.New`, `snapshotter.go:41`); only tests replace it.
- **C1:** commit the mixed-workload crash measurement (truncates up/down/same-size interleaved with
  delayed-allocation pwrite appends, plus `O_TRUNC` and `fallocate KEEP_SIZE`) as a script under
  `notes/axiom-review/fs-config/` with its raw output, and cite it from `data_truncate_size_exact.go`; until then
  the example's "measured on C" covers pure truncates only and the mixed case is "documented (ext4_setattr,
  ext4 writeback's clamp under i_data_sem)".
- **C2:** save `trunc-size.sh`'s raw output (the recovered sizes) next to the README summary.
- **C3:** keep the rule pinned to C: it depends on `fast_commit`, `inline_data`, `data=journal` and
  `nodelalloc` being absent (README's C table); the example should say so.

### Noted, outside the reviewed rows (unchanged by this head)
- The ownership of cindex's `applyingIndex`/`applyingTerm` by the apply thread, read by the post-lock hook from
  whichever goroutine calls `LockInsideApply`, was not re-reviewed (A).
- If the WAL holds no saved state, `bootstrap` discards it and silently does a first start; the restart contract
  excludes this only if the cluster's boot log is non-empty (`bootLen ≥ 1`), which it does not state (A).
- Re-saving an already-released snapshot index links a file under a name nobody claims; the old body had the
  same behaviour (B).

The three sections follow as the reviewers wrote them.

---

# Section A: the boot contracts and the server's built facts

Head: `int-b2-fix/2026-11-28` @ `3ce80bc0c6` (worktree `wt-a`). Base for the comparison: `lean` @ `de8cdefa7f`.
Go: etcd fork `upamanyus/etcd` @ `be2e2542fe89` (cloned to `a/etcd`; the examples module resolves the same
pseudo-version). Paths below without a prefix are in the worktree; `go:` means the fork at the pin.

## Summary of verdicts

| # | Row | Verdict |
|---|-----|---------|
| 1 | `srvTermPos γ.cl` added to the pre of `bootstrap.specOne`/`specDist` | SOUND |
| 2 | `Hthr = applyThread γA ⟨m0.1, m0.1, 0, false⟩` (bootOk, bootOkR) | SOUND |
| 3 | `Hrt`: `ciRaftTerm γA.ci 0` (bootOk), `ciRaftTerm γA.ci σ.hs.Term'` (bootOkR) | SOUND as a value; see row 4 for the restart combination |
| 4 | `isCI cil γA.ci (srvCITriple0 γ.cl)` with `ciPairMuAddr`/`ciPairInv` | Layout SOUND. bootOkR is **UNSOUND (premise gap)**: with Hthr and Hrt it requires `i ≠ 0 → σ.hs.Term' ≠ 0`, and the restart contract's premises do not give that. Go test shows Go's side. |
| 5 | `%Hm0`: `metaRaftTermOf D = γA.rk0` | SOUND (a naming choice) |
| 6 | `metaTMR γ.cl π γB P` replacing `metaTM γB P`; `ciKeys`' three hook keys | SOUND |
| 7 | `#Hcons` at `TRow.triv` equivalent to the old `inv applyN (consInv γA)` | SOUND (equivalent) |
| 8 | restart premise `(⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗` | SOUND (claims less) |
| 9 | `NewServer_dist.wp_proof` post through `srvBuiltG` (`isServerCI … cl`, `srvFieldsBuiltNA … cl`, `srvMetaSnap cl`, `γn.t0 = 0`, `idPfxInv`, `RNNames.walK`) | SOUND (Go facts tested; ghost rows mirror the proved `NewServer.specG`) |

## Row 1: `srvTermPos` in the pre of specOne/specDist

- `git diff de8cdefa7f 3ce80bc0c6 -- Spec/.../bootstrapOne.lean Spec/.../bootstrapDist.lean`: the only change in each
  file is `wal.bootRes cfg` → `wal.bootRes cfg ∗ srvTermPos γ.cl` in the precondition. The post text
  (`bootOk cfg γ … N dir b`) is unchanged. The `bootOk` definition changed separately (rows 2-7).
- `srvTermPos` (`Proof/.../etcdserver/CIPair.lean:76`) is persistent and only appears in the pre, so the change claims less.
  It is also satisfiable: `srvTermPos_of_cluster_holds` is a theorem (`CIPairLog.lean:112`), not an axiom.
  `bootstrapContract`/`bootstrapContractF` (`InvBoot.lean:611,642`) carry the same pre. `etc/dist-axiom-diff.py`
  passes (`bootstrap.wp_proof_dist: 3 difference(s) from bootstrap.spec, 0 unlisted`).
- **Verdict: SOUND.**

## Row 2: `Hthr = applyThread γA ⟨γA.m0.1, γA.m0.1, 0, false⟩`

What the fields mean (`InvApply.lean:84-89, 256-262, 402-404`): `ApplyState = ⟨k, p, eff, pending⟩`. `applyThread`
holds half of `γ.st` at `s`. Through `consInvAt`'s `ciIdx γ.ci s.k` and `ciInv`'s `ciIdxAddr ci ↦ k`
(`InvCindex.lean:149-152`), `k` is the **physical value of `consistentIndex.consistentIndex`**. `p` is the processed
index and `eff` the effects index (`stOk`: `eff ≤ ciEff k ≤ p`). `consInvAt` also needs `w = false → mi = m0.1`.
`ciEff k` is `m0.1` both before and after this change, so the only new claim is that the field holds `m0.1`.

What Go does, by path (`go:server/etcdserver/bootstrap.go`):
- Every path: `bootstrapBackend` (`:310-360`) calls `NewConsistentIndex(nil)`, then `ci.SetBackend(be)` (sets 0,0),
  then evaluates `ci.ConsistentIndex()` as a log argument at `:328`. That call loads the stored `(index, term)`
  through `SetConsistentIndex` under `mutex`→`pairMu` when the field is 0. Defrag is excluded
  (`bootCfgOk`: threshold 0).
- First start (`haveWAL = false`, including an unsaved WAL that is discarded, `:80-103`): `recoverSnapshot` does
  not run. The stored index is 0 (`HmEmpty`), so the field is 0 = `m0.1`.
- Restart, snapshot recovery (`recoverSnapshot`, `:504-561`): `RecoverSnapshotBackend` (`go:server/storage/backend.go:113-125`)
  keeps the old backend when `snap.Index ≤ ci`. The restart contract requires `σ.b ≤ i` (`InvRestart.lean:751`), so
  the backend is never replaced. `ci.SetBackend(be)` at `:541` resets the field to 0, then `beExist` reloads it
  (`:546`), giving the field `i = m0.1`. (The case where the backend is replaced and `!beExist` would leave the field
  at 0 while the store is non-zero. Both contracts exclude it: the first start has no WAL, and a restart has
  `fileHolds`, so `beExist`.)
- Catch-up (`catchUpWithBackend`, `:761-825`): it reads the schema directly, not through `ci`, and the restart contract's
  `i ≤ σ.commit` makes it return at once (`:764`). `ForceNewCluster` (`:690`, a fast-path read) is excluded by
  the premise.
- `NewServer` (`go:server/etcdserver/server.go:296-457`) never writes the field. The post-lock hook that could
  (`:2491-2497`) is installed last (`:410`).
- Tested (`TestFirstStartFields`, `TestRestartFields`): after `NewServer`, a first start gives
  `consistentIndex=0`, and a graceful restart gives `consistentIndex=1 term=1 raftTerm=1`.
- **Verdict: SOUND.** The old value `⟨0, …⟩` was false of a restart; the new one matches Go on every path the
  contracts cover.

## Row 3: `Hrt`

- Writes of `raftTerm` (`grep SetRaftTerm` in `go:server`): only `bootstrap.go:726`
  (`be.ci.SetRaftTerm(bwal.st.GetTerm())`, at the end of `bootstrapWALFromSnapshot`, restart path only) and
  `server.go:992` (the apply loop, after `start`). `NewConsistentIndex` sets it to zero, and `SetBackend` and
  `SetConsistentIndex` leave it alone (`go:cindex/cindex.go:120-160`).
- First start: no `SetRaftTerm` runs, so it is 0, which matches `ciRaftTerm γA.ci 0`. Tested.
- Restart: `bwal.st` is the WAL's hard state. The catch-up and `ForceNewCluster` rewrites are excluded (row 2), so it
  is `σ.hs`. `SetRaftTerm` takes the max with 0, so `raftTerm = σ.hs.Term'`, which matches
  `ciRaftTerm γA.ci σ.hs.Term'`. Tested (graceful restart: `raftTerm=1`).
- The backend's background commit can run `UnsafeSave` during bootstrap and NewServer. It only reads the field
  (`:143-150`).
- **Verdict: SOUND** as a statement of the field's value. Combined with `isCI`'s predicate, though, it makes the
  restart post false in one admissible state (row 4).

## Row 4: `isCI … (srvCITriple0 γ.cl)`, `ciPairInv`, the lock layout

Layout against `go:server/etcdserver/cindex/cindex.go` (struct `:59-98`):

| Go field | Go accesses | Lean (`InvCindex.lean`) |
|---|---|---|
| `consistentIndex` | atomic load without a lock (`ConsistentIndex` fast path `:105`, `UnsafeConsistentIndex` `:116`, `UnsafeSave` under `pairMu` `:144`); atomic store only in `SetConsistentIndex`, under `pairMu` (`:126-129`) | `ciInv` in `inv ciN` (atomic), with mirrors `γ.idx` (client) and `γ.pk` (pair mutex) |
| `term` | atomic store and load, both under `pairMu` only (`:129`, `:145`) | `ciPairInv` (pair mutex) |
| `raftTerm` | plain read and write under `pairMu` (`SetRaftTerm` `:134-140`, `UnsafeSave` `:146`) | `ciPairInv` with the `γ.rt` mirror; `rtMax` matches `if raftTerm > ci.raftTerm` |
| `applyingIndex/Term` | atomics, no lock (`:165-171`); callers: apply loop `server.go:1951,2055`, post-lock hook `:2493` | `ciApplying`, owned by the apply thread (unchanged by this head) |
| `be` | write under `mutex` (`SetBackend`), read under `mutex` (`ConsistentIndex`) and without it (`UnsafeConsistentIndex`) | half in `ciLockInv`, half `ciOwner` (unchanged) |

The lock order (`mutex`→`pairMu` in `ConsistentIndex`/`SetBackend`) is consistent. No field is accessed outside the
lock or ownership the invariant assigns. The cindex methods are proved, not axioms
(`Proof/.../cindex/*.lean`, no `sorry`/`axiom`), against the Goose translation, which contains `pairMu`/`raftTerm`
(`Code/.../cindex.lean:207-226`). **The layout is SOUND.**

**Finding (bootOkR, restart): the post requires `i ≠ 0 → σ.hs.Term' ≠ 0`, and the premises do not provide it.**
- `bootOkR` (`InvRestart.lean:566,575-586,646`) has three rows that interact:
  - `Hthr` makes the field equal `γA.m0.1`, and `%Hm0` makes `γA.m0.1 = i`.
  - `Hrt` gives `ciRaftTerm γA.ci σ.hs.Term'`.
  - `#HisCI`'s `ciPairInv` (`InvCindex.lean:161-163`) holds `∃ k t rt, ghostVar γ.pk ½ k ∗ … ∗ ghostVar γ.rt ½ rt ∗
    (⌜k = 0⌝ ∨ □ srvCITriple0 cl k t rt)`.
- By mirror agreement, `k = i` and `rt = σ.hs.Term'`. `srvCITriple0` (`CIPair.lean:70-71`) includes `⌜rt ≠ 0⌝`.
  So the post asserts: `i ≠ 0 → σ.hs.Term' ≠ 0`.
- `bootstrapRestartContract`'s premises (`InvRestart.lean:749-775`) say nothing about `σ.hs.Term'`. They are
  `σ.b ≤ i ≤ σ.commit`, `bootLen ≤ i`, `walReadFacts σ`, the image premise, `srvCIPair γ.cl i (metaTermOf D)`,
  and `srvFiles`. `walFiles` (`storage/WalRecs.lean:243-251`) and `walFoldChkFrom` (`storage/WalHist.lean:84-89`)
  place no constraint on the hard state's term either.
- Go does not check it. With `HardState{Term:0, Commit:c ≥ i}` the restart's `bootstrap` succeeds (`catchUp` returns
  at `ci ≤ commit`), and `SetRaftTerm(0)` leaves `raftTerm = 0` while `consistentIndex = i ≠ 0`. That heap state
  falsifies the pair invariant. A client that then commits (the hook's `UnsafeSave`, whose spec hands out the
  predicate of the triple it saves) gets `⌜0 ≠ 0⌝`, and so can prove any later panic unreachable.
- Go test: `examples/axiomcx/bootrestartterm0/term0_test.go`, `TestRestartTermZero`. A member is started and stopped
  gracefully. The test then gives its WAL one more `Save` of `HardState{Term:0, Vote:0, Commit:<same>}` through etcd's
  own `wal` package and calls `NewServer`. Output (`a/term0-test.out`):
  ```
  term0_test.go:61: before: term=1 vote=0 commit=1 ents=1
  term0_test.go:75: after NewServer: consistentIndex=1 term=1 raftTerm=0
  term0_test.go:77: CONFIRMED: stored index 1 != 0 with raftTerm 0: bootOkR's pair invariant (k = 0 or rt != 0) is false
  ```
  These files meet the contract's pure premises at `i = 1`: `σ.b = 0 ≤ 1 ≤ commit = 1 ≤ last = 1`, `bootLen = 1`, and
  `srvCIPair cl 1 1` is true of a real cluster. Its `srvFiles` can come from the proved WAL API: a `Save` is all it
  takes.
- Not done: a closed Lean counterexample. It would have to build the restart contract's full premises, including a
  committed entry of a real cluster and the image. No local Lean build was available.
- Why the old head did not have this: before keepfix (c), `isCI` had no `rt` and no `Hrt`. The gap comes from this
  head.
- **Proposed fixes (not applied).** Either:
  - add to `bootstrapRestartContract`'s premises `uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0`. This is true of any WAL
    that raft wrote: raft's `Bootstrap` and `RestartNode` give term ≥ 1 before any entry commits, and a caller with
    the stopped image (`wal.stopImage`'s `StorageHolds S σ`) should be able to derive it; or
  - weaken `bootOkR`'s `ciPairInv` content at boot.

**Verdict: layout SOUND. `bootOkR` (`bootstrap.wp_proofRestart`, `bootstrap.wp_proofUnserved` where it uses the
restart case) is UNSOUND as stated.** Condition for soundness: the premise above, or a proof that it follows from
`srvFiles` (it does not, as defined).

## Row 5: `%Hm0`: `metaIs D γA.m0 ∧ metaRaftTermOf D = γA.rk0`

- `D` in `bootOk` is the backend's bbolt data at return (`InvBoot.lean:489-502`). On a first start, `%HmEmpty`
  (`:522`) makes `Meta` empty, so `metaRaftTermOf D = none`. In `bootOkR`, `D` is the image's data from the
  premise (`srvFiles`' `fileHolds`): whatever the last commit wrote, either `(i, rt)` or absent (an older binary).
- `γA` is existential in both posts, and `rk0` is a field of `γA.ph` (`InvApply.lean:115`). So the conjunct is
  met by choosing `rk0 := metaRaftTermOf D`. `consInv_allocR` takes `rk0` as a parameter (`InvApply.lean:1601`).
  It is consistent with `Hnew`'s `metaTMR … γA.ph` at `S = D`: the left disjunct holds.
- `metaRaftTermOf` (`CindexBackend.lean:77-80`) matches `go:schema/cindex.go:64-70`: absent, or a length other than
  16, gives `none`; otherwise two big-endian halves.
- **Verdict: SOUND.**

## Row 6: `metaTMR γ.cl π γB P` and `ciKeys`

- Writers of the three keys in `go:server` (non-test): only `UnsafeSave` (`cindex.go:148-149`, through
  `UnsafeUpdateConsistentIndex` and `UnsafeUpdateConsistentIndexRaftTerm`). `UpdateConsistentIndexForce` has no
  caller in the server. The key names match `Base.lean:69-72` and `go:schema/bucket.go:84-96`.
- Go semantics (`go:schema/cindex.go:83-91,101-127`):
  - Index 0: nothing is written.
  - Term 0: the term key is kept.
  - Raft-term key: written only when index ≠ 0 and raftTerm ≠ 0, as 16 bytes `index‖raftTerm`.
- `metaTMR` (`CindexBackend.lean:316-321`) allows the key to be either "as opened while the stored index is the
  opened one" or "`some (m.1, rt)` with `rt ≠ 0`". Every Go save keeps one of the two, provided the triple
  predicate's `rt ≠ 0` holds whenever `k ≠ 0` (row 4).
- The background commit during bootstrap or NewServer after `SetRaftTerm` rewrites the key to `(i, hs.Term)`. That
  is the right disjunct. `metaTMR`'s `∃ S` absorbs it, and the views (`vData`) exclude hook buckets
  (`backend/Model2.lean:238-243`).
- `ciKeys` (`:101-104`) has three hook keys and `hookMax ≥ 3`. That matches `UnsafeSave`'s at most three puts.
- **Verdict: SOUND.** It depends on row 4's condition only through the restart term-0 state above.

## Row 7: `#Hcons` at `TRow.triv`

- Diff `InvApply.lean`: `consInv γ Rw` adds `∗ □ Rw.IR s.eff s.p`, and `TRow.triv` sets `IR := fun _ _ => True`. Since
  `□ True ⊣⊢ True` and `P ∗ True ⊣⊢ P`, it is equivalent to the old `consInv γ`. `bootOk`/`bootOkR` default
  `Rw := TRow.triv`, and every axiom spec uses the default (`Spec/.../bootstrap*.lean:77-85`;
  `InvRestart.lean:787`). Both posts still wrap it in `inv applyN (…)` (`InvBoot.lean:395`, `InvRestart.lean:566`).
- **Verdict: SOUND (equivalent).**

## Row 8: the new restart premise

- `(⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗` is added before the triple (`InvRestart.lean:777`). It is an
  added premise, so it claims less. `metaTermOf` (`CindexBackend.lean:66-69`) matches `UnsafeReadConsistentIndex`
  (`go:schema/cindex.go:39-51`): an absent key gives 0, otherwise the first 8 bytes big-endian (a shorter value
  panics in Go).
- **Verdict: SOUND.**

## Row 9: `NewServer_dist.wp_proof`'s post through `srvBuiltG`

- `etc/dist-axiom-diff.py` passes: `NewServer_dist.wp_proof: 12 difference(s) from NewServer.specG, 0 unlisted`. The
  only allowlist change is a blank line. `NewServer.specG` is proved (`NewServer.lean:3023`), so the post's ghost rows
  (`isServerCI s γ ci γ.cl` and `srvFieldsBuiltNA … cl` with `hookSpec … cl`, `srvBeHooked … cl`,
  `srvMetaSnap cl`, the `idPfxInv` restatement, and `RNNames.walK`) are established by that proof from the
  bootstrap axioms. Their truth reduces to rows 1-8 and the in-process/dist differences, which are unchanged here.
  `cl` is `γr.raft.raft.cl = γ.cl` by `ρ.rd.raft = ⟨γ, [], 0⟩`.
- Does anything call `SetRaftTerm` before `NewServer` returns on a first start? No: `bootstrap.go:726` is on the
  restart path only, and `NewServer` (`server.go:296-457`) never touches `ci`. `TestFirstStartFields`:
  `consistentIndex=0 term=0 raftTerm=0` after `NewServer`.
- `γn.t0 = W64 0` (`ServerOn.lean:191`) is a ghost name, raft's restored start term: `RNBoot.t0 .fresh = 0`
  (`InvNodeStart.lean:151`). Its use (`InvRaftNode.lean:1979, 2043`: `rt = p.Term' ∨ (rt = 0 ∧ p.Term' = t0)`, where
  `p` is the node's `prevHardSt`) matches a first start: raft's `NewRawNode` records `prevHardSt = {}` before
  `Bootstrap` raises the term to 1. And Go's `raftTerm` in `raftNode.start` (`raft.go:184,226`) is 0 until the first
  non-empty hard state, which comes no later than the first committed entries.
- `idPfxInv` (`idutil/Defs.lean:644`, `p ↪[gen]□ γip`, previously `(γip, γgp)`) and `RNNames.walK`
  (`InvRaftNode.lean:110`) are pure ghost restatements inside the pre and post, shared with the proved `specG`. No Go
  claim.
- **Verdict: SOUND.** Its restart analogue (`wp_proofR`, not in this row) inherits row 4's gap.

## Not covered / out of scope

- The post-lock hook (`getTxPostLockInsideApplyHook`) reads `applyingIndex`/`applyingTerm` from whatever goroutine
  calls `LockInsideApply`. Callers include `lease.go:58`, the alarm and membership schema, and auth. The ownership of
  `ciApplying` by the apply thread is unchanged by this head and was not re-reviewed.
- A restart directory whose WAL is "unsaved" (`bootstrap.go:80-103`) silently becomes a first start. The restart
  contract's `bootLen ≤ i` excludes it only if `γ.cl.bootLen ≥ 1`, which the contract does not state. This is
  pre-existing and not part of these rows.

## Files

- Go test: `examples/axiomcx/bootrestartterm0/term0_test.go`
  (three tests: `TestRestartTermZero`, `TestFirstStartFields`, `TestRestartFields`). Uncommitted.
- Output: `examples/axiomcx/bootrestartterm0/output-2026-11-28.txt`.
- Fork clone: `(reviewer scratch) etcd` @ `be2e2542f`.


---

# Section B: WAL/snapshot rows, earlier-review coverage, MarshalPb (int-b2-fix/2026-11-28 @ 3ce80bc0c6)

Worktree `(a reviewer worktree)` (detached at 3ce80bc0c6). Base for diffs: `de8cdefa7f`.
Go: etcd fork `upamanyus/etcd` @ `be2e2542fe89` (branch `goose-lean-crashsync2/2026-11-28`), cloned to
`b/etcd`; bbolt fork @ `2f6fcfff7e4b` (branch `goose-lean-open-sync-early`), cloned to `b/bbolt`;
protobuf-go v1.36.12 (examples/go.mod:61); go1.27.3.

| # | Row | Verdict |
|---|---|---|
| 1 | `wal.bootOk`: `walOpened … walFresh true` → `walOpenedH … walFresh [] true` | **SOUND** |
| 2 | `snapFreeAll`: `snapFree p ∅` → every index's `backend.fileFreeDur` | **SOUND WITH CONDITIONS** |
| 3 | `snapDirInvH` in `SaveDBFrom`/`ReleaseSnapDBs` | earlier reviews do **not** cover this text; delta reviewed: **SOUND WITH CONDITIONS** |
| 4 | `storage.OpenBackend` post `(⌜UnsafeNoFsync = false⌝ -∗ backend.dbOpts γ.db)` | **covered** by `openbackend-dbopts.md` (re-checked at the new pins): **SOUND** |
| 5 | `proto.MarshalPb` post `⌜l ≠ null → d ≠ slice.nil⌝` | **SOUND** (Go test run, passes) |
| 6 | `bootstrap.wp_proofRestart` text unchanged; `walFiles` carries `walCommitLeFrom` | **confirmed** |

## Row 1: `wal.bootOk`: SOUND

Old (de8cdefa7f `WalApi.lean:583-586`): `walOpened h dir id cid walFresh true`, where `walOpened` =
`walOpen h 1 ∗ walRecs h σ sized ∗ walMetaIs ∗ ⌜h.dir = dir⌝`. New (`WalApi.lean:700-703`):
`walOpenedH h dir id cid walFresh [] true` = `walOpen h 1 ∗ walHistH h [] true ∗ ⌜walFoldChkFrom walFresh [] =
some walFresh⌝ ∗ walMetaIs ∗ ⌜h.dir = dir⌝` (`WalApi.lean:619-622`).

- `walHistH h Hs sized` (`storage/WalRecsH.lean:50-53`) has the same spatial parts as `walRecs`
  (`WalRecs.lean:205-209`: `walDiskAtI h.dir h.γ.inc d`, `monoListAuthOwn h.γh 1 d.H`, `walNamed h.dir h.γ.inc`)
  and drops the fold facts for `walSrvHist d.H = Hs`. With `Hs = []`: `walSrvHist` is two `List.map`s
  (`WalRecs.lean:106-107`), so the only new content is **`d.H = []`**: no `Save`/`SaveSnapshot` op in the WAL's
  layer-1 history (`WalHist`, `WalHist.lean:33-35`: "every Save/SaveSnapshot since Create").
- True of Go at a first start: `wal.Create` leaves `walDurFresh md` with `H := []` (`GooseLang/Ext/AbsDisk/Impl.lean:149-150`;
  the metadata, CRC and empty snapshot record `Create` writes are part of the fresh state, not ops). `bootstrap`
  (fork `server/etcdserver/bootstrap.go:54-160`), with no WAL (`memberAreasFresh` in `wal.bootRes`; `haveWAL`
  false), calls `bootstrapNewWAL` (`:868-886`: `wal.Create` + optional `SetUnsafeNoFsync`, no write) from
  `bootstrapStorage` (`:232-241`), then `cluster.Finalize` (backend only) and `bootstrapRaft` →
  `bootstrapRaftFromCluster` (`:585-598`, `:~640`: builds `MemoryStorage`, no WAL write). The only WAL writes in
  `bootstrap.go` are `:795,805,808` (`bootstrapWALFromSnapshot`, restart) and `:940` (`AppendAndCommitEntries`, only
  under `ForceNewCluster` in `bootstrapRaftFromWAL`, `:690-708`): all on the `haveWAL` path. So `d.H = []` at return.
  (The fork's unsaved-WAL discard, `:78-104`, is a restart path; the first-start contracts' precondition has fresh
  areas, so it is not reached.)
- New implies old: `walOpenedH_walOpened` (`WalApi.lean:637-646`) with `hcl := walCommitLeFrom_nil walFresh le_refl`
  (`WalLinkPure.lean:239`), exactly as `wal.bootOk_start` does (`WalApi.lean:735-737`). `walRecs_iff_hist`
  (`WalRecsH.lean:62-78`) shows that the only difference is the pure `walSrvHist d.H = Hs` vs the fold facts.
- Same text as `wal.Create.specSrv`'s post (`Spec/.../wal/CreateSrv.lean`), which is a hypothesis of
  `bootstrapNewWAL`'s linked result. This row adds no claim beyond it.

## Row 2: `snapFreeAll` → `fileFreeDur` for every index: SOUND WITH CONDITIONS

New def (`rafthttp/Net.lean:204-205`): `∃ F, ⌜∀ i, F !! i ≠ none⌝ ∗ [∗map] i ∈ F, backend.fileFreeDur (snapDBPath sd i)`.
`fileFreeDurF` (`storage/backend/FileDur.lean:142-146`) is the claim on the name `b` of directory `j` with
`h.cur !! b = none`, plus `nameCrash h j b (· = none)`: every crash that keeps the claim's entries below a committed bound
leaves the name absent (`CrashLeaves`, `FileDur.lean:52-53`). It is used in `bootOk` (`InvBoot.lean:320`), the
post of the first-start axioms `bootstrap.specOne`/`specDist`/`spec`/`wp_proofUnserved` only. `bootOkR` does not
have it (`InvBoot.lean:310-312` comment, `InvRestart.lean`), and their preconditions carry `wal.bootRes`
(`memberAreasFresh`: the data directory empty and wholly the caller's) and `bootCfgFresh`.

Go (fork): `bootstrap` → `TouchDirAll(DataDir)`, `TouchDirAll(MemberDir)`, `bootstrapSnapshot`
(`bootstrap.go:65-72,244-287`): `TouchDirAll(SnapDir)` (`client/pkg/fileutil/fileutil.go:49-95`) creates
`DataDir/member/snap` new and **syncs each created directory's parent** (`:79-90`), then runs `IsDirWriteable`. Next come
three `RemoveMatchFile`s (`tmp*`, `db.tmp*`, `*.snap`) on the empty directory, and `snap.New`. Between there and
`bootstrap`'s return, the only file made in the snapshot directory is the backend `db` (`bootstrapBackend` →
`OpenBackend`; not a `.snap.db` name) and the transient `.touch` of `IsDirWriteable` (created and removed, not a
`.snap.db` name). No `SaveDBFrom` can run before `bootstrap` returns, because the transport starts later in `NewServer`/`Start`.
- Leftover/orphan files of earlier generations: none on a first start (fresh data area). The one Go path that
  bootstraps "as new" over an existing directory (an unsaved WAL discarded, `bootstrap.go:78-104`) could leave
  `.snap.db` orphans from a `SaveDBFrom` that ran before the first `Save`. However, it is a restart, and no axiom whose
  post has `bootOk` covers a non-fresh data directory. **Condition 2a** (below).
- After a crash: the directory's own creation is durable (parent synced, `fileutil.go:86-90`); nothing was ever
  linked under a `.snap.db` name in it, so no crash can bring one back. If a crash lost the directory, every name in it is absent.
- The step from `fileFree` to `fileFreeDur` adds only the crash clause. Its truth rests on the data area being
  durably empty at the generation's start, which the model encodes as a fresh claim being durable at `0`
  (`crashLeaves_fresh`, `FileDur.lean:64-66`). **Condition 2b**.

Conditions (verbatim):
- 2a: "`snapFreeAll` stays in the first-start contracts only (`bootOk`, whose precondition has `memberAreasFresh`);
  it must not be added to `bootOkR` or to any contract that covers `bootstrap`'s unsaved-WAL discard path, where
  `.snap.db` orphans of a pre-first-`Save` `SaveDBFrom` can be present."
- 2b: "The member's data area is durably empty when the first generation starts (no un-synced removal of an earlier
  `member/snap/*.snap.db` that a power loss could undo): the deployment assumption behind `memberAreasFresh` and
  `crashLeaves_fresh`."

Aside (not this row): `IsDirWriteable` leaves a `.touch` name in `snap/` whose removal is not synced. That name is
covered by `snap.snapDirOwn` (all non-canonical names), not by `snapFreeAll`.

## Row 3: `snapDirInvH` in `SaveDBFrom`/`ReleaseSnapDBs`: earlier reviews do not cover this text. Delta: SOUND WITH CONDITIONS

Coverage check:
- `notes/axiom-review/snapdir-crash.md` (commit 03737865f6, 2026-11-24) reviewed a **proposed** body
  (`snapDirIs ∗ (body with fileAtDur ∨ crashed ∗ snapCrashTok)`), with the axioms "linearized at return". Its verdict
  was that this proposal was **not enough** (a stray after a crash between link and directory sync). It did not
  review the present text. The present `snapDirBody`/`snapFileAt` (`Net.lean:207-244`) implements its "what would
  work" section: the file pending at the link, durable at the sync. No review of that implementation exists.
- `snapdir.md` and `snapdir-right.md` predate it (fork `edc800c6f`, the non-crash body). `c-i2-snapdb.md` reviews a
  crash *law* (fork `e94f33b50`), not these axioms. `nonissues/etcd-snapdb-removed-before-dirsync.md` is a Go
  behaviour note, not a review of the statement. `grep -l 'fileAtPend\|snapDirInvH\|snapFileAt' notes/axiom-review` →
  only `c-i2-snapdb.md`, and only in passing.
- Spec text diff vs base (`Spec/.../snap/Snapshotter__SaveDBFrom.lean`, `__ReleaseSnapDBs.lean`): the precondition
  `inv snapDirN (snapDirInv …)` became `snapDirInvH …` (`Net.lean:258-260`: `∃ γk, inv snapDirN (snapDirInvK sd γd γk img Rm)`,
  `snapDirInvK` = `snapDirOwn ∗ (snapDirBody ∨ crashed ∗ token γk)`). The posts are unchanged (`snapSaved γd id`;
  ReleaseSnapDBs gives back nothing). The docstrings now describe the pending/durable ghost steps.

Delta review against the fork (`server/etcdserver/api/snap/db.go:39-98`, `snapshotter.go` `ReleaseSnapDBs`):
1. **Link step** (index in neither `E` nor `M`, so its `fileFreeDur` is in `F`): Go `CreateTemp`, `io.Copy`,
   `fileutil.Fsync(f)` (`:42-52`), then `os.Link(tmp, <id>.snap.db)` (`:62`). The bytes are durable before the name exists,
   and the name is not yet durable. The ghost puts `fileAtPend` (`pendNamed`: a crash leaves none or this inode) into `M`.
   This matches (`FileDur.lean:174-178`).
2. **Sync step**: `s.fsyncDir(s.dir)` = `fsyncSnapDir` (`snapshotter.go:41`, `db.go:127-137`: `OpenDir` + `Fsync`). It runs
   on both the link path (`:80`) and the `ErrExist` path (`:67`). At it the index joins `E` and the file becomes
   `fileAtDur`. This matches: after the directory fsync the entry is durable. A second saver's sync of a first saver's pending
   link is handled: the `ErrExist` path syncs before reporting success, so `E` gains the index then, and the first saver's later
   sync is a no-op. A sync failure returns an error with the file still pending in `M`; the error post claims nothing, which is consistent.
3. **Release of a pending file** (in `M` but not `E`): `os.Remove` without a directory sync. The ghost moves it out of `M`, into `E`,
   with `Rm j`. A crash may bring the file back or not; `E \ M → Rm j` covers both. A later `SaveDBFrom` of that
   index's sync then finds it in `E` already, as the header says. Release of a durable file (in `E ∩ M`): it leaves `M` with
   `Rm`, and a crash may resurrect it, also covered. This matches `nonissues/etcd-snapdb-removed-before-dirsync.md`.
4. **The ∃γk handle and the crash disjunct**: a running thread opens the invariant at a step with the
   generation's `notCrashed`, which the state interpretation owns (Perennial `GooseLang/NotCrashed.lean`:
   `wp_ncfupd`, `inv_nc_acc`). So a body realizing either axiom (non-value calls) can rule out `crashed` and step on
   `snapDirBody` as before. Neither axiom produces `crashed` or `token γk`. An old generation's handle does not fit
   the new generation's precondition, because `crashed` is at `hG.goose_localGS`'s crash GS. No new attack.
5. Pre-existing, not in the delta: re-saving an index in `E \ M` (released earlier) links a file under a name whose
   claim nobody holds (`F` excludes it). The post `snapSaved` is already true. This was the same in the old body
   (`snapFree p E`).

Conditions (verbatim):
- 3a: "On the file extension's configuration C, `fsync` of a directory makes a preceding `link` in it durable, and
  `fsync` of a file makes its data durable before a later `link` of it (the `fileAtPend`/`fileAtDur` split rests on
  both)."
- 3b: "`s.fsyncDir` is `fsyncSnapDir` (set in `snap.New`, `snapshotter.go:41`). Only tests replace it."

## Row 4: `OpenBackend`'s `dbOpts` post: covered, SOUND

`notes/axiom-review/openbackend-dbopts.md` (commit a14b61274e) reviewed this exact conjunct with
`dbOpts = onFs (bbolt.boltSyncs γ)`, at lean commit `73558d4d57`+`9f36497a5a`, etcd `e94f33b50`, bbolt `ea5656d`.
- Text: `git diff 9f36497a5a 3ce80bc0c6` on `Spec/.../storage/OpenBackend.lean`, `backend/DbOpts.lean`,
  `Proof/.../storage/OpenBackend.lean`, `Spec/go_etcd_io/bbolt/Api.lean` shows **docstring line-number updates only**. The
  triple, `dbOptsRaw`/`dbOpts` and `boltSyncs` are unchanged.
- Pins re-checked (the review's two greps): etcd `be2e2542f`: `.NoSync`/`.NoGrowSync` writes only at
  `server/storage/backend/backend.go:230,231` (`bopts`, from `bcfg.UnsafeNoFsync`, `server/storage/backend.go:38`) and `:534`
  (defrag's copied `options`). Defrag reopens with `b.bopts` (`:603`). bbolt `2f6fcfff`: writes only `db.go:191-192`
  (`Open`, a fresh `&DB{}` at `:183`) and `cmd/bbolt/command/command_bench.go:152` (not linked). Same as the review.
  (The etcd fork's own `go.mod` replaces bbolt by `19e0771`, but the translated and linked one is `2f6fcfff`, examples/go.mod:108.)
- Verdict: the review covers the head's text and pins. Not redone.

## Row 5: `proto.MarshalPb` `⌜l ≠ null → d ≠ slice.nil⌝`: SOUND

Axiom: `Spec/google_golang_org/protobuf/proto/MarshalPb.lean:38-45` is about `google.golang.org/protobuf/proto.Marshal`
applied to a `*T` of a registered type. At v1.36.12, `proto/encode.go:105-116`: a nil interface → `nil, nil`. This case does not
arise, because the argument is `interface.mkOk (PointerType ty) #l`, a non-nil interface even when `l = null`. Otherwise
`MarshalOptions{}.marshal(nil, …)`, and if the result is empty with no error, `emptyBytesForMessage(m)` (`:137-142`) returns
`nil` iff `!m.ProtoReflect().IsValid()` (a nil `*T`), else `emptyBuf[:]`, a non-nil zero-cap slice. A non-empty encoding
comes from `make` (`:183`), which is non-nil. So `l ≠ null → d ≠ nil` holds. `ownSliceCap` of `emptyBuf[:]` (cap 0) owns no
byte, so sharing `emptyBuf` across calls is harmless.

Go test: `examples/axiomcx/marshalpb-nonnil/marshalpb_test.go`, output saved in
`examples/axiomcx/marshalpb-nonnil/output-2026-11-28.txt` (go1.27.3, examples/go.mod pins: etcd api/server
`be2e2542fe89`, raft `d2c16c558247`, protobuf v1.36.12). It covers empty `etcdserverpb.Metadata`, `raftpb.HardState`, `Entry`,
`ConfState`, `walpb.Snapshot`, `walpb.Record` and `etcdserverpb.InternalRaftRequest`, each with `len=0 cap=0 nil=false`; non-empty
`Metadata`/`HardState`, with len 4 / 2 and non-nil; nil `*Metadata`/`*HardState`, giving `nil=true` (outside the claim). **PASS**.

## Row 6: `bootstrap.wp_proofRestart`: text unchanged, confirmed

`git diff de8cdefa7f 3ce80bc0c6 -- Spec/.../etcdserver/bootstrapRestart.lean Proof/.../etcdserver/bootstrapRestart.lean`
is empty. The docstring's claim (`Proof/.../bootstrapRestart.lean:44-50`) is that `walFiles` carries `walCommitLeFrom`.
At the head, `walFiles` (`storage/WalRecs.lean:243-251`) is `∃ (i : Nat) (d : WalDur), walDiskAtI a.dir i d ∗
walSyncedLb a.dir i |d.H| ∗ walNamed a.dir i ∗ walUnlockedTok ∗ callPerm ½ ∗ ⌜walRead … = some σ ∧ walFoldChkFrom
walFresh … = some σ ∧ metadata ∧ sized ∧ walEntsSized ∧ walCommitLeFrom walFresh (walSrvHist d.H)⌝`. It is over an
incarnation `i`, and its last conjunct is `walCommitLeFrom`. **Confirmed.** (The crash variant `walFilesC`, `WalRecsCrash.lean:67-72`,
does not carry it; the restart contract's premise `srvFiles`, `InvRestart.lean:103`, is over `walFiles`.)

## Files
- `examples/axiomcx/marshalpb-nonnil/marshalpb_test.go`
- `examples/axiomcx/marshalpb-nonnil/output-2026-11-28.txt`
- Go clones: `(reviewer scratch) etcd` (be2e2542f), `(reviewer scratch) bbolt` (2f6fcfff)


---

# (C) §7 — `OsFile.szCrash`: an ftruncate's crash size is exact (commit 37a88a324f)

Worktree `wt-c` @ 3ce80bc0c6. Kernel source: upstream `v7.0` (`Makefile` VERSION 7 PATCHLEVEL 0 SUBLEVEL 0),
`fs/ext4/{inode,orphan,extents,file}.c`, fetched into `c/k/`. C's kernel is Ubuntu `7.0.0-38-generic`; I read
upstream, not Ubuntu's tree (the Ubuntu delta to `ext4_setattr` is assumed nil).

**Verdict: SOUND WITH CONDITIONS** (the kernel argument holds; the measurement is thinner than "measured on C"
suggests).

## 1. What changed (Lean)

`GooseLang/Ext/Fs/Impl.lean`:
- `OsFile.szCrash : Nat → Prop` (l.257-266), default `True`; `ofDisk` sets `{sz}` (l.285), `synced` sets
  `{f.size}` (l.551).
- `OsFile.land` (l.537-541): `szCrash` gains `{sz}` for a truncate (`OsChangeKind.isTrunc`, l.530), and the whole
  interval `[min f.size sz, max f.size sz]` for a pwrite/fallocate.
- `CrashFile` (l.1303-1311) gets a third size conjunct: `sz = f.size ∨ sz = f.sizeLo ∨ f.szCrash sz ∨ ∃ in-flight
  c on i, (c.kind.isTrunc → sz = c.target)`.
- Callers of `land` with a truncate: `FtruncateFinish` (l.996-1002, success or error-with-landing), `OpenEffect`
  with `O_TRUNC` (l.739, announce+land at once; open failure may or may not apply it, l.944).

Old: a crash size was any `sz` with `sizeLo ≤ sz ≤ sizeHi` (or towards an in-flight target). New: additionally
`sz` must be the current size, `sizeLo`, a truncate target since the last sync, inside some pwrite/fallocate's
[old,new] interval since the last sync, or anything (range-bounded) while a non-truncate change is in flight,
or exactly the target of an in-flight truncate.

**Excluded outcomes** (precisely): sizes strictly between a truncate's old size and its target that no
pwrite/fallocate since the last sync passed through and that are not `size`/`sizeLo`. E.g. synced at 16384,
`Truncate(20007)`, `Truncate(32768)`, crash: old allowed `[16384, 32768]`; new allows `{16384, 20007, 32768}`
(the Go example). Or synced at 10000, `Truncate(0)`: old `[0,10000]`, new `{0,10000}`. Nothing previously
excluded becomes allowed (the new conjunct only strengthens `CrashFile`).

## 2. Evidence

`examples/osfs/semantics/data_truncate_size_exact.go` (indexed in `doc.go:43-44`, "pending review") claims
"documented in the source and measured on configuration C", citing
`notes/axiom-review/fs-config/trunc-size.sh` (40 crashes, 2026-11-25).

- The script is real crash methodology (dm-linear over loop, `dmsetup suspend --nolockfs` at random times, image
  copy, recovery by a kernel mount = journal replay + orphan cleanup, size via debugfs), consistent with C's other
  scripts. It mounts with `commit=1` (allowed by C, README table "any `commit=` interval").
- **Gaps**: (a) it exercises **only pure truncates** (`truncate -s` loop on a file synced at 16384); no delayed
  allocation, no pwrite interleaved, no same-size truncate, no `O_TRUNC`, no fallocate. (b) No raw output is
  committed, only the one-line summary in `fs-config/README.md:38-42` ("40 crashes, all 8 seen, exit 0").
  (c) The interaction with delalloc appends rests on "the reviewer measured on C a loop mixing delayed-allocation
  appends, an in-place write and truncates up, down and to the same size, 40 power losses"
  (`notes/axiom-review/c-i1-bbolt-crash.md:92-94`, `notes/etcd-dist-d6.md:722`) — **no script or output for that
  mixed run exists in the tree** (grep for it: nothing). So the mixed case, which is exactly where a violation
  would hide, is backed by source reading plus an unreproducible claim.
- Older measurements give at most one data point: `crash.sh`'s `shrink-grow` (`crash.sh:20-21,78`: truncate 100,
  fsync, truncate 8192, one dm-delay crash, expected `size 100, or 8192`) is consistent with exactness for one
  grow, but is a single deterministic interleaving aimed at the tail bytes, not a search for intermediate sizes.

## 3. Adversarial kernel analysis (upstream v7.0)

The on-disk size after recovery is the `i_disksize` copied into the raw inode (`inode.c:4715`
`ext4_isize_set(raw_inode, ei->i_disksize)`) by the last `ext4_mark_inode_dirty` in the last committed jbd2
transaction. So the crash sizes are a subset of the values in-memory `i_disksize` takes since the last fsync.
Every writer of `i_disksize` in v7.0:

| writer | value | inside the model's set? |
|---|---|---|
| `ext4_setattr` size change (`inode.c:5918-5986`) | `= ia_size` and `i_size_write(ia_size)` together under `i_data_sem`, one handle, growth and shrink alike; shrink adds the orphan in the same handle (5932-5935) | yes: target, exactly |
| `ext4_setattr` with `ia_size == i_size` | no handle, `i_disksize` untouched (may stay `< i_size` with pending delalloc) | nothing new |
| orphan cleanup after a crash mid-shrink (`orphan.c:328-337`) | `ext4_truncate(inode)` at `i_size` (= on-disk target); `ext4_truncate` never writes `i_disksize` (checked, `inode.c:4507ff`) | yes |
| delalloc writeback (`inode.c:2531-2543`) | `min(start_pos, i_size)` under `i_data_sem`, only if larger | see below |
| `ext4_da_do_write_end` (`inode.c:3244-3245`), non-delalloc `write_end` (1465, 1582) | per-folio end of a write `pos+copied` | inside that pwrite's interval |
| fallocate `ext4_update_inode_size` (`extents.c:4652, 4781`) | chunk ends | inside the fallocate's interval |
| `ext4_update_disksize_before_punch` (`inode.c:4221-4241`) | `min(i_size, off+len)`, only increases | punch/zero-range: not modelled ops; anyway in `(i_disksize, i_size]` |
| DIO extension (`file.c:319`) | `offset+written` | Go's os does no O_DIRECT; inside the write's interval |

Invariant: `i_disksize ≤ i_size` always; every effective truncate sets `i_disksize = i_size = t`; afterwards only
monotone increases clamped to the current `i_size`, which itself rises only by pwrites/fallocates whose landed
intervals chain from `t` to the current `i_size` and are all in `szCrash` (nothing is removed from `szCrash`
before a sync). After fsync, `i_disksize = i_size = f.size` (writeback of all delalloc, then commit), matching
`synced`'s `{f.size}`. Hence every committed `i_disksize` is in the model's set.

Scenarios checked specifically:
- **truncate then extending pwrite, crash**: sizes `t` or writeback points in `(t, new]` — pwrite interval. OK.
- **truncate not yet journaled**: crash leaves the last committed value — an earlier member of the set. OK.
- **i_disksize < i_size at truncate** (pending delalloc): grow jumps `D → target`; shrink sets `target` (even
  *raising* `i_disksize` when `D < target`). Exact either way. Unwritten delalloc blocks below are holes
  (content question, not this row).
- **writeback racing a shrink**: writeback reads `i_size` and writes `i_disksize` under `i_data_sem`
  (2539-2543), the truncate writes both under `i_data_sem` (5963-5978): writeback cannot re-raise past the new
  size. The truncate's pages past the end are dropped only after the handle (`truncate_pagecache`, 5996), but any
  writeback in between is clamped to the new `i_size`. OK.
- **same-size ftruncate** with pending delalloc: no handle; earlier pwrite intervals remain in `szCrash`. OK.
- **O_TRUNC**: VFS `do_truncate` → `notify_change` → `ext4_setattr` (same path); open on an empty file: no-op.
  Model lands atomically within the `Open` step (l.739) and allows a failed open with or without it (l.944). OK.
- **fallocate KEEP_SIZE**: never touches `i_size`/`i_disksize` (model `FallocKeep`: no change). OK.
- **setattr failure** (`ext4_orphan_add` error): `i_disksize` restored to `old_disksize` before
  `mark_inode_dirty` (5974-5975); later `ext4_truncate` errors leave the target. Model's `FtruncateFinish`
  failure branch allows both. OK.
- **in flight**: truncate in flight → old values or target (model: `f.size/sizeLo/szCrash` or target); a pwrite in
  flight lifts the `szCrash` restriction entirely (range only). OK.
- Journal mechanics: jbd2 replays whole transactions; frozen buffer copies keep each committing transaction's
  inode image consistent; `i_size_lo/high` are in the journaled inode block. C excludes `fast_commit`,
  `inline_data`, `data=journal`, `nodelalloc` (README table), so their paths are out of scope.

I found **no reachable size on C that the new rule excludes**.

## 4. Who needs it

`grep szCrash Proof/`: only `Proof/go_etcd_io/bbolt/Crash/Dur.lean:103` (comment) via the ghost state
`OsMeta.xs`, which mirrors `szCrash` (`GooseLang/Ext/Fs/Ghost.lean:94, 306-308`); `XsAl` (Dur.lean:107-110)
requires every crash size be a multiple of 4096 while idle, and `XsOne`; `Proof/os/CrashSt.lean:246` uses
`isTrunc`. Over the old semantics `XsAl` is unprovable after `DB.grow`'s `file.Truncate(sz)` and before its
`Sync`: a crash could leave any size in `[old, sz]`, not page-aligned, breaking the whole-pages clause of
`bDur_okS`/`FileOkS`.

Minimal Go program whose verification needs it:
```go
f, _ := os.OpenFile(p, os.O_RDWR, 0)   // synced at 32768 (8 pages)
f.Truncate(65536)                      // DB.grow, page-aligned target
// crash here; on recovery assert fi.Size()%4096 == 0
```
Old semantics: 40000 is a legal crash size, assertion unprovable. New: `{32768, 65536}`.

## 5. Settling crash test (not run: needs root, loop devices, dm; not attempted)

Extend `trunc-size.sh` into a logged mixed workload on C with default mount (no `commit=` and with `commit=1`),
≥200 crashes each, raw output committed: a single writer that, from a synced size S, loops over
{pwrite appends of non-aligned lengths (delalloc), in-place pwrite, ftruncate up/down/same-size to
non-aligned targets, `open(O_TRUNC)`, `fallocate(KEEP_SIZE)` past EOF}, recording each op with a sequence
number in a side file on another device (or choose targets so that each permitted set is recognisable, e.g.
appends only in `[A,B]` and truncate targets outside it). After each frozen-copy recovery, check the recovered
size against the model's set (`S`, targets, union of append intervals) computed from the log prefix since the
last sync. Also run the existing `trunc-size.sh` unchanged and save its output.

## Conditions (verbatim)

1. "Commit the mixed-workload crash measurement (truncates up/down/same-size interleaved with delayed-allocation
   pwrite appends, plus `O_TRUNC` and `fallocate KEEP_SIZE`) as a script under `notes/axiom-review/fs-config/`
   with its raw output, and cite it from `data_truncate_size_exact.go`; until then the example's 'measured on C'
   covers pure truncates only and the mixed case is 'documented (ext4_setattr, ext4 writeback's clamp under
   i_data_sem)'."
2. "Save `trunc-size.sh`'s raw output (the recovered sizes) next to the README summary."
3. "Keep the rule pinned to C: it depends on `fast_commit`, `inline_data`, `data=journal` and `nodelalloc` being
   absent (README's C table); the example should say so."

None of these is a soundness defect found; the rule matches v7.0 ext4 source on every path I examined.
