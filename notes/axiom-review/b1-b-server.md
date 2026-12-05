# B1 + (W-real) + B3's half share: review of group (b), the five server axioms (2026-12-05)

Non-author soundness review (the `axiom` skill's method) of the change proposed in `notes/etcd-dist-d6.md` §13, taken
as **one change**: §13.4 (B1: `kbIcLaw` becomes an update, `obsInX`, `certK`, `certK_get`), §13.3 ((W-real): `obsInW`
deleted, the commit specs' posts return `W ∗ Qw`), §13.6 (B3: `kvBk` becomes `mvccBackend ½ ∗ token E.γl`), and §13.8.
Branch `b1rev-b/2026-12-05` off `origin/imgrow3/2026-12-05` (`6df362412f`). Go: etcd at the pin of `etc/goose.py`
(`upamanyus/etcd` `d60ae0595`; `batch_tx.go` is byte-identical to `.lake/go-src/etcd` at `8c28a4296`). No Lean built
or run. No counterexample program was written: no attack below got as far as a Go panic.

Axioms reviewed (texts unchanged by the proposal; their meaning changes through the definitions):

| axiom | file |
|---|---|
| `etcd_dist.Serve_dist.wp_proof` | `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean:112` |
| `etcd_dist.NewPeerHandler_dist.wp_proof` | `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewPeerHandlerDist.lean:61` |
| `EtcdServer.leaseTimeToLive.wp_proof` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseTimeToLive.lean:31` |
| `EtcdServer.rangeStream.wp_proof` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__rangeStream.lean:28` |
| `EtcdServer.monitorStorageVersion.wp_proof` | `Proof/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorStorageVersion.lean:24` |

## Verdict

| axiom | B1 + (W-real) | B3 (`kvBk`) | verdict |
|---|---|---|---|
| `Serve_dist` | non-monotone, unused by the Go | non-monotone, unused by the Go | **sound** |
| `NewPeerHandler_dist` | non-monotone, unused by the Go | non-monotone, unused by the Go | **sound** |
| `leaseTimeToLive` | non-monotone, unused by the Go | non-monotone (auth-on branch only), unused | **sound** |
| `rangeStream` | non-monotone, unused by the Go | non-monotone (auth-on branch only), unused | **sound** |
| `monitorStorageVersion` | non-monotone; its Go really commits (below), through the proved commit spec | not reached | **sound** |

Two findings for the port, neither a soundness problem of these axioms (F1, F2 below), and two line-number corrections
to §13 (F3).

## 1. The changed definitions, read from the tree

**B1 and (W-real) change `kbIcLaw` only** (`storage/backend/InvBackend.lean:1982`). `obsInW` (`:1971`) and `certK`
(`:2049`) are named by no axiom (§13.8's scan, and grep: `kbIcLaw`, `obsInW`, `certK`, `kbIcM` occur only in
`storage/backend/*` and `storage/InvOpen.lean`). `kbIcLaw` reaches an axiom only through
`isBackend = isBackendX … (∃ md, cmtInvM γ P W Pk md ∗ bModeTag …)` (`:2138`) → `cmtInvKc` (`:2015`, crash mode
only), whose conjunct it is.

- **Old ⊢ new** (checked by hand, §13.4's claim holds). From `obsInX S X`, `obsIn S` by `obsIn_eq` (the `∃ X` pulled
  out of `obsIn`'s `∗`, `:1714`), hence `obsIn ∨ obsInW`; the old `□ ∀ S, … -∗ □ IC S` gives `□ IC S`. Since the
  conclusion is persistent, `obsInX ∧ □ IC S ⊢ obsInX ∗ □ IC S` keeps the input. A `fupd` intro gives the new law.
  The new law does not imply the old (it is an update at `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN`, the old one a plain wand).
  Deleting `obsInW`'s disjunct alone is also old ⊢ new. So `kbIcLaw`, `cmtInvKc`, `cmtInvM`, and `isBackend` all get
  strictly **weaker**: `isBackend` (`∃ md`) is monotone in its mode's content.
- `kbStepI` is unchanged (`:1959`).

**B3 changes `kvBk`** (`etcdserver/apply/Chain.lean:980`) from `mvccBackend E.γ 1 B (E.Pk B)` to
`mvccBackend E.γ ½ B (E.Pk B) ∗ token E.γl`. Neither implies the other.

## 2. Where the changed text sits in each axiom

Every chain below was followed in the tree. All of it is in the pre, under persistent modalities (all five pres'
server facts are persistent).

**`isBackend`** (B1, (W-real)):
- (a) **mvcc's store lock.** `isServerReadM` (`ReadOn.lean:97`) → `srvReadFieldsAtM` → `□ isMvcc v.kv E.γ` → … →
  `muInv` (`mvcc/InvStore.lean:5019`) → … → `bkReq` (`:2344`) → `isBackend`. This is inside the lock invariant of
  `s.mu`, so the axiom both receives it (`Lock`) and must give it back (`Unlock`), with 0 wands. `isBackend` is
  persistent, so the give-back is free from what was received. The net effect is that the axiom receives less.
- (b) **`s.bemu`'s RWMutex guard.** `srvBemuReaderAt` (`InvApplyAll.lean:139`) → `bemuP` (`:93`) → `srvBeRO`
  (`InvApplier.lean:895`) → `∃ gx Pk, isBackend d.γB d.P (mvccW gx) Pk d.be`. The lock predicate is existential in
  `Pk` and in the mode. This holds for `monitorStorageVersion` through `srvSVRes` (`InvStorageVersion.lean:70`), and
  for `Serve_dist`/`NewPeerHandler_dist` through `srvRunPool` → `srvBemuReader`.
- (c) **The lessor's deleter.** `apply.isApplyLessor` → `revokeClause` → `mvccDeleter` (`Spec/…/mvcc/Api.lean:485`) →
  `mvccBackend` (`:397`, `□ backend.isBackend …`). This is inside a persistent triple that the pre holds: in the
  triple's pre (net positive: the axiom must supply it to call `rd`) and in its post (net negative: the axiom gets it
  back). Under 0 wands, but under the triple's universal `∀ q B P …`.
- (d) **Through `kvBk` itself.** `mvccBackend` holds `□ isBackend`, so every occurrence of `kvBk` below also carries
  `isBackend`.

**`kvBk`** (B3), in the four axioms other than `monitorStorageVersion`:
- The chain is `srvReadFieldsAtM` → `srvKVInvsM on` → (only at `on = true`, `ServerOnDefs.lean:275`) `srvUberOn s`
  (`:254`).
- `srvUberOn` is `□ ∀ E γa ua, ⌜E.authMode = .on γa⌝ → srvUberBase s ua E -∗ (∀ γc, … apply.uberKVC …) ∗ (∀ …,
  apply.uberAdmC …)`. Through it, `kvBk` occurs in two places:
  - on the **left of that wand**: `srvUberBase` → `apply.uberBaseAuth` → `uberIs` → `applierSpecW` → `applierSpec` →
    `applierTriples` (`Chain.lean:2361`), in the KV triples' pres (`rangePre`/`putPre` → `kvOwn` → `kvBk`) and in
    their posts (`kvPostF` → `kvOwnAt` → `kvBk`);
  - on its **right**: in `uberKVC`'s triples.
- So it sits at depth 1–2 of wands' left sides, on both sides of each triple, universally quantified over `E`. It is
  genuinely non-monotone.
- For `leaseTimeToLive`/`rangeStream` it is reached only with auth on. In the auth-off case `srvKVInvsM false =
  srvKVInvs` does not name `kvBk`.

**Direction.** For every occurrence, the direction is **non-monotone** as text: in (a)/(b) the axiom receives a weaker
`isBackend`, so it claims more; in (c) and B3, mixed. This agrees with §13.7's table for these five. No occurrence is
in a post that the axiom must establish without first having received it.

## 3. Still true of Go?

A text-level change in a non-monotone position needs a semantic argument. It can make an axiom false only if two
things hold:
1. the axiom's own Go behaviour (its no-panic, and its posts) depends on the changed content;
2. the change lets a caller meet the pre in a state where that Go misbehaves.

### 3.1 B1 + (W-real): nothing these axioms' Go does depends on `kbIcLaw`'s strength

- **Who reads the law.** `kbIcLaw` and its certificate are read only by the backend's commit accessors,
  `cmtK_commitAU` and `cmtK_stopAU` (`CommitK.lean:114`, `:269`, `certK_get`). The other places are their producers,
  `unsafeCommit`'s `hFo`/`certK` (`batchTxBuffered__unsafeCommit.lean:259-287`) and the opener's `kbIcM`
  (`NewAlloc.lean:566`, `InvOpen.lean:127`). All of them are proved code.
- **Who looks at a backend's mode outside `storage/backend/`.** Only `dist/crash/BackendKeep.lean:128-302` and
  `MemberCrash.lean`. They take `cmtInvKc … IC …` existentially in `IC` and open only its `cmtN` invariant at a
  crash. Neither reads `kbIcLaw`.
- **What the five axioms carry.** They neither open a backend in crash mode nor destruct `cmtInvM`. They carry
  `isBackend` (∃ mode; in `srvBeRO` also ∃ `Pk`) into backend specs whose texts do not change (`BatchTx`'s lock,
  `UnsafePut`/`UnsafeDelete`, `Unlock.spec`, unchanged under (W-real): §13.3, "`Unlock.spec`'s text does not
  change"; `ReadTx`/`ConcurrentReadTx`).
- **So the axioms' proofs carry over.** A proof of any of these axioms over the old definitions uses `isBackend`
  abstractly, so it is also a proof over the new ones, provided the backend's proved specs are re-proved over the new
  law. That re-proof is B1's build obligation (§13.4's "Producers"); if it fails, the build breaks, not the trust
  base.
- **Only the monitor commits.** Of the five, only `monitorStorageVersion` reaches a commit itself.
  - `server.go:2272-2284` calls `monitor.UpdateStorageVersionIfNeeded()` (`version/monitor.go:108-119`), which calls
    `UpdateStorageVersion`.
  - That holds `s.bemu.RLock()` (`adapters.go:78-79`) and `tx.LockOutsideApply()` (`:82`), runs
    `schema.UnsafeMigrate` (`:84`), whose actions may `UnsafeDelete` (`schema/actions.go:48`,
    `schema/version.go:66`), and ends with `tx.Unlock()` (`:83`).
  - With a delete pending, that `Unlock` commits (`batch_tx.go:355-356`, the etcd-io/etcd#17119 rule) through
    `commit` (`:374-379`), `unsafeCommit` (`:381-406`) and `batchTx.commit` (`:281-300`) to bbolt's commit (`:291`).
  - The commit's certificate (the new law, at whatever `Pk` the backend was opened with) is the backend's proved
    accessor's business. The monitor gives `Unlock` the same resources as before.
  - The other four only read: `rangeStream` (`v3_server.go:198-230`, `txn.Range` through `ConcurrentReadTx`,
    `backend.go:304-308`); `leaseTimeToLive` (`:637-667`, `lessor.Lookup`); and the handlers of `Serve_dist`'s table
    and of the peer handler. Their writes are raft proposals applied by the apply thread, which `s.Start()` started
    before these axioms run (`memberUpOnL`).
- **Commit points and crash ordering, checked against Go for the decided placement** ((W-real) at the commit point,
  §13.3):
  - **Readers excluded.** The view's real move and the law's update run inside the accessor. It runs between
    `readTx.Lock()` (`batch_tx.go:376`) and `readTx.Unlock()` (`:378`), after the shared read transaction's
    `reset()` (`read_tx.go:133-138`, called at `batch_tx.go:397`; the deferred rollback of the old bbolt
    transaction is spawned at `:391-396`) and around bbolt's commit at `:291` (inside `t.batchTx.commit(stop)`,
    `:400`). No new reader can begin there: `ConcurrentReadTx` and the shared `ReadTx` users take `readTx.RLock()`
    (`backend.go:305`).
  - **New readers.** The next reader begins on the new bbolt transaction (`:404`) with an empty read buffer, so its
    view is `sData P st.S`, thin of `relog`.
  - **Readers that began before `:376`.** They hold the old transaction (kept alive by `txWg`, `:391-396`) and their
    buffer copy: a stale lower bound, as today.
  - **Moving the view earlier is invisible.** The move goes from `rtRes_cm_close` (before `:378`) to `:291`, inside
    the same locked interval, so no reader can tell.
  - **The write-back placement would have been wrong.** §13.3's check 3 holds in Go. Between `readTx.Unlock()` at
    `:334` and `readTx.Lock()` at `:376`, a reader can begin on the old transaction plus the new buffer, and see an
    entry deleted in the session, because the buffer records no deletes (`:339-354`). The monitor's own downgrade
    path is such a session: a delete in `Meta`, committed at `Unlock`.
  - **Crash ordering.** bbolt's commit at `:291` is the durability point. The certificate is persistent and about the
    data `S` being committed, and `kbStepI` moves the payload only at the commit's linearization. A crash after the
    law's update and before or during `:291` leaves the old committed data, with the payload unmoved. §13.6's law
    closes every invariant unchanged, so it changes no ghost state. Even a law that did change ghost state would only
    be a ghost step at the atomic commit point.
  - The pre-commit hook (`:384`) runs before the reset and the commit, within the same lock. It is not a second
    committer (§13.3 check 1). Its write of the consistent index is part of `S`.
- **Attack tried: a vacuous certificate.** Can a client use the weaker law to build a crash-mode backend whose
  certificate is vacuous, for example `IC := fun _ => False`, with the new law proved by refuting `obsInX` from an
  invariant that holds `W`'s exclusive part?
  - It does not reach these axioms. They build no backend, and `isBackend` exists only from `newBackend`'s proved
    opener, whose fresh-names update must produce `W γ ∗ Pk γ ∗ K γ ∗ kbIcM …` at once.
  - In any case, a law refuting a state the backend's proof does reach (the commit frame holds `W` and `Pk` from
    `batchFree`) is not provable, by Iris's soundness. No axiom is involved.
  - Abandoned.

### 3.2 B3: the four axioms never use `kvBk`

- **Where `kvBk`'s contracts are used.** Outside `apply/`, the only files that name `kvBk`, `applierTriples`,
  `uberKVC`, `srvUberOn` or `srvKVInvsM_uberOn` are on the apply thread's side: `NewServer*`, `UberKit`,
  `applyEntryNormal`, `applySnapshot` and its `SnapApply*`/`SnapSendBranch`, `StopShutdown`, `ApplyKVCore`,
  `InvApRes`, `InvApplier`, `KVStoreApi`, `AuthComp`, `ServerOnDefs`. None is on the read, serve or peer paths
  (`etcdstart`, `v3rpc`, the lease and peer handlers). So the in-process proofs these axioms cite never open
  `srvUberOn`.
- **The applier's Go is the apply thread's alone.** The uber-applier's methods are run by `applyEntryNormal` on the
  apply thread. Of the four axioms' Go, `rangeStream` and `leaseTimeToLive` do not call them (above). The client and
  peer handlers propose through raft and wait (`processInternalRaftRequestOnce`). The shapes of the results they wait
  for are in `isServerReqM`'s request-path facts, whose texts do not change.
- **So the change cannot reach their Go.** It alters a persistent hypothesis that the axioms' Go never exercises. It
  cannot let a caller meet the pre in a state where one of these four panics: the conjuncts that exclude their panics
  (`isApplyLessor`'s lookup clause, `isMvcc`, the field points-tos, `rangeSendOk`, …) keep their texts.
- **Is the half share consistent with the appliers' Go?** (Asked by the brief; it bears on whether the apply-side
  proofs can be redone, not on these axioms.) Yes, except F1 below.
  - Every mvcc contract that the steady-state appliers use takes any share `q`: `KV.Write`/`Put`/`DeleteRange`/
    `Compact`/`Commit` (`Spec/…/mvcc/Api.lean:526-648`), `Txn.End` (`:799-813`), and `mvccDeleter` (`:485-492`).
    That covers:
    - the apply loop's KV writes through `KV.Write` and `Txn.End` (`kvstore_txn.go:209-221`;
      `watchable_store_txn.go:22-47`);
    - the lessor's `Revoke` through `le.rd()` (`lessor.go`), one write transaction ended once;
    - compaction: `KV.Compact`, whose asynchronous batches (`kvstore_compaction.go:56-90`, `LockOutsideApply`, then
      `Unlock`, committing when deletes are pending) hold the compaction job's resources, not a share.
  - Only `KV.Restore` (`:665-681`) and `KV.Close` (`:1046`, `:1076`) need the whole share. In Go both run on the apply
    thread: `s.kv.Restore(newbe)` in `applySnapshot` (`server.go:1106`, under `s.bemu.Lock()` from `:1072`), and
    `s.kv.Close()` in the stop path (`server.go:955`). There the proof takes the other half from `srvShare` by
    depositing `token E.γl`. Only the apply thread holds `token E.γl`, so no one else can assemble the whole share.
  - Who holds the other half: the new invariant `inv shareN (srvShare γm bk Pk γl)` (`mvccBackend ½ ∨ token γl`). It
    is published in `srvRowBody`'s right arm and read by every committer's law, `kbIcLaw_srvICF`, for
    `mvccImage_commitE.law` (`Spec/…/mvcc/EtcdBackend.lean:402-412`, which takes a fraction `q`).

## 4. Findings for the port (not soundness of these axioms)

**F1. `token E.γl` is one name per `AEnv`, but `srvShare` is one invariant per backend: after the first snapshot
restore, `kvBk` cannot be re-established.**
- **The text.** §13.6 makes `γl` "a new `AEnv` field" and parameterizes `srvShare`/`srvRowBody`/`srvImgIr` by `bk`
  and `γl`. The `AEnv` is the same across `applySnapshot`: `kvBk` is rebuilt for the new backend `d'` under the same
  `E` (`SnapApplyKV.lean:59`, `:106`; `E.Pk` is a function of the backend).
- **The failure.** At the restore, the apply thread takes the old backend's half out of `inv shareN (srvShare γm bk …
  E.γl)` by leaving `token E.γl` there. `KV.Restore` then consumes `mvccBackend 1 bk` and returns
  `mvccBackend 1 bk'`. The old invariant can never again be given `mvccBackend ½ bk`, so it keeps `token E.γl`
  forever. The new backend's `kvBk` needs `token E.γl`, which is exclusive. So the apply thread's resources are not
  re-establishable after the first restore.
- **What it costs.** This is a completeness defect: an unprovable resource proves nothing false. But it would block
  (2b)'s restore window.
- **Fixes** (either):
  - make the lend token per backend, `E.γl : KBReal → GName` like `E.Pk`, with `kvBk := ∃ B, mvccBackend ½ B (E.Pk B)
    ∗ token (E.γl B) ∗ …`;
  - give `srvShare` a third, persistent arm `retired bk` (a discarded flag that the restore sets), so that the token
    can be taken back out of a retired backend's invariant.

**F2. The lent windows overlap with real concurrent commits.** §13.6 defers the law's lent arm to (2b). Go shows that
case is reachable, so (2b) needs a route that does not use the half share. The commits that can run while the apply
thread holds the share whole:
- **During `applySnapshot`.** Between `s.bemu.Lock()` (`server.go:1072`) and the old backend's `Close`
  (`:1151-1159`), the old backend's timer goroutine still commits (`backend.go:477-478`). `lessor.Recover` commits on
  the new backend before `Restore` (`server.go:1096-1099`, the comment at `:1087-1091`).
- **During the merged-snapshot freeze.** The timer, the compaction goroutine (`kvstore_compaction.go:56-90`) and the
  storage-version monitor (`adapters.go:78-84`; `bemu` is not write-locked there) can commit.

This is a risk to building (2b), not to soundness: the axioms are generic in the mode and in `Pk`.

**F3. Line numbers in §13** (etcd at the pin):
- The read transaction's reset is `batch_tx.go:397` (`t.backend.readTx.reset()`); `:391` is the spawn of the deferred
  rollback goroutine. §13.3 and §13.8 cite `:391` as the reset.
- `backend.run`'s commits are `backend.go:474` (`CommitAndStop`) and `:478` (`Commit`). §13.3 and §13.8 cite
  `:471`/`:475`, the `select`'s lines.
- The arguments do not change.

## 5. What was not tried

- No Lean. In particular, nothing here checks that the backend's commit accessors re-prove with the update-shaped law
  at `⊤ ∖ ↑γ.db.ns ∖ ↑cmtN`, or that `kbIcLaw_srvICF` is provable. Both are build obligations.
- The four `bootstrap.wp_proof*` posts (B2's link, B3's row) and `auth.NewAuthStore` are other groups' axioms.
- Whether the server's certificate (a committed prefix ending at the stored consistent index, with `mvccImage`
  exactly) is true at a commit by a non-apply committer (the monitor, the timer, compaction) between two of one
  entry's batch-lock sessions. Example: a conf change's membership writes, each `LockInsideApply` running the
  post-lock hook. That is `kbIcLaw_srvICF`'s and B2's (`consInv`'s) correctness, for the bootstrap group. It does
  not reach these five, which are generic in the mode and in `Pk`.
- `notes/audit.md` and `notes/axiom-review/README.md` are not updated (this review's brief allowed only this file).
