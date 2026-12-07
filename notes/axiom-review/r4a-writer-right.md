# REV: non-author review of R4-A's definition changes reaching axioms (bbolt's writer right)

Branch `i88b-r4a/2026-12-07`, head 59dfc34d0d, worktree /shared/etcd-grove-wt/i88b-r4a. Diffs are
`git diff origin/lean...HEAD`. Axiom list: the land-time `nomention`
(/shared/tmp/zeldovich-proving-3/i88b/review/nomention-r4a.txt): 28 axioms. Read-only review, no build run.
Go line numbers are from the pinned sources (`.lake/go-src/{bbolt,etcd}`).

## Overall verdict: SURVIVES. No axiom becomes false or vacuous.

- **Group A** (27 axioms: `EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `auth.NewAuthStore`,
  `bootstrap.{wp_proofOne,wp_proofRestart,wp_proofUnserved,wp_proof_dist}`, the 19 `etcd_dist.*`): they reach
  only `backend.ownWTx` → `backend.wTxWr` → `bbolt.txWr`, through the backend's batch lock. `ownWTx` now also
  requires the persistent `wTxWr tx γ`: "the backend's write transaction holds the whole writer right". These
  axioms both assume and produce this. Where they produce it, it is a **stronger claim, and true** of the real
  code. Where they assume it, every backend that is actually built satisfies it, so no precondition becomes
  unreachable.
- **Group B** (`bbolt_etcdapi.server.defrag.wp_proof`, interim): reaches `srvPhase`, whose `live`/`lent` gain
  `∃ q, boltWr c.γ q false`. The phase sits inside `srvCtx`'s invariant, so defrag both receives the conjunct and
  must restore it. It can: the conjunct is existential in `q`, and real `Open` gives the whole right of the new
  database. The claim is **stronger, and true**.

## 1. What the definitions mean (sealed in `Spec/go_etcd_io/bbolt/Api.lean`)

- `boltWr γ q s = ∃ k, own B.wr (◯F{q} k) ∗ ⌜s → k = 0⌝` (`Inv/Wr.lean:29`). The authority `●F n` is in the
  writer slot invariant `wrSlot` (`Inv/WrSlot.lean:126`), inside `isBolt`.
- `txWr tx γ q = ∃ r, reg tx B r ∗ ⌜r.rw ∧ r.wq = q⌝` (`WrSlot.lean:63`). This is a persistent registration in
  the transaction map (`Inv/Txs.lean:91`). While the writer is live, `wrHeld` keeps the writer's fragment inside
  the slot.
- Producers are proved, not axiomatized, over the real bbolt code (this branch's
  `Proof/go_etcd_io/bbolt/{Tx__Commit,Tx__Rollback,Tx__close_w,...}.lean`):
  - `Open` gives `boltWr γ 1 false` in both holders (`ApiOpen.lean`, `openGot`).
  - `Begin(true)` takes `boltWr γ q s` and gives `txWr tx γ q`.
  - `Commit` and `Rollback` give `∃ q, txWr tx γ q ∗ boltWr γ q false` back.
  - `boltWr_back` (`InvBbolt.lean:612`) and `txWr_agree` show that a writer begun at `q = 1` gives the whole right
    back.
- Go: `beginRWTx` takes `db.rwlock` (`bbolt/db.go:1054`, "only one writer transaction at a time"), and
  `Tx.close` releases it (`bbolt/tx.go:365`). So "the live writer holds the right" is the ghost reading of the
  rwlock.

## 2. Group A: the 27 axioms reaching `ownWTx` / `wTxWr` / `txWr`

**Path.** None of these axioms mentions the moved names directly. Their statements name the server's
persistent views (`isServerReqM`, `isServerReadM`, the `bootOk` rows of `bootstrap*`, the `_dist` contexts).
These reach `backend.isBackend`, whose batch mutex holds `batchFree` (`InvBackend.lean:1447`) → `batchPhys`
(`:1381`) → `ownWTx st.tx γ.db st.C st.S`. Some also reach `batchLocked`/`btW` (`InvBatch.lean:44`) as hook
pre- and postconditions: `hooksSpec` inside `isBackend`, and `BackendHooks.OnPreCommitUnsafe.spec`. None of them
reaches `wrTok` or `boltWr`: the `nomention` lists neither for them.

**Direction.**
- **Assumed** (inside a lock invariant the axiom opens, or a hook it is handed): the axiom gets more,
  `wTxWr`, so it claims less.
- **Produced**: the axiom closes the lock or returns a lock-holding state, or the `bootstrap*`/`_dist` posts
  build `isBackend`. Here it must establish `wTxWr` of the transaction in the batch.

**Is the produced claim true of real etcd?** `wTxWr tx γ` says that the batch transaction was begun with the
whole writer right of the backend's bbolt database. In the code in scope, every `Begin(true)` on the backend's
`b.db` is the batch transaction's own:
- `newBackend` opens the database (`backend.go:236`), then `newBatchTxBuffered` → `Commit` → `commit(false)`
  → `begin(true)` (`batch_tx.go:324, 262-264, 306`);
- each later `commit(false)` re-begins (`batch_tx.go:306`) after committing the previous one, which gives the
  whole right back (`boltWr_back`);
- reads use `Begin(false)` (`backend.go:389, 1112`), and take no share.

The proved specs show the same: `newBackend.lean`, `backend__unsafeBegin.lean` (`wrTok` → `wTxWr`) and
`batchTx__commit.lean` (`ownWTx` of the new tx, `wrTok` on stop) are all on this branch and compile. No one
else holds a share of the backend's γ: no axiom names `boltWr`/`wrTok` for it, and `wrTok` is consumed by the
batch's own `Begin`. So a client cannot combine a produced `wTxWr` with another fragment to derive `False`:
- `txWr` is a persistent registration and conflicts with nothing;
- the writer's fragment lives in `wrHeld`, inside bbolt's invariant;
- `txWr_agree` relates two `txWr` facts of the same `tx` only, and Goose never reuses a location.

**Restarts and crash mode.**
- `bootstrap.wp_proofRestart`/`wp_proofUnserved` reopen through the same `newBackend`.
- In crash mode, `Open` (`.inv` holder) also gives `boltWr γ 1 false`.
- Snapshot recovery (`SnapApplyOpen`) builds its backend through the proved constructor.
- Once stopped, `batchFree`'s `bStopped` arm holds no `ownWTx`: nothing is required after
  `CommitAndStop`, matching `commit(true)` not re-beginning (`batch_tx.go:305`).

**Not in scope.** `backend.defrag` re-begins on a reopened `b.db` (`backend.go:607`; on a failure, `:691`,
`:782`). No axiom reaches it: `authMaintenanceServer.Defragment` is proved over a names-only inner call. Its
future proof must give the batch the new database's whole right, which `Open` provides (`:603`). It is an
obligation, not a counterexample.

**Verdict A: survives** (meaning stronger where produced, weaker where assumed, true of the code in both).

## 3. Group B: `bbolt_etcdapi.server.defrag.wp_proof`

**Path.** The pre is `srvMu s g sn ∗ srvSnap s` (`Spec/.../server__defrag.lean`): the invariants of `s.mu` and
`srvCtx`, whose cell phase is `srvPhase` (`SrvInv.lean:331-336`). `live c` and `lent c evs0` now carry
`∃ q, bbolt.boltWr c.γ q false` (this is also how defrag reaches `boltWr`). `srvOpened.law` deposits
`boltWr γ 1 false` when the cell first goes live. Each writing session takes half of whatever share is there
for its `Begin(true)` and drops what it gets back, so the phase's share can shrink below 1.

**What defrag must do with it.**
- It opens `live c` under the write lock and gets a share of the old `c.γ` (more for it).
- It moves to `lent c` (carrying the share along), then to `closed` (dropping it: affine).
- After reopening `db` it re-establishes `live c'` and must supply `∃ q, boltWr c'.γ q false`. Real `Open`
  gives `boltWr c'.γ 1 false` (`openGot`).

None of its steps needs the old database's whole right:
- the old `db` is closed at `CloseHold.inv`, and `closeHold .inv` takes no `boltWr`;
- the copy `tmpdb` is a fresh `Open` with its own whole right. Each `tmptx` begins at `q = 1` and gets it back
  whole through `txWr_agree`, and `tmpdb.Sync()` then `Close` at `caller true` need `boltWr γtmp 1 s` →
  `boltWr γtmp 1 true`, which that chain provides (W5's R4 in the axiom's docstring).

So the added conjunct is both satisfiable at every phase defrag must establish and true of the real code
(`examples/bbolt/etcdapi/server.go`'s `defrag` reopens with `bolt.Open`). A share held across defrag by a serving
session concerns the old γ, a different ghost name, and cannot conflict. The pre is still met: `Server` and
`srvOpened.law` establish `live` with Open's right.

**Verdict B: survives** (stronger, true; no precondition made unreachable).

## 4. Notes (not findings)

- **H1 (hygiene).** After sessions, the `live` phase's share is an unknown `q ≤ 1`. Nothing can recover the
  whole right of the served `db` (sessions drop what they get back), so a future `DB.Sync`/`Close caller true` on
  the served database would be unprovable as stated. Defrag does not need it, but W5 or a later change might.
  Giving shares back (`boltWr_combine`) instead of dropping them would keep the option open.
- `txWr` facts outlive their transaction (persistent). That is harmless, since only `txWr_agree` on the same
  location reads them.
