# k8s-dist K8: the store over a shared KV (scope, 2026-11-28)

Session K8-0 (etcd-grove-03's brief), branch `k8s-dist-k8/2026-11-28` off `lean` @ `5212560c0d`. Scoping only:
no Lean, no build. Sources: `notes/k8s-dist-lean-plan.md` (row K8, on `k8s-dist-k9/2026-11-28`), `notes/etcd-dist-plan.md`
§23/§26 (`KVPfxDist`), `notes/k8s-dist-k4.md`, `notes/k8s-dist-k9.md` (Handoff K9-20), the K1/K6 packet
`notes/k8s-dist-statement-packet.md` (branch `k8s-dist-stmt/2026-11-28`), the in-process driver
(`Proof/.../examples/k8s/etcd3/Inv.lean`, `realCheck`), Go `examples/k8s/dist/{store,storecodec}.go`.

## 1. The invariant

**In-process today** (`etcd3/Inv.lean`, `kInvBody γ c g0 γk`): one invariant holds etcd's whole client half
`etcdKV γk σ` (the sole writer), the lintest ghost history `ghostVar γ.h ½ h` with `run (k8setcd3S g0).M … h = some S`
(`pM (kSpec g0)`), the pending writes `ghostMapAuth γ.p`, the revisions' states `revOwn` (`γ.r`, `RevOk`,
the changes' mono list `γ.ch`, `KHistI`: no compaction, base fixed, **one change per revision of the whole KV**),
the store's history authority `shistOwn c σ` (`histAuth c.γh σ`, updated at every `KvNext` step), and `KOk c g0 S σ M nx`
(some configuration of `S` relates to `σ` by `KRelH`, `cf.st.hist.length = σ.rev`). Every step of etcd's state
passes through it, which is what keeps `histAuth` and `revOwn` complete.

**Dist (`kInvD`, new `Proof/.../k8s/dist/StoreInv.lean`).** What the driver owns:
- **The `/registry/` prefix share.** The start (K12) allocates `kvPfxH Γ.kv "/registry/" γs okS γhs σ₀` and the
  half `ghostVar γs ½ (view)`; `kInvD` is the owner's invariant `inv (kvClientN.@"k8s") (∃ v, ghostVar γs ½ v ∗ W v)`
  of `KVPfxDist`, `W` = `kInvBody` with `etcdKV γk σ` replaced by "the last state `σl` the store saw, its
  view `v`". The compactor workload owns `/k8sdist-compactor/` (its writer) and `compact_rev_key` (a second prefix,
  or the same owner): apart from `/registry/`, so its writes are `PfxLocal` elsewhere.
- **Foreign revisions** enter only at the store's own firings: `kvPfx_au1H`/`kvPfx_readAuH` hand the callback the
  current full `σ` (with `KVExt σ₀ σ`, a lower bound of `σ.changes`). Between `σl` and `σ` every change is
  foreign (no key under `/registry/`), so `W` catches up in one go: the ghost run takes `σ.rev - σl.rev` foreign
  steps (K4's `foreignL`: items kept, `rv + 1`, the store re-appended to `hist`), `histAuth` gets one entry per
  foreign revision (`histAuth_next` iterated over `σ.at r → σ.at (r+1)`, each a `KvNext` with no `/registry/` change),
  `revOwn`'s map gets those states. **Gap:** today's share proves "no other owner changed my keys" only through the
  current view, which does not exclude a put-then-delete. The ghost variable must carry the prefix's
  revision-indexed changes (`pfxChs p σ : List (Nat × List Change)`), which other owners' `PfxLocal` updates keep;
  equal `pfxChs` then means "no `/registry/` change in between" (K8-2).
- **Compaction** never changes the client `KVState` (`KVExt` keeps `σ.compacted`; `KV_Compact_dist` is a permit,
  `kvCpOk`), so `KHistI`'s `compacted = 0` and base stay. It enters only as error arms: a range at a compacted
  revision fails (a failed read, `errR`, constrains nothing); a watch's compacted end is an Error event, dropped
  by `Model`. The proof obligation is the provenance (§2 K8-5): `StoreOut.Compacted → PastRead in ∨ PinnedRead in`.
- **`KHistI`'s one change per revision** is false of the shared KV in general (it holds of this deployment's
  writers, but no share states it). Weaken it to `/registry/` keys only (what `oneKeyRevs` already says): the
  watch proofs read only prefix events.
- **The linearization ghost** is lintest's, over the semantic model with foreign steps: `kSpecF g0` (`kSpec g0`
  plus `foreignL` as a silent step; K4's `SReach`/`SRun`). linkv's `PendSpec` (`lib/txnwork/PendModel.lean`) has no
  extra silent step: either add one (`silent : St → St → Prop`, default `False`; touches every `PSilent` case split
  in txnwork's users) or define `pMF` beside it in `k8s/dist` with its own `run`/`IsLinearization` lemmas.
  Decide in K8-3's first hour. Its output: `IsLinearization (pMF (kSpecF g0)) (histOf lops) ord` ⇒ `SRun g0 ⟨g0,[]⟩ xs c'`
  in `ord`, what K9's `searchRun_accepts` takes.
- **Several API servers** (`StoreNode` per machine, `NewStoreOnly` each): one `StoreCfg` per store, differing
  in `kc`/`cl`/`mt`/`lt`, all sharing `γh`, `pfx`, `S`. `kInv` reads only those (`kvWf c`, `shistOwn c`,
  `cachedObjOk c`), so `kInvD` is stated over the shared fields (`kInv_same`-style law), one invariant for all.
- **Across machines**: `kInvD`, the share and the lintest half live at the global GS (as `kvPfxShare`,
  `Gg := hG.goose_globalGS`); the linearization update crosses `remote.Do` as kvremote's slot update
  (`kvremote/Node.lean`, `opMaybe_svcOp`). `Record`/the cache are on the orchestrator: `ansOk`/`cachedObjOk` facts
  are persistent and must ride in `Serve`'s post (K10 carries them over the codec).

## 2. Steps, in order

| # | What | Lean targets | Size | Depends | Statement? |
|---|---|---|---|---|---|
| K8-1 | **Foreign erasure** (pure): a run of the semantic model whose history shows no foreign revision is a run of `kSpec`; and the shared seed is `realCheck`'s | `noForeign_erase : SRun g0 c0 xs c' → NoForeignOk g0.st.rv xs m → FailureFreeL xs → ∃ c'', PRun (kSpec g0) … xs c''` (foreign steps after the last write move past every read: K4's `HRel` renaming, `SharedRename.lean`); `runOk_seedShared : 1<r1<r2<2^63 → RunOk (seedSharedL r1 r2)` (`RealB4.RunOk`: `HistSorted`, `HistGood` of the padded history) | 1 | K4 (lean), K9's `NoForeignDefs`/`SeedSharedDefs` (branch `k8s-dist-k9`) | none: now |
| K8-2 | **The share with the prefix's history** | `KVPfxDist`: the ghost variable at `(pfxView p σ, pfxChs p σ)` (or a second one), `kvPfx_au1P`/`kvPfx_readAuP` (the callback also gets "no `p` change after the owner's last"), `pfxLocal_txn`/`pfxLocal_delKey` (the store's compare-put/compare-delete/else-get Txn under `p` is local); N9a/F5 laws kept as corollaries | 0.5-1 | none | none: now |
| K8-3 | **`kInvD` and its laws** | `StoreInv.lean`: `kSpecF`/`pMF` (or the PendSpec field), `kInvD`, `KOkD` (with `KHistI` prefix-only), `kOkD_{ok,list,errW,errR,obs,pend,same}` (the in-process ones over the caught-up state), **`kOkD_foreign`** (catch-up: `histAuth_catchup`, `revOwn_catchup`, ghost run's foreign steps), `kInvD_same` (several stores) | 2 | K8-2 | none: now |
| K8-4 | **The updates the store fires** | the driver-side AUs (`applySpec`'s `k8sAu1`, reads, the `getCall`/`rwCall` call invariants) built from `kvPfx_au1P`/`readAuP` instead of `etcdKV`; the `K8sEtcd.Laws` (K5) are instance-agnostic (`[∧list] γ ∈ K.kvs`), so this is against K5's abstract laws | 1 | K8-3, K5 | none for the AUs; the writes' `unkErr` needs `kvErr` of `Txn_Commit_dist` (GAP-2) end to end |
| K8-5 | **Compacted provenance** (GAP-1's half) | library: `rangeErrSound`'s compacted conjunct (packet §2.4 item 1, in-process, proved: `client/v3/kubernetes/Defs.lean:315`, `Client__{Get,List}`); `listErrF`/`store__GetList`'s error arm: `IsResourceExpired e →` the etcd range was at `withRev > 0`; `store__{Get,Create,Delete,GuaranteedUpdate}`: never Expired; driver: `withRev > 0 → PastRead in ∨ PinnedRead in` (`listOptions`, `pastRead`), so `compacted(raw) → PastRead ∨ PinnedRead` (`storecodec.go:42`; watches are `PinnedRead`) | 1.5-2 (heavy: k8s cone) | K6 §2.4 item 1 (D2) | in-process half now; the dist half needs **D1** (`K.live := True`), **D2**, `KV_GetE_dist` |
| K8-6 | **Watches over the shared KV** | a dist `clientWatchOk` over `Watch_dist` (foreign events filtered out by the `/registry/objs/` range, bookmarks/progress at foreign revisions, a compacted stream as an Error event), `kOkD_obs` | 1-1.5 | K8-3; `Watch_dist`'s compacted arm | if `Watch_dist` lacks a compacted arm: a K6-like axiom change (new doubt) |
| K8-7 | **`Serve` on an API server** | `Serve.spec` (dist): `{isStore c_a ∗ kInvD ∗ slot update} Serve(s, in) {out. Φ out ∗ ansOk ∗ ⌜compacted(raw) → PastRead ∨ PinnedRead⌝}`; `NewStoreOnly`'s spec (`etcd3.New` without seeds) | 1 | K8-4..6 | via K8-5 |
| K8-8 | **The check's argument** (second half superseded: Kubernetes' checker dropped from `RunStore`, the user, 2026-11-29; kept as `realCheck_of_shared`, K12a-8, which was false of the dist wire and deleted 2026-11-30 with `storeLin_real` and `NoForeignErase.lean`: ledger "2026-11-30 · D3") | `storeCheck_ok`: lintest's `RunLin2` post (model `AcceptAll`, ghost `pMF`) ⇒ `SRun` ⇒ `searchRun_accepts` ⇒ `CheckShared` not `Illegal`; and `FailureFree ∧ ¬compacted ∧ RawOK ∧ NoForeign` ⇒ K8-1 ⇒ `realCheck.spec`'s premises ⇒ not `Illegal`; `SeedShared`'s `cli.Put` half (`wp_cliPut` of `KVCallsDist.lean` at the `/registry/` share: the two seed puts are owner updates) | 1 | K8-1, K8-3, K9 | none |

**Total: 9-10.5 sessions** (the plan's 4-8 left out K8-2, K8-6 and the library half of K8-5). K8-7 may move to K10.

## 3. Risks, ranked

1. **Compacted provenance is false somewhere in Kubernetes' store** (K8-5). The panic needs: no `ResourceExpired`
   on a Get, a write, or a List read at revision 0. Where it could break: `GuaranteedUpdate`/`Delete` with a cached
   object (`UseCached`) retrying through a path that reads at the object's revision; `GetList`'s legacy
   `rv > 0, Limit > 0` case on a non-recursive key; etcd answering `ErrCompacted` to a range at revision 0 while a
   compaction is applied (`kvstore_txn.go:78-83` says never). **Go test** (`examples/k8s/etcd3`, embedded etcd,
   `TestCompactedProvenance`): a goroutine compacts at the current revision every millisecond while the store
   runs `Gen`'s operations of every kind; assert `compacted(raw)` only when `PastRead(in) || PinnedRead(in)`, and
   count both arms (non-vacuity). One hour.
2. **Foreign revisions change an answer beyond its revisions** (K8-1/K8-3, K4's semantic model). `foreignL` keeps
   the items: true only if no foreign write touches `/registry/` and the store's answers depend on foreign revisions
   only through revision numbers. Where it could break: a watch's progress-notify bookmark or `syncPaginated` at
   a foreign revision; a paged List's continue token or `remainingItemCount`; NoForeign passing while a foreign
   revision was in fact consumed (a Get after it shows only object revisions). **Go test** (`TestForeignHeavy`):
   the in-process driver (one store) with a writer putting `/k8sdist-compactor/w` at 10x the store's rate, no
   compaction: `CheckShared` must be `Ok` in every mode it reaches, and on the histories where `NoForeign` holds
   `RealCheck` must be `Ok` (with K8-1 that is a theorem; the test checks the premise is satisfiable).
3. **`RunOk` of the shifted, padded seed** (K8-1). `realCheck`'s B2/B4 proofs take `RunOk g0`, proved today for
   seeds at 2 and 3; `seedSharedL r1 r2` repeats stores across foreign revisions (`padL`), which `HistGood`/
   `HistSorted` may forbid. **Go test** (`TestRealCheckShifted`): `SeededAt(5, 9)` and `SeededAt(2, 3)` on the same
   no-foreign history renumbered: `RealCheck` must agree. Minutes. If it fails, K8-8 needs a renumbering lemma.
4. **The share cannot see foreign steps** (K8-2/K8-3): `histAuth` and `revOwn` must be complete at every revision,
   and catching up needs per-revision `KvNext` from `σ.changes`; a `/registry/` put-then-delete by "someone else"
   is excluded only with K8-2's history in the ghost variable. Lean-only; settle by writing `kOkD_foreign`'s
   statement first.
5. **`PendSpec` has no foreign step** (K8-3): a field in txnwork rebuilds every linkv user; a copy in `k8s/dist`
   duplicates `run`/`IsLinearization` lemmas. Lean-only.
6. **Statement doubts**: D1 (`K.live := True`) and D2 (`crev ≤ cur` for the compacted half) block K8-5's dist half;
   GAP-2 (`Txn_Commit_dist` `kvErr`) blocks the writes' error arm end to end. If D2 fails, the compacted-at-no-old-
   revision panic is unprovable and the Go check must accept more (a Go change, G-new).
7. **Several stores, one ghost history**: per-store state (lease manager, versioner) is not in `kInv` today; a Go
   test already exists in effect (`TestDist` with `Apiservers ≥ 2`); add `Apiservers = clients` to one `-short` run.

## 4. What can start now on fk-lean2, without the statement approved

In order, each a session's checkpoint; base `k8s-dist-k9/2026-11-28` (for `NoForeignDefs`, `SeedSharedDefs`)
until K9 lands, then `lean`. Builds under `systemd-run --scope -p MemoryMax=56G`, targeted (`etc/importers.py --leaves`).
1. **The three Go tests** (§3 risks 1-3), before any Lean: `TestCompactedProvenance`, `TestForeignHeavy`,
   `TestRealCheckShifted` in `examples/k8s/etcd3` (no translated function changes; test files only).
2. **K8-1** (pure, light build: the `Shared*` cone): `noForeign_erase`, `runOk_seedShared`, in
   `Proof/.../k8s/dist/NoForeignErase.lean` (defs tier; no `Link` root yet).
3. **K8-2** (`KVPfxDist.lean`, etcd dist cone, moderate): the prefix history and `pfxLocal_txn`; check
   putget/durable/compact still build (`KVWorkLinked`, `CompactLinked`).
4. **K8-3's design decision** (PendSpec field vs `pMF`) and `kOkD_foreign`'s statement, then the invariant.
5. **K8-5's in-process half** (packet §2.4 items 1-2): settles D2 for the coordinator; heavy (k8s cone): one
   rebuild at the end, not per edit.

Not now: K8-5's dist half, K8-7 end to end, the `Txn` error arm (wait for D1-D3 and GAP-2's rule-#8 approval).

## Handoff K8-1 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`: `k8s-dist-k9/2026-11-28` (@ `d0a5e7e1d2`) merged in; the three risk tests of §3
in `examples/k8s/dist/risk_test.go` (test file only; each run a child process with fresh one-member etcds,
`go1.27.3`). All passed, no failure:

- **`TestCompactedProvenance`** (risk 1): 100 runs, 110 s; 168,000 operations (4 clients × 400, 2 watchers × 40),
  8,230 compactions at the current revision (about one per ms of run). 4,871 compacted answers: 4,823 under
  `PastRead`, 48 under `PinnedRead` only, **0 at no old revision**. By kind: list 4,822, watch 49 (no Get or
  write ever answered compacted). Risk 1 not observed.
- **`TestForeignHeavy`** (risk 2): 120 runs, 140 s, cycling modes `throughout` / `tail` (foreign writer from the
  last unary answer on) / `none` (no foreign writer), 40 each; 50,400 store operations, 260,141 foreign
  revisions (≈10 per store operation in the foreign modes). `CheckShared` Ok in all 120 (lazy model).
  `NoForeign` held in 8 `tail` and 4 `none` runs, never in `throughout`; `RealCheck` Ok in all 12. Note:
  `NoForeign` is false in most runs even with no foreign writer (Gen's MinRVs above the last write's
  revision are anchors above `M`), so the RealCheck arm of the dist driver runs rarely.
- **`TestRealCheckShifted`** (risk 3): 10 runs, 329 s; one sequential input sequence (3 clients × 120 + a watch
  every 10) on a cluster seeded at 2, 3 and, renumbered (2→5, 3→9, r≥4 → r+6), on one seeded at 5, 9 (foreign
  revisions 2-4, 6-8, the seeds' bytes copied). Unary answers identical up to the renumbering in all runs;
  `RealCheck` Ok/Ok (seeds 2,3 / 5,9) in all; crossed (history with the other seeds) Illegal/Illegal (non-vacuity);
  `CheckShared(SeededAt(5,9))` Ok. Note: Go's `realCheck` reads only the seeded store `st0`, not the padded
  history; the padding matters only to the Lean `RunOk`.

K8-1's Lean not started on the branch (coordinator, at the context limit). A draft of `runOk_seedShared`
(`seedAt`, `seedSharedL_hist`, `histN_seedShared`, `seedAt_ok`, `seedAt_change`; never checked) is at
`/shared/tmp/k8-1-NoForeignErase.draft.lean`, meant for `Proof/.../k8s/dist/NoForeignErase.lean`.
`noForeign_erase` not drafted: `PRun`/`FailureFreeL` do not exist; its conclusion should be what
`realCheck_pure` takes (`IsLinearization (linkv.pM (kSpec g0) decOp) (histOf lops) (List.range lops.length)`),
probably via a `linkv.PStep` run along the order; the collapse of trailing foreign steps is `SharedRename`'s
renaming (`CutW`, `mstepL_ren`).

## Handoff K8-2 (2026-11-28)

**Why `NoForeign` rarely holds (Go).** Instrumented `TestForeignHeavy` in mode `none` (a temporary diagnostic,
not committed: per run, `M`, the missing revisions in `(floor, M]`, and every revision an input or output names
above `M` with its source field, kind and error), 8 runs: `NoForeign` false in all 8, `CheckShared` Ok, 0 foreign
revisions. In every run the successful writes' revisions are exactly `4..M` (no gap: floor 3, `M` 82-107,
`M - 3` distinct write revisions), and the **only** revisions above `M` are **inputs' `MinRV` of Gets (kind 3) and
Lists (kind 4) answered `ETooLarge`**, 1-5 per run (e.g. `M = 93`: two Lists at MinRV 103; `M = 82`: Lists at
162, a Get at 129; `M = 97`: a List at 238). They are Gen's own draws: `minRV`'s last branch (`m ≥ 98`,
`etcd3/k8setcd3.go`) asks for the cached object's revision **plus** `d`, a future revision, to exercise
`TooLargeResourceVersion`. No compactor, seed, lease or other API server writes in this test (`riskFH` only; in
the dist store workload every API server's writes are in the history, the compactor is another workload).

So it is **by `NoForeign`'s documented definition** ("no revision any input or output names is above `M`"), not
a driver bug, but the definition is **stricter than its purpose**: a `TooLarge` answer to `MinRV > M` shows no
foreign revision. Erasure stays sound without that anchor: answered `TooLarge` at the shared run's revision `s`
means `MinRV > s`, and the erased run's revision is `min(s, M) ≤ s`, so `mgetL`/`mlistL` answer `tooLargeL`
there too (their first test, `uint.nat st.rv < uint.nat req`); and Kubernetes' checker already meets such
inputs in the in-process driver. **Proposed fix (statement-level, coordinator; program not changed):** in
`NoForeign`'s anchor test, leave out the input `MinRV` of an operation answered `ETooLarge` (e.g. a
`HistoryRevs` variant, or `NoForeign` computing its own maximum over the other anchors); the Lean side is
`NoForeignOk`'s `AnchorsOk` with `OpAnchors`' MinRV clause conditioned on the answer not being `tooLargeL`
(`Seeded__NoForeign`'s spec and proof follow). With it, `none` runs should give `NoForeign` true in all runs
(as all 8 had no other anchor above `M`), so D4's `RealCheck` arm runs whenever no foreign writer interleaves.

**Lean.** `Proof/.../k8s/dist/NoForeignErase.lean` (new, builds): K8-1's draft repaired —
`runOk_seedShared (r1 r2) : 1 < r1 → r1 < r2 → r2 < 2^63 → RunOk (seedSharedL r1 r2)` proved (with `seedAt`,
`range'_seedShared`, `seedSharedL_hist`, `histN_seedShared`, `seedAt_ok`, `seedAt_rv`, `seedAt_change`).
**`noForeign_erase` not proved** (budget). Done: `PRun g0 c xs c'` (`SRun` without the `foreign` silent
step: `linkv.PReach` then `PStep`) and `pRun_run` (a `PRun` is a run of `pSeq (kSpec g0)` on
`(x, ansOf y)`, from any closed model state holding its start). Plan, from reading `SharedSem`/`KList`/`KModel`:
1. Left of this step: through `decOp` (`boxIn`/`boxOut`, `plainOut`) to `run (pM (kSpec g0) decOp) init
   (vals (histOf lops) ord)`; the real-time half of `IsLinearization` comes unchanged from the shared
   linearization (same `ord`).
2. `FailureFreeL xs`: no `EOther` answer and no failed watch (Go's `failureFree`); then no `errW` step, so no
   pending write (`PSilent` never fires).
3. Before the last write, no foreign step: each successful bumping write answers `RV` = its new revision
   (`mcreateL`/`mdeleteL`/`mupdateL`, `mstepL_rv`), revisions only grow, so a foreign revision in `(f, M]` is
   one no write answers, against `NoForeignOk`'s first half (counting: `count_cover`).
4. After it, the foreign steps commute past every later operation (reads, no-op updates, watches): their
   answers at `foreignL^k c` equal those at `c` when every anchor is `≤ M = c.rv` (`mgetL`/`mlistL`: TooLarge
   test, `ListRV`, `histAtL` below `M` unchanged by appending; `watchOkL`: no event from a foreign revision,
   bookmarks are anchors). This is the bulk: a per-kind lemma, `mstepL_ren`'s read counterpart.
`realCheck_pure` also takes `GOks` and `hn`; `IsLinearization` there is with `List.range lops.length`, so the
dist linearization ghost must order `lops` as the in-process one does (K8-3's `pMF` decision).

Build of record: `lake build Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NoForeignErase` at `5349a789f5`,
5270 jobs, OK, on **fk-lean1** (worktree `wt/k8s-dist-k8/2026-11-28`, seeded from `lean-warm`): fk-lean2 has
46 GB free, below `remote-check.sh`'s 65 GB to seed a worktree. The edit loop ran in fk-lean2's K9 worktree
(`rcheck8.sh`: my file copied there, the imports identical; the copy removed after).

## Handoff K8-3 (2026-11-28)

**G15 done** (`d7f986f03b`; recorded in `notes/k8s-dist-k9.md` beside G11-G14). Go: `HistoryRevs` records an
input's `MinRV` only when `in.Kind == KWatch || out.Err != ETooLarge` (`export.go`; `NoForeign`'s doc says so).
Lean: `OpAnchors`' first clause is `(x.Kind' = W64 5 ∨ y.Err' ≠ W64 6) → ∀ r, parseRVD x.MinRV' = some r →
uint.nat r ∈ A` (`SharedSearch.lean`); re-proved `HistoryRevs` (`MinOk`, the new nested `if`),
`SharedComplete` (list case under `Err = 0`), `SharedWatch` (`Or.inl hk`), `SharedModelDefs` (`targetL_lt`,
`sharedBounded_stepIdxOk`), both `opAnchors_mono`. No statement, axiom, premise or sorry changed (the
definition `OpAnchors` is weaker, so `FullComplete`'s premise `AnchorsOk` is weaker: K4 proves more).

**Go tests (go1.27.1)**: `go vet` clean; etcd3 package tests ok (330 s), dist package tests ok;
`TestForeignHeavy -count=24`: mode `none` **8/8 `NoForeign` true, `RealCheck` Ok** (was 0/8 for K8-2, 4/40
for K8-1), `tail` 8/8 true/Ok, `throughout` 0/8 (expected), `CheckShared` Ok in all 24; `-short TestDist` with
`DIST_DUMP` (95 operations), on it `TestReplayHistory` Ok and `TestCrossCheckWatches` pass.
`etc/goose.py --project k8s-apiserver` then `--check`: up to date.

**Build of record**: at `d7f986f03b`, on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`), `lake build` of the leaves of
the changed modules (`k8s.all.TopLevelRobustness`, `k8s.compactor.Results`, `k8s.dist.NoForeignErase`,
`k8s.etcd3.Results`, `k8s.etcd3.SharedAccept`, `k8s_io.apiserver.pkg.storage.etcd3.Results`): 12710 jobs, OK.

**`noForeign_erase`: not proved, nothing new committed.** Unchecked draft lemmas (step 2: `FailureFreeL` =
`∀ p ∈ xs, okOut p.1 p.2`, `pStep_pend_nil`, `pSilent_nil`, `repeat_foreignL_succ`, `sReach_nil` (from no
pending write, silent steps are `Nat.repeat foreignL k`); step 4's bound `targetL_le_anchors` (with
`OpAnchors (range (m+1))`, the target is `≤ m`, so `skipToL` is the identity at `e.rv = m`)) at
`/shared/tmp/k8-3/NoForeignErase.unchecked.lean` (adds `import ...dist.SharedComplete`). Suggested route
for the main proof: reuse K4's `CRel.op`/`CRel.ok` with `A = range (m+1)`, search side = the erased run (no
pending: `SettleL` is `refl`; skip identity by `targetL_le_anchors` or `kstepL_target`), then `stepL_sound`
for `PStep`; invariant `e.rv = g.rv ∨ e.rv = m`. The open point is step 3 (no foreign step below `m`): a
no-op update's answer `RV` counts in `nfWriteRV`, so the cover argument needs "every item's revision is a
bumping write's" (HRel's `stored`/`ρ`), not just revision monotonicity.

## Handoff K8-4 (2026-11-28)

**`noForeign_erase` proved** (`Proof/.../k8s/dist/NoForeignErase.lean`, no `sorry`, no axiom):

```
theorem noForeign_erase (h0 : HSt) (xs) (c' : GCfg) (m : w64)
    (hlen : h0.hist.length = uint.nat h0.st.rv) (hlast : h0.hist.getLast? = some h0.st)
    (hseed : ∀ g ∈ h0.hist, ∀ it ∈ g.items, uint.nat it.obj'.ResourceVersion' ≤ uint.nat h0.st.rv)
    (hnf : NoForeignOk h0.st.rv xs m) (hff : FailureFreeL xs) (hr : SRun h0 ⟨h0, []⟩ xs c') :
    ∃ c'', PRun h0 ⟨h0, []⟩ xs c''
```

The statement had not been written before (only §2's sketch); its three seed premises `hlen`/`hlast`/`hseed`
are `FullComplete`'s (K4's `HRel.init`, needed to reuse `CRel`), true of the seeded store and already
discharged wherever K8-8 calls `fullComplete` on the same `h0`. Nothing else beyond the sketch.

- K8-3's draft lemmas checked (`pStep_pend_nil`, `pSilent_nil`, `sReach_nil`, `targetL_le_anchors`; the last
  needs `1 ≤ m`: a watch-list with `SendInit = 2` has target at least 1). `FailureFreeL` uses
  `k8s_correctness.okOut` (imports `etcd3.RealMS`, `etcd3.NoForeignDefs`; both defs tier).
- **Step 3** (`sRun_jr`): `JR r st` = "`r ≤ st.rv` and no item carries `r`" is kept by every silent and
  operation step, and no successful write answers `r` (`mstepL_items`, `mstepL_bump`: an advancing step is a
  successful write answering the new revision; `mstepL_keep`: a successful non-advancing write, the no-op
  update, answers an item's revision). A foreign step from `rv` makes `JR (rv+1)` hold, so `NoForeignOk`'s cover
  (`CovL`) rules out a foreign step while the store is below `m`. No statement change was needed.
- **Main** (`erase_go`, induction on `SRun`): invariant `CRel A n0 e g`, `e.pend = []`, and either
  `e = g` below `m` with `CovL` of the rest, or `e.rv = m`. Each step: `CRel.op`, `settleL_nil` (no pending:
  settle is `refl`), target `≤ e.rv` (`pStep_target` from the cluster's step, or `targetL_le_anchors` at `m`),
  `skipToL_le`, `stepL_sound`; at `m` no write advances (it would answer `m+1 > m`, against `NoForeignOk`).
  `M = max m h0.rv` handles `m < h0.rv`.

**Build of record**: `lake build ...k8s.dist.NoForeignErase` at `d07756f54b` on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`): 5289 jobs, OK.

**Left for K8**: K8-8 wires `noForeign_erase` + `pRun_run` into `realCheck_pure` (step 1 of Handoff K8-2:
`decOp`, the same `ord`); the `pMF` decision (K8-3 §1) is still open.

## Handoff K8-5 (2026-11-28)

**`pMF` decided (routine, no statement change): a separate model in `k8s/dist`, not a `PendSpec` field.** A
field (a silent step in `PSilent`) changes `linkv.PSilent`/`pM`, which `Spec/.../k8s/etcd3/realCheck.lean`
(`IsLinearization (linkv.pM (kSpec g0) decOp)`) and the other txnwork/linkv specs are written in (25 files):
a spec-vocabulary change and a rebuild of every linkv user. `k8s/dist/SharedSem.lean` already has the
semantic model with foreign steps (`SSilent` = `kSpec`'s `PSilent` or `foreignL`, `SReach`, `SRun`), so `pMF`
is `pSeq`'s construction over `SReach`/`PStep` (sets of `GCfg`), with its `run`/`IsLinearization` lemmas beside it.

**Step "K8-2": `Proof/.../etcd/dist/KVPfxHist.lean`, new, additive** (`KVPfxDist` untouched: its 42 importers,
putget/durable/compact, do not rebuild). The ghost variable holds `pfxVH p σ = (pfxView p σ, pfxChs p σ)`
(`pfxChs` = `chsFrom p σ.compacted σ.changes`: the revisions with a change under `p`, with those changes).
`kvPfxInvP`/`kvPfxHP`/`kvPfxP_au1H`/`kvPfxP_readAuH`/`kvPfxP_alloc`/`kvPfxP_seen` are `KVPfxDist`'s at `pfxVH`;
`kvPfxP_au1H` also takes a lower bound `l0` of the changes (its step gets `l0 <+: σ.changes`, as readAuH's).
Pure: `pfxVH_local` (another owner's update keeps `pfxVH p`), `pfxVH_init`, **`pfxChs_same`/`pfxChs_same_ext`**
(equal `pfxChs`, changes extended ⇒ no change under `p` in between: closes the put-then-delete gap; the owner's
`W v` records `v = pfxVH p σl` with a lower bound of `σl.changes`). Built OK at `1ca71fabf4` (fk-lean1).
Then added (commit `pfxLocal_commit, ...`): `filter_applyChange(s)_other`, `pfxView_commit_other`, `commit_hist`,
`pfxLocal_commit` (an update committing changes under `p`, or nothing, is `PfxLocal p`), `pfxLocal_txn`,
`pfxLocal_deleteRange` (premise: every change of the op is under `p`; the store's Txn's key facts are left to
the caller). **That commit does NOT build** (stopped by the coordinator before fixing): line 199,
`Failed to infer type of binder σ` in `pfxLocal_commit`'s `have hoth : ∀ σ (cs ...` — `σ` is unused; drop it
from `hoth` (and from its two uses `hoth σ cs hcs ...`), then rebuild `...etcd.dist.KVPfxHist` on fk-lean1.

**Next**: fix line 199; the store's Txn premise of `pfxLocal_txn` (keys of `srvRunTxn`'s changes = its ops'
keys, compare-put/compare-delete/else-get under `/registry/`); then step "K8-3" (`pMF` as above, `kInvD` over
`kvPfxHP`, `kOkD_foreign` statement first).

## Handoff K8-6 (2026-11-28)

**Build fixed**: `KVPfxHist.lean:199` (`hoth`'s unused `σ` dropped); `...etcd.dist.KVPfxHist` builds (fk-lean1).

**`pfxLocal_txn`'s premise for the store** (`Proof/.../k8s/dist/PfxTxn.lean`, new): `srvOps_keys` (the server's run of a
model transaction's operations changes only their keys, puts and deletes), `pfxLocal_txnOf` (a `linkv.txnOf cs t e`
whose operations' keys are under `p` is `PfxLocal p`), `pfxLocal_delOp`, and the store's two Txns:
`pfxLocal_putTxn`/`pfxLocal_delTxn` (`opOf lk le (k8s.putTxn k v rev g)`/`(k8s.delTxn k rev g)`, `p <+: k`).

**`pMF`** (`Proof/.../k8s/dist/SharedPend.lean`, new, no sorry): `fpost` (silent `SReach`, a non-wrapping `PStep`,
`SReach`), `fInit h0` (= `SReach h0 ⟨h0, []⟩`, closed), `pSeqF`/`pMF h0 dec` (same state type `linkv.PSet HSt Input`,
so `k8setcd3S`'s `rep`/`ioOk` carry over), `pMF_step`, `pSeqF_step_of` (the owner's step), `pSeqF_step_some`, `FClosed`
(+ `fInit_closed`, `fpost_closed`, `pSeqF_step_closed`, `FClosed.foreign`, `FClosed.pend`), `SRun.reach_pre`,
`pSeqF_run`, `pSeqF_run_nonempty`, and **`pMF_run`**: `List.Forall₂ (fun a p => dec a = some (p.1, ansOf p.2)) l xs →
run (pMF h0 dec) (pMF h0 dec).init l = some S' → ∃ c', SRun h0 ⟨h0, []⟩ xs c'` (K8-8's input to `searchRun_accepts`).

**`kInvD` started** (`Proof/.../k8s/dist/StoreInv.lean`, new, definitions only): `regP = "/registry/"`; `keysOkP`/
`valsOkP` (the workload's keys/values only under `regP`), `OneChangeP`/`KHistID`/`revOwnD` (one change per revision
under `regP` only), `KOkD` (`KOk`'s fields, `closed : FClosed g0 S`, `keys`/`vals` prefix-only), `kInvDW γ c g0 σ₀ σl`
(`kInvBody` without `etcdKV`: lintest ghost over `pMF g0 decOp` from `fInit g0`, `revOwnD`, `shistOwn`, `KVExt σ₀ σl`,
`KOkD`), `kInvDBody` (`∃ σl, ghostVar γs ½ (pfxVH regP σl) ∗ kInvDW … σl`), `kInvD` (`inv (kvClientN .@ "k8s")`).

**`kOkD_foreign`'s statement** (in Lean as `kOkD_foreign.law c g0`, an `abbrev`, to be proved as `kOkD_foreign`):
```
∀ S σl σ M nx m, CfgD c → KOkD c g0 S σl M nx →
  σ.compacted = σl.compacted → σ.base = σl.base → σ.changes = σl.changes ++ m →
  (∀ cs ∈ m, ∀ ch ∈ cs, ¬ regP <+: ch.key) →          -- pfxChs_same_ext of equal pfxVH regP
  kvWf c σ → kvWfHist c σ → σ.rev + 1 < 2 ^ 63 →
  KOkD c g0 S σ M nx
```
Proved toward it (`StoreInv.lean`, pure): `runFrom_append'`, `filter_runFrom_other`, `at_ext_below` (states at or
below `σl.rev` are `σl`'s), `at_ext_foreign` (above it, `σ`'s states equal `σl.kvs` under any prefix the new
revisions do not touch), `regAll_foreign`, **`keysOkP_foreign`, `valsOkP_foreign`** (the `keys`/`vals` fields).
Proof plan for the rest: iterate `FClosed.foreign` `m.length` times from `H.cfg`'s `cf` (NoWrap from `KRelH`'s `σl.rev < 2^63` and the
bound); `KRelH` at each new revision `r` from `filter_applyChanges_other` (changes not under `regP` keep the view under
`kpfxD = "/registry/objs"`, a longer prefix) and `KRelS`'s `absK` reading only keys under `kpfxD`; `keysOkP`/`valsOkP` at
the new revisions: their states agree with `σl.store` under `regP`. Open: `kvWf`/`kvWfHist` of `σ` are premises — the
caller must get them from the share (foreign keys' mod revisions; a structural lemma `kvWfHist` of every `KVExt`
state of a well-formed base, or a field of `kvPfxInvP`).

**Next**: prove `kOkD_foreign`; then `kOkD_{ok,list,errW,errR,obs,pend,same}` (port `kOk_*` to `KOkD`: `keysOk_step`/
`valsOk_step`/`absVals` prefix-only), then `kInvD`'s laws over `kvPfxP_au1H`/`kvPfxP_readAuH` (each firing: catch up
with `kOkD_foreign`, then the in-process step at `σ`).

## Handoff K8-7 (2026-11-28)

All in `Proof/.../k8s/dist/StoreInv.lean`, no `sorry`, no statement/axiom/trusted change.

**`kOkD_foreign` proved.** Decision on its `kvWf`/`kvWfHist` premises: **neither a field of `kvPfxInvP` nor a
server-history lemma; derived structurally** and dropped from `kOkD_foreign.law` (now `… → (no regP change in m)
→ σ.rev + 1 < 2^63 → KOkD c g0 S σ M nx`). `kvWfHist_foreign1`: a foreign revision keeps `kvWfHist` (keys under
`c.pfx = kpfxD` extend `regP`, so their key-values are the last revision's, `at_ext_foreign`; mod revisions are
the old ones or the new revision's, `txn.mem_applyChanges_modRev`); `kvWf_of_hist`: `kvWf` = sortedness
(`KVStore.kvs_sorted`) + `kvWfHist` at the current revision + the bound. `KRelH`: `krelS_foreign` (`KRelS` reads
only keys under `regP`: `absK_mkeyL`, `findKey_filter_of`), `krelH_foreign1` (one `foreignL` step), iterated in
`kOkD_foreign_aux` (reverse induction on `m`, `FClosed.foreign`, `nowrap_of_krelH`). The caller still owes
`σ.rev + 1 < 2^63` (from `kvRoom`?, see below).

**`kOk_*` ported**: `kOkD_{init,ok,list,errW,errR,obs,pend,same}` over `pSeqF g0` (`pSeqF_step_of` with
`.refl` and the `linkv.PStep` constructor; `FClosed.pend … (.apply …)` for the late effect), with
`keysOkP_step`/`valsOkP_step`/`absValsP` (prefix-only). `cfg_step` reused unchanged.

**Catch-up of the ghost state** (toward `kInvD`'s laws): `revOwnD_catchup` (+ `khistID_foreign`),
`shistOwn_catchup` (+ `histAuth_step`: `History.histAuth_next` with only the revision and the new mod revisions,
a copy to move to `History.lean`, whose `histAuth_next` becomes its corollary; `chgOf_foreign_pfx`;
`shistOwn_foreign1`). Both need `m ≠ []`.

**Open (for the next session; decide before the Iris laws):**
1. **The prefix fact.** The catch-up needs `σl.changes <+: σ.changes` (for `pfxChs_same_ext`); `kvPfxP_au1H`'s
   callback only gives `l0 <+: σ.changes` for an `l0` fixed *outside* the invariant, while `σl` is existential
   inside `kInvDBody`. Proposal: `kInvDW` keeps `monoListLbOwn γh σl.changes`, and `kvPfxP_au1H`/`readAuH`'s
   callback gets `∀ l, monoListLbOwn γh l -∗ ⌜l <+: σ.changes⌝` (their proofs hold the auth there). A statement
   change of two proved (untrusted) lemmas in `etcd/dist/KVPfxHist.lean`: coordinator's call.
2. **Leases-only foreign changes (`m = []`, `σ ≠ σl`)**: a lease grant moves no revision, so `σ` may differ
   from `σl` in `leases` only; `revOwnD`'s `ghostMapElem γ.r σl.rev □ σl` then cannot become `σ`. Options:
   `revOwnD`/`RevOk` over states up to `leases` (normalize `leases := []` in the map), or the store's laws
   only use the revisions' `at`, which ignore `leases`. `KOkD`/`kOkD_foreign` already handle `m = []`.
3. The bound `σ.rev + 1 < 2^63` inside the callback (au1H gives `kvRoom σ` only after).

**Next**: settle 1-3; then `kInvDW_catchup : kInvDW γ c g0 σ₀ σl ∗ ⌜KVExt σ₀ σ ∧ pfxVH regP σ = pfxVH regP σl
∧ …⌝ ⊢ |==> kInvDW γ c g0 σ₀ σ` (the lintest ghost and `M` unchanged, `kOkD_foreign`, the two catch-ups), and the
firings over `kvPfxP_au1H`/`readAuH` (`InvSteps.lean`'s `create_au`/`rw_au`/`pend_au1`/… with the catch-up first).

## Handoff K8-8 (2026-11-28)

**Coordinator decisions on K8-7's open points** (etcd-grove-03), and what came of them:
1. **`σl.changes <+: σ.changes` in the callback: yes** (strengthen `kvPfxP_au1H`/`readAuH`, our own lemmas).
   *Done.* A wand `∀ l, monoListLbOwn γh l -∗ ⌜l <+: σ.changes⌝` cannot be handed over while the invariant keeps
   the authority, so the step now **holds the share's history authority over the firing**: `kvPfxP_au1H`'s callback
   takes `monoListAuthOwn γh 1 σ.changes` and gives back `monoListAuthOwn γh 1 (f σ).changes` (it takes the
   update's `monoListAuthOwn_update` itself; it no longer gets the lower bound of `f σ`, `monoListLbOwn_get` of the
   returned authority gives it); `readAuH`'s takes and gives back `monoListAuthOwn γh 1 σ.changes`. No `_dist` axiom
   or trusted text touched; nothing else called them. The store's `W` is now `kInvDV` (below), which keeps
   `monoListLbOwn γsh σl.changes`; `mono_list_auth_lb_valid` gives the prefix fact (`kInvDV_catchup`).
2. **A foreign lease grant: invisible to the prefix. Proved**, in the form "the store's half stays at `σl`":
   `SameL σc σ` (equal `compacted`/`base`/`changes`: a state up to its `leases`); `sameL_of_rev` (no new revision
   ⇒ `SameL`), `pfxVH_sameL`, `SameL.kvs_rev`, `abs_sameL` (`c.abs` reads `kvs`/`rev` only), `kvNext_sameL` (a
   moving step from `σ` is one from `σc`). The one thing that reads leases is `revOwnD`'s map (`ghostMapElem γ.r
   σl.rev □ σl`, `RevOk`'s `Mr !! rev = some σl`): its entry cannot become `σ`, so the catch-up does **not** move the
   half to `σ` there; it stays at `σl`, and every later use goes through `SameL` (the store's next write is
   `KvNext σl (f σ)` by `kvNext_sameL`; a read gives `kInvDV (pfxVH regP σ)` back by `kInvDV_of_sameL`). `kInvD`
   reads no lease field otherwise (`KvExt`, `KvNext`, `kvWf`, `c.abs`, `KHistID`, `histAuth` don't).
3. **`RevBoundD σ := σ.rev + 1 < 2^63`**, a named premise of `kInvDW_catchup`/`kInvDV_catchup` only (K10: the
   client law from time receipts). Not assumed anywhere. *Open for the firings*: `σ` is bound inside the callback,
   so the firing laws need it per state; a pure `∀ σ, KVExt σ₀ σ → RevBoundD σ` would be false, so the law's
   premise must be Iris-level (e.g. `□ ∀ σ, monoListAuthOwn γsh 1 σ.changes -∗ ⌜RevBoundD σ⌝`, what K10's receipt
   law must then give). Coordinator's call before the firings are stated.

**`histAuth_step` stays in `StoreInv.lean`** (not moved to `History.lean`): `etc/importers.py --count` of
`History.lean` is 135 modules, 23214 lines. Move it when `History.lean` changes anyway.

**Proved** (`StoreInv.lean`, `KVPfxHist.lean`, no `sorry`, no statement/axiom/trusted change):
`kInvDV`, `kInvDBody` = `∃ v, ghostVar γs ½ v ∗ kInvDV … v` (exactly `kvPfxP_au1H`'s client-invariant shape,
`W := kInvDV γ c g0 γsh σ₀`; `kInvD`/`kInvDBody` take `γsh`, the share's history name);
`kInvDW_catchup : KVExt σ₀ σ → pfxVH regP σ = pfxVH regP σl → σl.changes <+: σ.changes → RevBoundD σ →
kInvDW … σl ⊢ |==> ∃ σc, ⌜SameL σc σ⌝ ∗ kInvDW … σc` (no new revision: `σc = σl`; otherwise `σ`, via
`kOkD_foreign`, `revOwnD_catchup`, `shistOwn_catchup`); `kInvDV_catchup` (the same inside a firing, from the
authority); `kInvDV_of_sameL`; `khistID_next`, `revOwnD_next`, `invD_next` (`inv_next` from `σc`: the store's
own step `KvNext σ σ'`, `σ' ≠ σ`, with `kvWf c σc` from `KOkD`). `StoreInv` now imports `etcd3.InvSteps` (defs).

**Next**: decide (3)'s per-state form; then the firings: `createD_au` etc. over `kvPfxP_au1H` at `f := kvOpStep op`
(the AU's post is `etcdKV γk (kvOpStep op σ) ∗ ⌜kvRoom σ⌝`; the step facts `KvNext`/`kvWf`/`c.abs` come from
`StepOk`/`kvNext_step` as in `k8sAu1_kvAu1`, `PfxLocal` from `PfxTxn.lean`): open `kInvDV` at `pfxVH regP σ`,
`kInvDV_catchup`, then (`kvOpStep op σ = σ`: keep `σc`, `kInvDV_of_sameL`; else `invD_next` + `kOkD_ok`/… on
`σc` + `linU_commit`), return the authority updated (`monoListAuthOwn_update`) and `kInvDV (pfxVH regP (f σ))`.

**Build of record**: `lake build ...k8s.dist.StoreInv ...k8s.dist.PfxTxn` (every importer of `KVPfxHist`) at
`f9acd4f0af` on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`): 5259 jobs, OK.

## Handoff K8-9 (2026-11-28)

**Coordinator decision on K8-8's point 3** (etcd-grove-03): the revision bound is an Iris premise of the firing
laws, `□ ∀ σ, monoListAuthOwn γsh 1 σ.changes -∗ ⌜RevBoundD σ⌝`, kept in exactly one place for K10 to target.
*Done*: `revBoundD_law γsh` (`StoreInv.lean`, beside `RevBoundD`), assumed nowhere yet. **A write's firing does not
need it**: `kvPfxP_au1H`'s step now learns the server's `kvRoom σ` (`σ.rev + 4 ≤ 2^63`, already in the AU's
post when the step runs), which gives `RevBoundD σ` and the `+2` room `kOkD_ok`/`invD_next` need. Only the read
firings (`kvPfxP_readAuH`: no `kvRoom`) will take `revBoundD_law`. Note: the law's wand consumes the authority;
keep it with `□ (P -∗ ⌜φ⌝) ∗ P ⊢ ⌜φ⌝ ∗ P` (derivable through `P ⊢ P ∧ P`).

**`kvPfxP_au1H` changed** (our proved lemma, no caller but ours; no top-level statement, axiom, trusted text or
`sorry` touched): its step is a fancy update at `kvPfxCbE := ((⊤ \ srvRaftN) \ kvN) \ kvClientN` (`kvPfxCbE_sub`:
inside the mask left after both client invariants are open), and learns `kvRoom σ`. Needed because the store's
step commits lintest's update (a fancy update), which a `==∗` step cannot.

**Proved** (`Proof/.../k8s/dist/StoreFire.lean`, new, no `sorry`):
- `drvED := drvE ∪ kvClientN`, `kStateD` (lintest's state over `pMF`, `kInvDW`'s run), `linUD` (`linU` over `pMF`
  at mask `⊤ \ drvED`; `ioOk` reused from `k8setcd3S`), `linUD_commit`, `runF_snoc`, `stepF_box`, `kStep_ansD`.
  **K10 must provide `linUD`** from the dist lintest's atomic update (its invariant outside `drvED`).
- `kvPfxP_au1HG`: `kvPfxP_au1H` restated in the `HeapGS` context (the ghost state's instances through `hG`;
  `iexact` cannot unify `monoListLbOwn` across `Gg := hG.goose_globalGS` and `hG`, a term-mode `exact` can).
- `invD_fire` (the store's step from the caught-up `σc`, both `KvNext` cases: `σd = σc` if etcd's state does not
  move, else `σ'`), `kInvDV_fire` (the value back at `pfxVH regP σ'`, authority updated), `kvWf_sameL`,
  `keysIn_sameL`, `kInvDV_timeless`.
- **`createD_au`** (`create_au`): `kvPfxHP γk regP γs okS γsh σ₀ ∗ kInvD … ∗ monoListLbOwn γsh l0 ∗ linUD γ g0
  (boxIn x) Φ ⊢ AU <{∃∃ σ, etcdKV γk σ}> @ (⊤ \ srvRaftN) \ kvN, ∅ <{etcdKV γk (kvOpStep op σ) ∗ ⌜kvRoom σ⌝, COMM
  contAt … ∗ ansOk …}>`, for an `op` with `PfxLocal regP`, `okS` of its changes, `StepOk c op create`, `KeysIn`,
  `KvOne` (`k8sAu1_kvAu1`'s premises; the caller has them from `PfxTxn.lean`/`stepOk_create`).
- **`pendD_au1`** (`pend_au1`): the same firing consuming `pendTok γ n x`, `kOkD_pend`, `COMM True`.

**Not done, and why** (decide before the next session's Lean):
1. **`rw_au`, `pend_rw`** (`k8sAuRW`: a *persistent* write update whose step may decline, `b = false`, handing a
   token when it fires): the share has only the one-shot `kvPfxP_au1H` and the persistent *read* `kvPfxP_readAuH`.
   Needs a new share law `kvPfxP_auRWH` (persistent AU, `□` step choosing `b`, `f σ` or `σ`), proved like
   `kvPfxP_au1H` in `KVPfxHist.lean`. Then the ports are `createD_au`'s recipe.
2. **Read firings** (`plain_read_au`, `get_read_au`, `list_read_au`, `plainL_read_au`) over `kvPfxP_readAuH`:
   (a) `get_read_au`/`list_read_au` commit lintest's update inside the step: `kvPfxP_readAuH`'s step must become a
   fancy update at `kvPfxCbE`, as `kvPfxP_au1H`'s did. (b) **A fact missing**: `plainQ` (and the read posts) say
   `σ.rev + 2 < 2^63`; `RevBoundD σ` is `σ.rev + 1 < 2^63`, and a read learns no `kvRoom`. Either `RevBoundD`
   becomes `σ.rev + 2 < 2^63` (K10's law then owes `+2`) or the read posts change: coordinator's call. Not
   weakened here.
3. `write_err_commit`, `read_err_commit` commit at once (no firing): port with `linUD_commit`, no share law.

**Build of record**: `lake build …k8s.dist.StoreFire …k8s.dist.PfxTxn` (every importer of `KVPfxHist`, plus the
new file) at `1e3875d434` on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`): 5260 jobs, OK.

## Handoff K8-10 (2026-11-28)

**Coordinator decision on K8-9's point 3** (etcd-grove-03): `RevBoundD σ` is `σ.rev + 2 < 2^63` (K10's receipt
law gives revisions `< 2^62`, so the `+2` costs nothing there); the read results are not changed. *Done*
(`StoreInv.lean`; `kInvDW_catchup` passes `kOkD_foreign` its `+1` by `omega`). Note: `kvPfxP_readAuH`'s proof
already had the server's `kvRoom σ` (the post of `kvAu`, so of `kvReadAu`); its step now learns it, as
`kvPfxP_au1H`'s, so **no firing uses `revBoundD_law`** (still defined, assumed nowhere). The coordinator may
drop it, or keep it for K10.

**Proved** (no `sorry`, no top-level statement, axiom, trusted text or premise touched):
- `writeD_err_commit`, `readD_err_commit` (`StoreFire.lean`; `write_err_commit`/`read_err_commit`): open
  `kInvD`, commit `linUD` (`drvED_mask_top`), the store's half unchanged but for lintest's run (and the pending
  write's token). `kInvDBody_timeless`.
- `kvPfxP_readAuH` (`KVPfxHist.lean`, our lemma, no caller but ours): the step is a fancy update at
  `kvPfxCbE` and learns `kvRoom σ`.
- `StoreRead.lean` (new): `callN_cb`, `drvED_cb_call`, `revOwnD_elem`, `kvPfxP_readAuHG`; **`getD_read_au`**
  (`get_read_au`) over `getCallD` (`getCall` over `linUD`) and `readQD` (`readQ`, its commit bit holding the
  store's caught-up state `σc`, `SameL σc σ`: a later firing at `R` catches up to the same `σc` through the
  revisions' map, but the real state may differ in its leases); **`listD_read_au`** (`list_read_au`) over
  `listCallD` and `listQD` = `∃ σc, ⌜SameL σc σ⌝ ∗` `listQ`'s facts at `σc`, **restricted to `/registry/`**
  (`keysOkP`, `valsOkP`; `listQ`'s `kvKeysShort` has no counterpart, foreign keys may be long). Whether the list
  pages (`plainL_read_au`) and `Apply`'s list case can live with these is the next port's question.
- **`kvPfxP_auRWH`** (`KVPfxHist.lean`): `kvPfxP_au1H`'s step, persistent (`□ AU`), at `F b` for the `b` the
  caller's commit chooses (`∀∀ b`), the caller handing `P b σ` to the step, `COMM Q b σ`; `pfxLocal_ite`,
  `changes_ite_ok` give `F b := if b then f else id` its premises.

**Not done: `rw_au`, `pend_rw`. Decide first** (a design question, not a port): `k8sAuRW`'s pre hands the caller
`⌜kvWf c σ⌝ ∗ kvSeen c.γh σ`, and with `b = true` the caller hands `W ∗ ⌜kvWf c σ' ∧ c.abs σ' = step (c.abs σ) ∧
KvNext σ σ' ∧ KeysIn c.pfx σ σ'⌝` (`k8sAuRW_kvAu1` proves these from `kvSeen`'s `A σ`). On the shared KV the
store's facts exist only after its catch-up, inside the step: the AU's pre can give the caller nothing but
`etcdKV γk σ`. Proposal: `rwD_au` at a fixed `op` (as `createD_au`), the AU `□ AU <{∃∃ σ, etcdKV γk σ}> <{∀∀ b,
etcdKV γk (if b then kvOpStep op σ else σ) ∗ ⌜kvRoom σ⌝ ∗ (if b then dghostVar γt 1 () else True), COMM if b then
contAt … ∗ ansOk … else True}>` (`kvPfxP_auRWH` at `F b := if b then kvOpStep op else id`, `P b := if b then
token`), with `k8sAuRW_kvAu1`'s `h` (in terms of `ok`/`hand`/`A`) as a premise that the *step* discharges from
the caught-up `σc` (`kvWf`, `kvSeen` at `σc`; needs `A` stable under `SameL`), the caller choosing `b := ok σ ||
hand σ` from the real `σ`. Then `rwD_au` is `createD_au`'s body in the `b = true` branch and
`getD_read_au`'s no-op in the other.

**Build of record**: `lake build …k8s.dist.StoreRead …k8s.dist.PfxTxn` (every importer of `KVPfxHist`, the
new file) at `4b2358cb41` on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`): 5261 jobs, OK.

## Handoff K8-11 (2026-11-28)

**Coordinator decisions** (etcd-grove-03), and what came of them:
- **`rw_au`: K8-10's proposal** (a fixed-`op` update whose step discharges `k8sAuRW_kvAu1`'s condition `h` from the
  caught-up state, `b := ok σ || hand σ`). *Done, in a fused form*: the lease-invariance lemma holds for `h`'s
  **hypotheses** (`kvWf c σ`: `kvWf_sameL`; the revision: `SameL.kvs_rev`; `kvSeen c.γh σ`, hence `A σ`: new
  `kvSeen_sameL`, `kvSeen` reads `kvs` only), so the step learns them at the **real** `σ` and applies `h` there.
  `h`'s **conclusion** is not lease-invariant and is never transferred: `kvOpStep` of a put naming lease `ℓ ≠ 0`
  (or a transaction, `PathsLeaseOk`) reads the lease table (counterexample: `ℓ` granted in `σc.leases`, not in
  `σ.leases`, all else equal: `kvOpStep (.put o) σ = σ` but `kvOpStep (.put o) σc` commits). Why fused: with a
  `∀∀ b` AU (`kvPfxP_auRWH`) the caller must hand `etcdKV γk (F b σ)` before the step runs, and for `b = false`
  that needs `kvOpStep op σ = σ`, which `h` gives only under `A σ`, known only inside the step. So the step
  chooses `b` itself, from the real `σ`, and `kvPfxP_auRWH` is not used (kept; deletable).
- **`revBoundD_law`: deleted** (`StoreInv.lean`). K10 owes **no revision law for the store's firings**: every
  firing learns the share's `kvRoom σ` (the server's), which gives `RevBoundD`. K9's own revision bound still
  stands and stays K10's.

**Proved** (no `sorry`, no top-level statement, axiom, trusted text or premise touched):
- `StoreRW.lean` (new): `kvSeen_sameL`; `rwCallD` (`rwCall` over `linUD`); **`rwD_au`**: `kvPfxHP ∗ kInvD ∗
  monoListLbOwn γsh l0 ∗ rwCallD γ g0 γt x Φ ∗ □ (∀ σ, kvSeen c.γh σ -∗ ⌜A σ⌝) ⊢ □ (dghostVar γt 1 () -∗
  kvOpAu1 γk op (λ σ, (if ok σ || hand σ then contAt … ∗ ansOk … else dghostVar γt 1 ()) ∗ rdFacts c σ ∗ ⌜A σ⌝))`
  for `h` stated with the model's step `(kStep eD eU x ·).1` — what `rw_au` then `k8sAuRW_kvAu1` give, so
  `k8sAusRW_kvAu1`'s `[∧list]` over members follows the same way (the `□ (W -∗ …)` per member, `W` shared by `∧`).
  **`pendD_rw`** (`pend_rw` likewise, consuming `pendTok γ n x` where it takes effect).
- `StoreList.lean` (new): `kvKeysShortP p σ` (`kvKeysShort` restricted to keys under `p`), `keysOkP_shortP`
  (`keysOkP ⇒ kvKeysShortP regP`), `kvKeysShortP_mono` (to a longer prefix: a list's scope), `revs_sameL` and the
  transfers `kvWfHist_sameL`/`keysOkP_sameL`/`valsOkP_sameL`/`kvKeysShortP_sameL`, `facts_sameL`; `plainLD`
  (`plainL` at the caught-up `σc`), **`plainLD_read_au`**, `plainLD_pure`/`listQD_pure` (the facts at the read's
  `σ`: `kvWf`, `kvWfHist`, `kvKeysShortP regP`, room, `valsOkP`); `revOwnD_ext`; **`listD_later_au`**
  (`list_later_au`, for a first page `σ1` equal up to its leases to the map's `s`).

**The list pages without `kvKeysShort` — needs a spec change (not made, Rule #8).** The posts give
`kvKeysShortP regP σ`/`valsOkP σ` only (other users' keys may be long and many). But `GetList`'s consumers state the
whole-state premise: `store__GetList.spec`, `store__pagedChunks.spec` (`Q R σ ⊢ ⌜kvWf ∧ kvWfHist ∧ kvKeysShort σ⌝`),
the driver's `call.spec` (`QL … ⊢ ⌜… ∧ kvKeysShort σ ∧ valsOk σ⌝`), and the watch specs (`watchChan__{run,sync,
syncPaginated,startWatching}`, `watcher__Watch`, `store__Watch`, the driver's `watchEvents`/`runWatch`). Their
proofs use it **only for keys in the list's scope** (code reading): `store__GetList.lean` ~584 and ~1105 (the
scope's count `< 2^41`, bounded through `length_filter_le` by the whole revision's count — the scope's own count
suffices), `store__pagedChunks.lean` ~148 (`pageKvsL_snd_le`: the same, the page's scan count) and ~316 (a page's
last key `kl`, a key in scope, `< opKeyMax`). The scope `c.pathPrefix ++ k` extends `c.pfx = /registry/objs`
(`prepareKeyM_prefix`), so under `/registry/`. **Proposal**: those premises become `kvKeysShortP kp σ` for the
list's prepared prefix `kp` (and `valsOk` → `valsOkP`); the driver proves them from `kvKeysShortP regP` by
`kvKeysShortP_mono`; the two count bounds switch from `kvs.length` to the scope's filtered count
(`pageKvsL_snd_le` against the filter by `kp`). The watch specs were not examined in detail: check whether they
read keys outside the watched prefix before the change. Coordinator's call (a premise change of internal specs).

**Next**: decide the `kvKeysShortP` spec change; then the dist makers (`list_maker`/`plainL_maker{,P}` over one
shared KV), `Apply`'s list case on `listQD`, and the rest of K8's port list.

**Build of record**: `lake build …k8s.dist.StoreRW …k8s.dist.StoreList …k8s.dist.PfxTxn` (every importer of `StoreInv`/`KVPfxHist`) at `c70184a225` on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`): 5263 jobs, OK.

## Handoff K8-12 (2026-11-28)

**Coordinator decision** (etcd-grove-03): approved. `GetList`, `pagedChunks`, the driver's `call`, and the watch specs
too if their proofs allow, take the prefix premises (`kvKeysShortP`/`valsOkP`) instead of the whole-state
`kvKeysShort`/`valsOk`. These are internal specs, the change only strengthens them, and every top-level statement
must stay **unchanged**. Check this with K9-L's vocabulary diff (`etc/theorem-tcb.py` before and after).

**Done** (commit `2aa7e11e31`, marked WIP; **does not build yet**, see below):
- New defs modules, so the 533 importers of `ListDefs` do not rebuild:
  - `Proof/k8s_io/apiserver/pkg/storage/etcd3/ListDefsP.lean` (namespace `k8s`) holds `kvKeysShortP` and
    `kvKeysShortP_mono`, moved from dist `StoreList` with their text unchanged. New lemmas: `kvKeysShort_P` (the
    whole state's bound gives every prefix's), `kInScope_prefix`, `filter_le_pfx`.
  - `Proof/.../k8s/etcd3/InvP.lean` (namespace `k8s_etcd3`) holds `regP` and `valsOkP`, moved from dist
    `StoreInv` unchanged. New lemma: `valsOk_P`.
- Spec premises changed:
  - `store.GetList`: `kvKeysShortP (c.pathPrefix ++ k)`.
  - `store.pagedChunks`: `kvKeysShortP kp`.
  - Driver `call`: `kvKeysShortP regP σ ∧ valsOkP σ`.
  - Watch specs:
    - `watchChan.{syncPaginated,sync,startWatching,run}`: `kvKeysShortP kp` (the watch's key).
    - `watcher.Watch`, `store.Watch`, and the driver's `watchEvents`/`runWatch`: `kvKeysShortP c.pfx` (the store's
      prefix). `watcher.Watch` derives the `kp` version by `kvKeysShortP_mono Hpfx`. `runWatch` takes `c.pfx`
      because its `k` means nothing when `Skip` is set.
- The watch proofs need the premise only for keys inside the watched prefix.
  - `syncPaginated`: its invariant's key-length conjunct is now `kp <+: v.key → …`. The page's last key gets
    `hpref` before it is used.
  - No use falls outside the prefix.
- Proofs re-done to match:
  - `GetList`: the scope count goes through `filter_le_pfx`.
  - `pagedChunks`: `pageKvsL_snd_le` is now stated against the prefix filter; new `pageKvsL_mem_pfx`.
  - `call`: new `hreg : regP <+: c.pathPrefix ++ k` (from `prepareKeyM_prefix`). `kListL_vals` takes
    `regP <+: kp`.
  - `run` (`HQ4`), `watcher.Watch` (`HQokP`).
  - `Apply`'s in-process callers convert through `kvKeysShort_P`/`valsOk_P`.

**Build** (fk-lean1, cone targets: the `k8s/all`, `k8s/compactor`, `k8s/etcd3` and k8s-store `Results`; dist
`StoreList`, `StoreRW`, `PfxTxn`): **exit 1 after 12 s**, both errors in `ListDefsP.lean`, so nothing after it was
checked. Left unfixed, as the coordinator asked.
- `:63` `kInScope_prefix`, the `recur = false` case: an unsolved goal `kp <+: kp` remains after `rw [h]`. Fix: end
  that case with `List.prefix_refl _`.
- `:71` `filter_le_pfx`: unknown constant `List.monotone_filter_right`. Fix: prove it by induction on `l`
  (`List.filter_cons`, a case split on `g a`, which implies the prefix condition).

**Vocabulary diff**: half done.
- The "before" side ran on the base: `/shared/tmp/k8-12/tcb-before/{k8s_robust_single_process,k8s_authz_robust}`.
- The "after" side has not been run, so the diff has not been compared yet. Run it once the branch builds (method:
  `/shared/tmp/k9-l/delta/cmp.py`).
- `regP`, `valsOkP` and `kvKeysShortP` change namespace (`k8s_dist.*` → `k8s_etcd3.*`/`k8s.*`). No top-level
  statement or trusted file mentions them (checked by grep).

**Next**:
1. Fix the two `ListDefsP` errors and rerun the same cone build. Then fix whatever the build reaches in the spec and
   proof files.
2. Run the "after" side of the vocabulary diff.
3. Then the dist makers, and `Apply`'s list case on `listQD`: `listQD_pure` gives `kvKeysShortP regP` and
   `valsOkP`, which is what `call.spec` now asks.

## Handoff K8-13 (2026-11-28)

**The branch builds.** Cone build on fk-lean1 (`wt/k8s-dist-k8/2026-11-28`) at `0d307bdbce`: the `k8s/all`,
`k8s/compactor`, `k8s/etcd3` and k8s-store (`k8s_io/apiserver/.../etcd3`) `Results`, dist `StoreList`,
`StoreRW`, `PfxTxn`, and the `all`/`authz` `TopLevelRobustness`: **exit 0**. `etc/importers.py --leaves` of the
changed specs (`call`, `runWatch`, `store__{GetList,Watch}`) and of `StoreInv` gives only those targets. No
`sorry` added, so K8-12's WIP commit is closed.
- `ListDefsP.lean`: `kInScope_prefix` ends with `List.prefix_refl _`. `filter_le_pfx` is proved as
  `kvKeysShortP_mono` is: `l.filter g` is the prefix filter followed by `g` (`List.filter_filter`, `filter_congr`),
  then `length_filter_le`. This toolchain's core has no `List.monotone_filter_right` (that lemma is Mathlib's).
  `etc/lean-check.py` was not run because this worktree has no local build. The remote build checked it.
- `watchChan__syncPaginated.lean`: at `:389` the prefix is `pk`, because `subst hpk0` eliminates `kp`. At `:663`
  `hσpos` needs both bounds of `hwh0`: `obtain ⟨h1, h2, -⟩`.

**Vocabulary diff: unchanged.** `etc/theorem-tcb.py` on the branch (`/shared/tmp/k8-13/tcb-after/`) against K8-12's
base run (`/shared/tmp/k8-12/tcb-before/`): `diff -r` is empty for both `k8s_robust_single_process` and
`k8s_authz_robust`. The comparison covers the whole TCB text, so every top-level statement, its premises and
its axioms are the same.

**Next** (not started):
1. The dist makers: `list_maker`/`list_makerP`/`plainL_maker{,P}` (etcd3 `InvSteps.lean` ~1509-1660) restated
   over `kvPfxHP ∗ kInvD ∗ monoListLbOwn`, from `listD_read_au`, `plainLD_read_au` and `listD_later_au`. Decide
   the member list first: what the dist `Apply` iterates over (`c.K.kvs` in etcd3) when there is one shared KV.
2. `Apply`'s list case on `listQD`. `listQD_pure` gives `kvKeysShortP regP σ ∧ valsOkP σ`, which is what
   `call.spec` now asks for.

## Handoff K8-14 (2026-11-28)

**Member list: one shared KV** (coordinator decision, etcd-grove-03: follow the Go program). The Go program and
the scope agree.
- `examples/k8s/dist/store.go`, `StoreNode` (API server machine `a`): `kc := newKubeClient(client.Rotate(eps, a))`
  and `s, ok := k8s.NewStoreOnly(kc)`. Every API server's store has a kubernetes client of its own, to the
  cluster's endpoints `eps` rotated. That is the one etcd-dist cluster, which the compactor workload shares
  (`notes/k8s-dist.md`, the table: "`etcd3.New` over a kubernetes client of its own, members from `a` on").
- Every endpoint serves a member of the cluster view `Γ`, whose KV is the one `Γ.kv`
  (`etcd/dist/KVClientDist.lean`, `kvClientAt`).
- So there is one `/registry/` share (`kvPfxHP Γ.kv regP γs okS γsh σ₀`) and one `kInvD … γsh …` for every store
  (§1, "Several API servers", already said so). A store's members (`c.K.kvs`) are each `Γ.kv`. The makers take
  `□ [∗list] sv ∈ ms, kvPfxHP sv regP γs okS γsh σ₀`, which `pfxHs_of_eq` derives from the one handle when every
  member is `Γ.kv`.

**Written, does not build yet** (commit `fbe5304bf7`, then removed from the tree so that the branch builds; copy
in `/shared/tmp/k8-14/StoreListCase.lean`; restore with `git show fbe5304bf7:Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/StoreListCase.lean`).
New module `k8s/dist/StoreListCase.lean`, imports `StoreList` and `etcd3.Calls`, nothing imports it:
- the makers `listD_maker`, `listD_makerP`, `plainLD_maker`, `plainLD_makerP`, and `listD_pre` (`listPre` at
  `listQD`/`listP` over `c.K.kvs`);
- `call.spec`'s premises: `listQD_callPure` (from `listQD_pure`), `listQDP_pure`, `plainLDP_pure`;
- `lOut_sameL`, `listCommitOk_sameL`, `listCallD_take` (`listCall_take`'s text), and `listD_commit` (from the call's
  list post and `listCommitOk`, the continuation `contAt g0 x (lOut x σ) Φ`).

Errors in the fk-lean1 build (`lake build …k8s.dist.StoreListCase`, exit 1 after 4 s; log in
`/shared/tmp/k8-14-build1.log`):
- `:48` `lOut_sameL`: `rw [er, ea, ea]` finds no `σc.at ?r` after `unfold lOut KVState.store`, because the `at`
  sits under the `match`. Try `simp only [lOut, KVState.store, er, ea]`.
- `:53` `listCommitOk_sameL` sits in `section pure`, which has only `[GooseExts]`, and `lOut` needs
  `GooseSemantics`. Move it, and `lOut_sameL`, into `section defs`.
- `:89`, `:114`, `:137`, `:158` (each maker) and `:188`/`:190` (`listD_pre`): unsolved goals after the final
  `iframe`. Check the goal with `etc/lean-check.py --goal` (it needs a local build) or on the remote. Likely fixes:
  frame the persistent hypotheses explicitly (`isplitl []` per conjunct, `iexact`), and check the `iintro`
  nesting after `bigAndL_intro`.
- `:254` `listD_commit`: the goal left is `listCallD … ∗ dghostVar γc DFrac.discard (some σ0)` (`iframe` did not
  frame `£ 1`/`Htok`, or the order differs). Use `iframe Hc Hv Htok Hlc`.

**Open question for K8-7, which nobody has decided.** In-process `Apply` resolves a prophecy (`NewProph`, then
`ResolveU64(out.Err)`), and that prophecy gives the list's `listCommitOk` and the `γp` of `listCallD`. The dist API
server runs `etcd3.Serve(s, in)` (`export.go:73`), which has no prophecy. So the dist `Serve` proof needs a
prophecy patch on `Serve` (`etc/proph-patches`; the rule allows `NewProph` plus `ResolveU64` on `out.Err`), or a
commit point found some other way. That is why `listD_commit` takes `listCommitOk` as a hypothesis.

**Build of record**: the branch tree is `d658e98370`'s plus notes only. K8-13's cone build (exit 0) still stands.

**Next**: restore `StoreListCase.lean` and fix the errors above; decide the `Serve` prophecy question; then K8-7.

## Handoff K8-15 (2026-11-28)

**`StoreListCase.lean` builds** (restored from `fbe5304bf7`; fk-lean1, `lake build …k8s.dist.StoreListCase`, exit 0
at `36d34b1e2f`; no `sorry`, no axiom). Fixes: `lOut_sameL` by `simp only [lOut, KVState.store, er, ea]` (the second
`at` is under the `match`'s `let`, where `rw` cannot reach); the `pure` section takes `[GooseSemantics]` (for
`lOut`) and `listCommitOk_sameL` rewrites the revision by `(at_congr …).1` (`SameL.kvs_rev` needs the defs
section's instances); every maker and `listD_pre` frame explicitly (`isplitr` + `iexact` per conjunct, `imodintro;
iexact Hpfx` for the `□ [∗list]` one): the bare `iframe` left the intuitionistic hypotheses unframed;
`listD_commit` ends `iframe Htok Hlc` then `isplitr`/`iexact Hc`/`iexact Hv`.

**Serve prophecy: coordinator decision (etcd-grove-03)**: use a prophecy patch, the same way the in-process
`Apply` gets its prophecy; `NewProph` plus `Resolve*` on read-only expressions only; it must pass `etc/prophcheck`
and `etc/goose.py --project <it>` must change nothing else; if it needs more than the rule allows, stop and write it
up; the queue post must list the patch (it changes the translated program, by prophecy operations only).

**Finding: the rule does not admit it, so no patch was written** (stopped as the decision says).
- In-process `Apply` gets its prophecy **from the Go source, not from a patch**: `examples/k8s/etcd3/k8setcd3.go:1786-1790`
  (`p := primitive.NewProph()`, `out := call(s, in)`, `p.ResolveU64(uint64(out.Err))`, `…(uint64(out.ErrRV))`,
  `…(out.RV)`). `etc/proph-patches/` has none for `examples/k8s/etcd3` (project `k8s-apiserver`).
- `Serve` (`export.go:73`) ends `return call(s, in)`, and its only caller (`examples/k8s/dist/store.go:83`, project
  `k8s-dist`) is `return k8s.Serve(s, in.(k8s.Input))`. No local holds the output, so no statement can resolve with
  it. Binding one (`out := call(s, in)` … `return out`) is not prophecy-only code: `prophcheck`'s erasure would not
  give back the original (`notes/proph-patch-rule.md` admits no such rewrite).
- The only placements the rule admits are below `Serve`: in `call` (a `NewProph` at its top, a resolution before each
  of its four `return`s) or in the store's `GetList`. Both change code the in-process proofs already cover
  (`call.spec`/`Apply`, or `store__GetList`), and the prophecy would then be allocated inside the callee. So
  `call.spec`'s list arm, which takes `γp` and `listCallD` from its caller, has to be restated, and `Apply` ends up
  with two prophecies. That is a redesign of a landed spec, not "the same way as `Apply`".
- Options for the coordinator: **(B)** edit `Serve` in the source as `Apply` is (`p := primitive.NewProph(); out :=
  call(s, in); p.ResolveU64(uint64(out.Err)); p.ResolveU64(uint64(out.ErrRV)); p.ResolveU64(out.RV); return out` in
  the non-watch branch). It is semantically `return call(s, in)` and has the same prophecy as `Apply`, but it changes the
  program of the k8s-dist statement (Rule #8: needs approval; regenerate `k8s-apiserver` and every project that
  reaches it; the queue post lists it). **(C)** widen the rule to admit `return E` → `x := E; <resolutions>; return x`
  (Upamanyu's call, `etc/prophcheck` change). **(A)** the prophecy in `call`, with `call.spec` restated (above).
  Recommendation: (B), because it is how `Apply` already does it.
- So `listD_commit` still takes `listCommitOk` as a hypothesis.

**K8-7, first part: `NewStoreOnly`'s spec and proof** (no `sorry`, no axiom; built on fk-lean1).
- `Spec/.../k8s/etcd3/NewStoreOnly.lean`: `newStore.spec` without the seed and over **any** client contract `K`
  (`k8sClient K cl` and the client's `ctx` field in the precondition), so that the dist API server instantiates it at
  the shared cluster's `K`. The post: `rangeStreamOff ∗ watchListOn ∗ isStore sp (storeCfgK kc cl K mt lt γh) ∗` the
  watch wand at `driverW`, or `ok = false`.
- `Proof/.../k8s/etcd3/StoreOnlyDefs.lean` (defs): `storeCfgK` (`storeCfgD` with `K` free) and `storeCfgD_eq`
  (`rfl`). `Proof/.../k8s/etcd3/NewStoreOnly.lean`: `newStore.wp_proof` with the seed and `k8sClient_inProc`
  removed. It is linked in `etcd3/Link.lean` (`etc/link-lean-first-k8setcd3.txt`, regenerated; the generator
  reorders the file, and the base regenerates byte-identical). This changes no top-level statement, axiom or trusted
  text.
- The dist `K` and the client's `ctx` field still have to come from the dist kubernetes client
  (`newKubeClient(client.Rotate(eps, a))` in `store.go`). The watch wand takes the in-process `clientWatchOk`, as
  `New.spec` does, so the dist watch (K8-6) has to supply it or change `New.spec`'s wand.

**Next**: the coordinator's answer on the Serve prophecy (B/C/A above). Then `Serve.spec` (dist), whose list arm is
`StoreListCase` plus the prophecy. Meanwhile: the dist `K` of `newKubeClient` (`k8sClient K cl` from the dist client's
handle), K8-6 (watches), K8-8.

**Build of record**: fk-lean1 cone build at `21b2f5c4e1` (`etcd3/Link.lean`'s leaves `k8s.all.TopLevelRobustness` and
`k8s.etcd3.Results`, plus `k8s.dist.StoreListCase`): exit 0. `etc/tier-check.py --check`: ok.


## Handoff K8-16 (2026-11-28)

**Coordinator decision (etcd-grove-03): option (B)**: `Serve` carries the prophecy in its Go source, as the in-process
`Apply` does (`k8setcd3.go:1786-1790`); our own example code; no effect in Go (a binding and prophecy calls only).

**The Go diff** (`97f83ddad9`, `examples/k8s/etcd3/export.go`; for the queue post):
```diff
 	"github.com/anishathalye/porcupine"
+	"github.com/goose-lang/primitive"
 ...
-// watch: runWatch's output; otherwise call's), without the prophecy and without the cache, which
-// stay with the orchestrator (Record).
+// watch: runWatch's output; otherwise call's, with Apply's prophecy on it), without the cache,
+// which stays with the orchestrator (Record).
 func Serve(s storage.Interface, in Input) Output {
 	if in.Kind == KWatch {
 		out, _, _ := runWatch(s, in)
 		return out
 	}
-	return call(s, in)
+	p := primitive.NewProph()
+	out := call(s, in)
+	p.ResolveU64(uint64(out.Err))
+	p.ResolveU64(uint64(out.ErrRV))
+	p.ResolveU64(out.RV)
+	return out
 }
```
- **Programs that run `Serve`**: only the dist API server (`examples/k8s/dist/store.go:83`, `StoreNode`'s `op`; project
  `k8s-dist`) and `examples/k8s/dist/risk_test.go`. The in-process programs of `k8s_robust_single_process` and
  `k8s_authz_robust` never call it (they run `Apply`); their translation's module `Code/.../k8s/etcd3.lean` changes
  (`Serve.impl`), so they rebuild, but no definition their statements or proofs use changes. No dist TopLevel
  statement exists on `lean` yet (the packet is on `k8s-dist-stmt/2026-11-28`), so the change touches no landed
  top-level theorem. No Lean proof of `Serve` existed, so nothing was re-proved; no spec of `Serve` exists yet.
- **Goose**: `etc/goose.py --project k8s-apiserver`: one file, `Code/.../examples/k8s/etcd3.lean`: `Serve.impl`'s body,
  `Serve`'s docstring, the `go: export.go:N` position comments after the new import line, and the `primitive` import's
  place. `GeneratedProof/` unchanged. The new import moves `goose-lang/primitive` in the package's import order, so
  `etc/gen-init.py` regenerates `etcd3/InitLinked.lean` and `all/PkgTable.lean` (`26cf55bdb8`; proof terms only:
  the init chain's conjunct indices; `--check` up to date after). `etc/goose.py --check`: exit 0.
- **Go**: `go vet ./...` in `examples/k8s/{etcd3,dist,all,authz}`: clean. `go test ./...` in `examples/k8s/etcd3`: ok
  (335s). `go test ./...` in `examples/k8s/dist` (with `risk_test.go`): ok (34s). Both vet clean without `GOFLAGS` too.
- Note: a `GOFLAGS=-mod=mod` run rewrites `examples/k8s/{all,etcd3}/go.mod` (`go-cmp` missing from etcd3's requires,
  `client/v3` direct in all's): pre-existing drift, reverted, not committed.

**Lean** (`42d04c4721`, `StoreListCase.lean`; no `sorry`, no axiom): `listCommitOk_of_proph` (pure: the prophecy's first
resolution is `y.Err'`, so `tl = decide (y.Err' = 6)`; with `call`'s list post `plainOut y = lOut x σ` and
`plainOut y = tooLargeL ∨ R = W64 σ.rev` it gives `listCommitOk`; the argument of `Apply.lean`'s list arm, extracted)
and `listD_commit_proph` (`listD_commit` with it). So `Serve`'s list arm no longer needs `listCommitOk` as a hypothesis.

**Build of record**: fk-lean1 cone build at `5279046c46` (`k8s.all.TopLevelRobustness`, `k8s.authz.TopLevelRobustness`,
`k8s.etcd3.Results`, `k8s.dist.StoreListCase`, `GeneratedProof…k8s.dist`): exit 0. (The first build, before the
`gen-init` regeneration, failed in `InitLinked`/`PkgTable`, and `listCommitOk_of_proph` needed the defs section's
`GooseInterp`.) `etc/tier-check.py --check`: ok.

**Next**: `Serve.spec` (dist) itself: Apply's proof minus the cache (`tbl.put`, `done.Add`) and with the dist
pieces: the list arm is `listD_maker`/`listD_pre`/`call.spec`/`resolve3`/`listD_commit_proph`; the Get arm needs a
`getD_maker` (StoreRead's `getCallD`), the write arms K8-4's AUs, the watch arm K8-6. Then the dist `K` of
`newKubeClient`: a `K8sEtcd` (fields `kvs`, `live`, `eps`, `handle`, `kvAt`, `txnAt`, `get`, `list`, ...;
`EtcdClient.lean:56`) over the shared cluster's `KVPfxDist` share, with `kubernetes.New.spec` at it (K8-4's size).


## Handoff K8-17 (2026-11-28)

**Specs written** (`d2d757dd5d`; no `sorry`, no axiom, no proof of them yet; fk-lean1 build of the four modules: exit 0):
- **`Serve.spec`** (`Spec/.../k8s/etcd3/Serve.lean`): `Apply.spec` without the cache and over the shared cluster:
  `∀ x : Input, {{ kInOk c g0.st.rv (boxIn x) ∗ threadTok }} <<{ ∀∀ S, kStateD γ g0 S }>> Serve(s, x) @@ drvED
  <<{ ∃∃ S' o, kStateD γ g0 S' ∗ ⌜(pMF g0 decOp).step S (boxIn x, o) = some S'⌝ }>> {{ y, RET #y; ⌜∀ s, step s
  (boxIn x, boxOut y) = step s (boxIn x, o)⌝ ∗ ioOk (boxIn x) (boxOut y) ∗ threadTok }}`, under `isStore sp c`,
  `kvPfxHP γk regP γs okS γsh σ₀` (persistent), `kInvD γ c g0 γs γsh σ₀`, `monoListLbOwn γsh l0`, `rangeStreamOff`,
  `storeWatchOk sp c driverW γk`, `watchListOn`, and `Apply.spec`'s pure premises with `∀ sv ∈ c.K.kvs, sv = γk`
  (every member is the one cluster's KV: `pfxHs_of_eq`) in place of `c.K.kvs ≠ []`. `SpecPlan/` has no k8s spec,
  so the vocabulary is the dist defs' (`StoreFire.lean`). The caller (`StoreNode`'s `op`) boxes `y`.
- **Finding: `call.spec` cannot take the dist write updates.** Its `callPre` hands the store `k8sAu1`/`k8sAuRW`,
  whose atomic precondition gives `⌜kvWf c σ⌝ ∗ kvSeen c.γh σ` at etcd's state; on the shared KV those exist only
  after the store's catch-up inside the share's step (K8-11), so `createD_au`/`rwD_au`/`pendD_*` are already at the
  `kvOpAu1` level, for one transaction `op`. So:
  - `Proof/.../k8s/dist/CallD.lean` (defs, proved): the families `k8sAu1D γk c okS step Φ` (`∀ op, ⌜OpOkD c okS op
    ∧ StepOk c op step⌝ -∗ kvOpAu1 γk op Φ`) and `k8sAuRWD` (`□ ∀ op ok hand A, ⌜OpOkD ∧ RWOkD⌝ -∗ □ (kvSeen → A) -∗
    □ (W -∗ kvOpAu1 γk op …)`: `k8sAuRW_kvAu1`'s output shape), `callPreD` (`callPre` with them; a `Get`'s reads
    unchanged), and K8-4's firings into them: `createD_k8sAu1D`, `pendD_k8sAu1D`, `rwD_k8sAuRWD`,
    `pendD_k8sAuRWD`; and **`getD_maker`** (`get_maker` over `getD_read_au`, `Q R m := readQD c γc R`).
  - **`callD.spec`** (`Spec/.../k8s/etcd3/callD.lean`): `call.spec` with `callPreD c okS …` for the non-list kinds.
    Its proof needs the store's write specs (`store__{Create,Delete,GuaranteedUpdate}`, which take `k8sAu1`/
    `k8sAuRW` and convert them inside with `k8sAu1_kvAu1`/`k8sAuRW_kvAu1`) generalized to the families (or to "an
    update family with a conversion law", instantiated in-process by those two lemmas). That is library work,
    ~1 session, and is what K8-4's "end to end" left.
- **The watch arm, one named hypothesis**: **`runWatchD.spec`** (`Spec/.../k8s/etcd3/runWatchD.lean`): a watcher's
  input through the store commits `linUD` and returns `y` with `Φ #(boxOut y) ∗ threadTok`, under `Serve.spec`'s
  resources plus `cachedIn c x`. K8-6 proves it. Not a `sorry`, not an axiom: a callee spec of `Serve.wp_proof`.

**Not done: `Serve.wp_proof`** (no file yet; context ran out). Recipe, `Proof/.../k8s/etcd3/Serve.lean`,
`theorem Serve.wp_proof (wp_callD : callD.spec) (wp_runWatchD : runWatchD.spec) : Serve.spec`, from
`etcd3/Apply.lean`'s proof with: no `isCache`/`done_add`/`cache_tail`/`list_tail` (after `resolve3`, `wp_auto` and
return); `kInv`/`linU`/`write_err_commit`/`read_err_commit` → `kInvD`/`linUD`/`writeD_err_commit`/`readD_err_commit`
(no member `s0` needed); `Φt v := ∀ y, ⌜v = #(boxOut y)⌝ -∗ threadTok -∗ Φ #y`, and building `linUD` from the AU
needs `o' = boxOut y` from `#o' = #(boxOut y)` (`intoVal_inj`, `IntoValInj GoInterface` from `go.Semantics`);
members: `pfxHs_of_eq γk c.K.kvs … hmem` once, then `client.bigAndL_of_sep`/`BigSepL.bigSepL_mono` over
`kvPfxHP` with the arms' lemmas:
- Create: answer `createD_k8sAu1D`; `EOther` `writeD_err_commit` then `pendD_k8sAu1D`.
- Delete/GU: answer `rwCallD` (inv `callN`, as `rwCall`) then `rwD_k8sAuRWD … hstep`; `EOther` `pendD_k8sAuRWD`.
- Get: answer `getCallD` (inv as `getCall`, `readQD`), `getD_maker`, after the call `getCall_take`'s dist twin
  (not written: `getCallD_take`, as `listCallD_take`); `EOther` `readD_err_commit` and `Q := fun _ _ => plainLD c γ`
  with `plainLD_maker` (`plainLD_pure` gives call's `kvWf` premise).
- List: answer `listCallD`, `listD_maker`/`listD_makerP` (or `listD_pre`), `listQD_callPure`/`listQDP_pure`, then
  `listCallD_take` and `listD_commit_proph`; `EOther` `readD_err_commit`, `plainLD_maker`/`plainLD_makerP`.
- Watch: `wp_runWatchD` with `linUD`.
Then link it once `callD`/`runWatchD` have proofs (until then it stays out of `etc/link-lean-first-k8setcd3.txt`).

**Then**: the dist `K` of `newKubeClient` (not started).

**Build of record**: fk-lean1 `lake build …k8s.dist.CallD …etcd3.{callD,runWatchD,Serve}` at `d2d757dd5d`: exit 0
(5299 jobs). `etc/tier-check.py --check`: ok. Changes no top-level statement, axiom, trusted text or `sorry`.

## Handoff K8-18a (2026-11-28)

**`Serve.wp_proof` proved, every arm** (`Proof/.../k8s/etcd3/Serve.lean`, `23994556cc`; no `sorry`, no axiom):
`theorem Serve.wp_proof (wp_callD : callD.spec) (wp_runWatchD : runWatchD.spec) : Serve.spec`, by K8-17's recipe:
- `Φt v := ∀ y, ⌜v = #(boxOut y)⌝ -∗ threadTok -∗ Φ #y`; `linUD` from the AU (`go.intoVal_inj` for `o' = boxOut y`);
  `kInOk`'s input is `x` by `Input_intoVal_inj` (`boxIn_inj'`). Members: `pfxHs_of_eq` once.
- Watch: `wp_runWatchD … Φt` with `linUD`.
- `EOther`: Create `writeD_err_commit` + `pendD_k8sAu1D` (`client.bigAndL_of_sep`); Delete/GU `pendD_k8sAuRWD`
  (`BigSepL.bigSepL_impl` over `kvPfxHP`); Get/List `readD_err_commit`, `plainLD_maker`/`plainLD_makerP`. Every
  non-Get/List arm takes `Q := fun _ _ => plainLD c γ`, `QL := fun _ => plainLD c γ`, `PL := listP`.
- Answer: Create `createD_k8sAu1D`; Delete/GU `rwCallD` + `rwD_k8sAuRWD`; Get `getCallD` + `getD_maker`, then
  `readQD`'s bit gives `σc` with `SameL σc σ`, **`getCallD_take`** (new, in `Serve.lean`, `getCall_take` over
  `getCallD`) at `σc`, `abs_sameL` for the answer; List `listCallD` + `listD_maker[P]`, `listQD_callPure`/
  `listQDP_pure`, the rev bound from `listQD`'s `σc` (`SameL.kvs_rev`), `tl = decide (y.Err' = 6)` from `Hxs`, then
  `listD_commit_proph`. The ghost update of Get/List goes between the first `ResolveU64` (`resolve1`) and the
  other two (`resolve2`): after `resolve3` the goal is already `Φ #y`.
- `Apply.lean`'s private helpers (`setRaw_of_plain`, `contAt_plain`) are copied (primed): a proof cannot import
  another proof.

**Not linked**: `callD.spec` (K8-18b, branch `k8s-dist-k8-calld/2026-11-28`) and `runWatchD.spec` (K8-6) have no
proofs, so `etcd3_Serve` stays out of `etc/link-lean-first-k8setcd3.txt`. Once both are proved: an entry for
`Serve` with those two callees (check how `etc/gen-link.py` names a spec that is a variant of `call`/`runWatch`,
`callD`/`runWatchD`: a `=` law callee or a new name in the list), then `etc/gen-link.py` and a build of `Link`.

**Then**: link (above); the dist `K` of `newKubeClient` (not started).

**Build of record**: fk-lean1 `lake build …etcd3.Serve` at `23994556cc`: exit 0 (5301 jobs; deprecation warnings only). `etc/lean-check.py -a` (no
`--fast`): 0 errors. `etc/tier-check.py --check`: ok (`Serve` is a proof module, cone 0). Changes no top-level
statement, axiom, trusted text or `sorry` (the WIP commit `0314ac947a` had one; `23994556cc` removes it).

## Handoff K8-18b (2026-11-28)

Branch `k8s-dist-k8-calld/2026-11-28` (off `b6b4bbda2b`; touches no `Serve` file). `callD.spec` is **not proved
yet**: the store's Create is generalized; Delete/GuaranteedUpdate are not, and two findings block the rest.

**Done (Create):**
- `store.CreateG.spec` (`Spec/k8s_io/apiserver/pkg/storage/etcd3/store__CreateG.lean`): `store.Create.spec` over an
  abstract update `U γv` at each member, with its law as a premise (for every encoding `v` of the object, `U γv ⊢
  kvOpAu1 γv (.txn (optPutTxn (pathPrefix ++ k) v 0 false)) (Φ σ ∗ ⌜kvWf c σ ∧ room⌝ ∗ kvSeen c.γh σ)`). Its proof
  `store__CreateG.lean` is the old Create proof with the law in place of `k8sAu1_kvAu1`; `store.Create.wp_proof`
  (`store__Create.lean`) is now `CreateG` at `U := k8sAu1`, the law by `k8sAu1_kvAu1`. In-process spec unchanged;
  `Link.lean` regenerated (`etc/link-lean-first-k8s-etcd3.txt`: `store__CreateG`, `store__Create: store__CreateG`).
- Dist side: `k8sAu1D`'s update now also tells the store its facts (`kvWf`, room, `kvSeen` at the state fired at, as
  `k8sAu1_kvAu1`'s output), so `createD_au`/`pendD_au1` (`StoreFire.lean`) commit them too (`kvSeen` at `σ` from the
  caught-up `σc`, `kvs`/`rev` equal); `k8sAu1D_optPut` (`CallD.lean`) is `CreateG`'s law for `k8sAu1D`.

**Finding 1: `callD.spec` (and `Serve.spec`) need a premise on `okS`.** `OpOkD` asks that the share admit every
change of the store's transaction (`okS ch`); with `okS` arbitrary, no `k8sAu1D`/`k8sAuRWD` can be fired, so
`callD.spec` is unprovable as stated. The deployment's `/registry/` share has `okS = etcd_dist.pfxOk regP = fun _ =>
True`. Proposed: `(∀ ch, okS ch)` on both specs (`k8sAu1D_optPut` takes it) — K8-18a's `Serve.spec` gets the same
premise; coordinate before editing `callD.spec` (K8-18a writes against it).

**Finding 2: `k8sAuRWD` cannot serve the store's first read.** The store consumes `k8sAuRW` twice: (a)
`k8sAusRW_kvAu1` for the conditional transaction (`deleteOnce`, `updateOnce`) — `k8sAuRWD` covers this; (b)
`rwInv_readAu`/`rwInv_maker` (`FirstRead.lean`, used by `conditionalDelete` and `GuaranteedUpdate` for `Get`), which
opens the store's own invariant `rwInv` (namespace `k8sN`) and fires the caller's AU inside it at `rwMask` (= client
mask minus `k8sN`), as the linearization point (handing `W`) and, once `W` is gone, as **plain reads**.
`k8sAuRWD`'s updates are at the full client mask (`(⊤ \ srvRaftN) \ kvN ⊇ k8sN`) and need `W` to fire at all. Plan:
1. Mask-generalize `etcd_dist.kvPfxP_au1H`/`kvPfxP_readAuH` (new variants beside them: AU at a mask `E ⊇
   kvClientN`, callback at `E \ kvClientN`); `kvClientN`, `drvN`'s `callN` and `drvED` are disjoint from `k8sN`.
2. Restate `k8sAuRWD` at `rwMask` and add a plain-read clause (`□ AU@rwMask` read with `rdFacts c σ`: as
   `plainLD_read_au` plus `histOwn_seen`/`kvSeen` at `σ`); `rwD_k8sAuRWD`/`pendD_k8sAuRWD` re-proved over step 1.
3. Generic RW specs as `CreateG`: `conditionalDeleteG`, `deleteOnceG`, `DeleteG`, `updateOnceG`, `GuaranteedUpdateG`
   over a persistent `U` with two laws (conditional transaction, `k8sAuRW_kvAu1`'s statement at `rwMask`; plain
   read at `rwMask`), and `rwInv_readAu`/`rwInv_maker` over the laws (case "token there": the conditional law at a
   no-op transaction with `hand' σ := rdPair key σ = (R, m) ∧ hand σ`; the other cases: the plain read). In-process
   instances from `k8sAuRW` (`b = false` is the plain read); each in-process proof becomes its `G` at `k8sAuRW`.
4. `callD.wp_proof`: `call`'s proof (1071 lines) with the `G` specs and the dist laws (`k8sAu1D_optPut`, ...).

**Build: NOT CHECKED — nothing above has been elaborated.** fk-lean2 worktree `wt/k8s-dist-k8-calld/2026-11-28` was
seeded by hand (`git worktree add` + `cp -a --reflink=auto` of `wt/k8s-dist-k9/2026-11-28/.lake/build`, not through
`remote-check.sh`), so its `.lake/packages` is not set up: `etc/lean-check.py` on the four changed files
(`store__CreateG` spec/proof, `store__Create`, `StoreFire`) failed in `lake setup-file` with `permission denied` while
reusing Iris/Batteries/Perennial artifacts from the shared lake cache (no Lean error reached). Next session, first:
build the branch through `fkcheck.sh` (FKLEAN_HOST=fk-lean2; or remove that worktree and let `remote-check.sh` set it
up), targets `…etcd3.store__CreateG`, `…etcd3.store__Create`, `…etcd3.Link`, `…k8s.dist.StoreFire`, `…k8s.dist.CallD`,
and fix what fails. Likely spots: `pendD_au1`'s new `True ∗ …` post (the last `iframe`/`ipureintro`), `exact
wp_CreateG …` in `store.Create.wp_proof`, `k8sAu1D_optPut`'s `simp only … at hop`. fk-lean2 was at 32G free after the seed.
`etc/tier-check.py --check`: ok. Changes no top-level statement, axiom, trusted text or `sorry`.

## Handoff K8-19 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` (K8-18b's `k8s-dist-k8-calld/2026-11-28` merged in, `9d0ed7cf98`; that branch can
go). `callD.spec` is **not proved yet**: steps 1-2 of K8-18b's plan done, steps 3-4 open.

**Coordinator decisions (etcd-grove-03, recorded here):**
- K8-18b finding 1: the premise `∀ ch, okS ch` on `callD.spec` and the dist `Serve.spec` (internal specs, not
  top-level; the deployment's `okS := etcd_dist.pfxOk regP` meets it trivially, discharged at the instance).
  Done (`24244636e3`): after `c.K.live` in both; `Serve.wp_proof` passes its `hokS` to every `wp_callD`.
- K8-18b finding 2: follow its 4-step plan (generalize the share lemmas over the mask; restate `k8sAuRWD` at
  `rwMask` with a plain-read clause; the RW specs generic like `CreateG`; then `callD.wp_proof`).

**Done:**
- K8-18b's uncompiled Create work compiles (`StoreFire`: `pendD_au1`/`createD_au`'s post split, `isplitl` then
  `rotate_left`, `isplitr` in `kInvDV`; `CallD` imports `PfxTxn` for `pfxLocal_txnOf`).
- Step 1 (`KVPfxHist.lean`): `kvPfxP_au1HE`/`kvPfxP_readAuHE`, the AU at a mask `E ⊇ kvClientN`, the step at
  `E \ kvClientN` (`kvPfxCbE_subE`, `kvShareN_maskE`); `kvPfxP_au1H`/`kvPfxP_readAuH` are now their instances at
  the client's mask (statements unchanged).
- Step 2 (dist side): `StoreRead.lean` has the `rwMask` pieces (`kvPfxCbRW := rwMask \ kvClientN`,
  `rwMask_client`, `drvED_cbRW`, `callN_cbRW`, `drvED_cb_callRW`, `kvOpAu1RW` = `kvOpAu1` at `rwMask`,
  `kvPfxP_au1HRW`/`kvPfxP_readAuHRW`); `rwD_au`/`pendD_rw` (`StoreRW`) now give `kvOpAu1RW`. `k8sAuRWD`
  (`CallD.lean`) is `(□ ∀ op ok hand A, … -∗ □ (W -∗ kvOpAu1RW γk op …)) ∗ □ AU@rwMask <etcdKV σ>
  <etcdKV σ ∗ ⌜kvRoom σ⌝, COMM □ rdFacts c σ>`; the read clause is `rwD_read` (`plainLD_read_au`'s catch-up at
  `rwMask`, `kvSeen` by `histOwn_seen` + `kvSeen_sameL`). `rwD_k8sAuRWD`/`pendD_k8sAuRWD` keep their
  statements (`isplit`: old body, then `rwD_read`), so `Serve` is unchanged.

**Next (step 3, then 4):** the in-process side (`Proof/k8s_io/apiserver/pkg/storage/etcd3/`). The plain-read law
for `k8sAuRW` is written and checked (`etc/lean-check.py`, 0 errors) but **not committed**: `Updates.lean` and
`FirstRead.lean` each have ~635 importers, so it goes in with the rest of step 3 (one big rebuild). Its text
(insert before "The caller's updates at the members and its token give", `Updates.lean`):
```lean
theorem k8sAuRW_read (γk : KVNames) (c : StoreCfg GF Obj) (step : KSt Obj → KSt Obj)
    (W : IProp GF) (Φ : KVState → IProp GF) :
    k8sAuRW γk c step W Φ ⊢
      □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ rwMask, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ rdFacts c σ }> := by
  have h : k8sAuRW γk c step W Φ ⊢ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ rwMask, ∅
      <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ rdFacts c σ }> := by
    refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
    iintro ⟨-, #HAU0⟩
    ihave #HAU := HAU0
    iunfold k8sAuRW at HAU
    ihave HAC := aupd_aacc $$ HAU
    iunfold atomic_acc at HAC
    unfold atomic_acc
    imod HAC with HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    icases HAC with ⟨%σ, ⟨Hkv, %Hwf, #Hseen⟩, Hcl⟩
    imodintro
    iexists σ
    iframe Hkv
    isplit
    · iintro Hkv
      icases Hcl with ⟨Habort, -⟩
      imod Habort $$ [Hkv] with -
      · iframe Hkv Hseen
        ipureintro; exact Hwf
      imodintro
      iframe HAU0
    · icases Hcl with ⟨-, Hcommit⟩
      iintro ⟨Hkv, %Hroom⟩
      have hr : σ.rev + 2 < 2 ^ 63 := by unfold kvRoom at Hroom; omega
      ispecialize Hcommit $$ %false %σ
      isimp only [Bool.false_eq_true, ↓reduceIte] at Hcommit
      imod Hcommit $$ [Hkv] with -
      · iframe Hkv
        ipureintro; exact ⟨Hroom, trivial⟩
      imodintro
      imodintro
      unfold rdFacts
      iframe Hseen
      ipureintro; exact ⟨Hwf, hr⟩
  iintro #H
  imodintro
  iapply h
  iexact H
```
Then, as K8-18b's step 3: the conditional law at `rwMask` (`k8sAuRW_kvAu1`'s statement with `kvOpAu1RW`: its
proof minus the `atomic_update_mask_weaken rwMask_sub`; the dist one is `k8sAuRWD`'s first clause, whose
premise `OpOkD` the store discharges at its concrete delete/update transactions as `k8sAu1D_optPut` does for
Create); `rwInv_readAu`/`rwInv_maker` over the two laws; `conditionalDeleteG` (682 lines), `deleteOnceG`,
`DeleteG` (100), `updateOnceG`, `GuaranteedUpdateG` (963) over a persistent `U` with the two laws, each
in-process proof its `G` at `k8sAuRW`; `etc/link-lean-first-k8s-etcd3.txt` entries as `store__Create:
store__CreateG`. Then step 4, `callD.wp_proof`.

**Link (task 5, not reached):** `Serve` stays out of `etc/link-lean-first-k8setcd3.txt` until `callD` and
`runWatchD` (K8-6) are proved. `etc/gen-link.py` takes a callee as the name of a list entry (the module
`<fn>.lean` with `<fn>.wp_proof`, so `Serve: callD runWatchD` once both have entries) or `=<theorem>` for a
law proved elsewhere.

**Checking:** `/shared/tmp/k819-lc.sh <lean-check args>` syncs this worktree's uncommitted files into fk-lean1's
`wt/k8s-dist-k8/2026-11-28` and runs `etc/lean-check.py` there (never while a `fklean1-check.sh` build of the
branch runs: the build would read the synced files).

**Build of record**: fk-lean1 `lake build …k8s.etcd3.Serve …storage.etcd3.Link` at `6ec1af3d49` (the
steps 1-2 commit): exit 0 (11566 jobs; `Serve` rebuilt). Earlier: `store__CreateG`, `store__Create`,
`…storage.etcd3.Link`, `dist.StoreFire`, `dist.CallD`, `etcd3.Serve` at the `CallD` import fix: exit 0.
`etc/tier-check.py --check`: ok. Changes no top-level statement, axiom, trusted text or `sorry`.

## Handoff K8-20 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **Step 3 done on the in-process side; step 4 (`callD.wp_proof`) not started**:
the dist family `k8sAuRWD` cannot meet the store's read law yet (finding below).

**Finding (K8-18b's step-3 plan does not work):** `rwInv_readAu` hands the caller's token `W` inside a
*read's* firing (the persistent `kvReadAu` that `Client.Get` fires many times), with `rwInv` (`k8sN`) open.
K8-18b planned the hand through the conditional law (`k8sAuRWD`'s first clause, a one-shot `kvOpAu1RW` at a no-op
transaction, given `W` up front). That fails at the read's **abort**: the store must take `W` out of `rwInv` to
build the one-shot update before opening it, and an aborted one-shot update gives back the update, not `W`, so
`rwInv` cannot be closed. (Committing it instead on abort needs `kvRoom σ`, which only the commit gives.) So the
read law must itself be able to hand: a persistent update whose **commit** takes `W` (`b = true`), as `k8sAuRW`
does. Done that way:

**Done (`e34c3eddb8`):** new module `Proof/k8s_io/apiserver/pkg/storage/etcd3/RWLaws.lean` (imported only by the
RW specs; `Updates.lean`/`FirstRead.lean` untouched, so no 635-module rebuild):
- `rwHandAu γk c step W Φ` := `□ AU <σ, etcdKV σ> @ rwMask <∀∀ b, etcdKV σ ∗ ⌜kvRoom σ⌝ ∗ (if b then W ∗
  ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ else True), COMM rdFacts c σ ∗ (if b then Φ σ else True)>` (the read
  law; `rdFacts` in the COMM, as the dist can only give them after its catch-up);
- `RWOp key op` (OptimisticDelete/OptimisticPut of `key`), `RWStepOk` (`k8sAuRW_kvAu1`'s premises `h`, `hk`,
  `hone`), `RWLaws c key step W Φ U` := read law ∧ (`∀ γv ∈ kvs, ∀ op ok hand A, RWOp key op → RWStepOk … →
  U γv ∗ W ∗ □(∀σ, kvSeen → ⌜A σ⌝) ⊢ kvOpAu1 γv op (…)`, at the **client** mask: deleteOnce/updateOnce hand it to
  the client directly; the dist gets it from `k8sAuRWD`'s first clause by `atomic_update_mask_weaken rwMask_sub`);
- `k8sAuRW_hand`, `k8sAuRW_laws` (in process), `rwLaws_kvAus`, `rwInv_readAuG`, `rwInv_makerG` (the old
  `rwInv_readAu`/`rwInv_maker`/`k8sAusRW_kvAu1` are now unused; delete them with the next change to those files).
- `store.{conditionalDelete,deleteOnce,updateOnce}.spec` generalized in place (`U` + `[∀ γv, Persistent (U γv)]`,
  premise `RWLaws` after `c.pfx <+: key → key.length ≤ opKeyMax`); `store.{Delete,GuaranteedUpdate}G.spec` new
  (premise `RWLaws c (c.pathPrefix ++ k) STEP W Φ U`), their proofs moved to `store__{Delete,GuaranteedUpdate}G.lean`;
  `store.{Delete,GuaranteedUpdate}.wp_proof` are now the instances at `k8sAuRW` (statements unchanged); link list
  and `Link.lean` regenerated (`store__Delete: store__DeleteG`, ...).

**Next (step 3, dist side), then step 4:**
1. A share lemma beside `etcd_dist.kvPfxP_readAuHE` (`examples/etcd/dist/KVPfxHist.lean`, l. 533): the persistent
   read AU with a committer's resource, `<∀∀ b, etcdKV σ ∗ ⌜kvRoom σ⌝ ∗ T b, COMM Q b σ>`, the □ callback taking
   `T b` (and giving `Q b σ`, not necessarily persistent); `readAuHE` its instance at `T _ := True`.
2. `k8sAuRWD`'s second clause becomes `rwHandAu γk c (step) W Φ` (dist `rwD_read` → a hand variant: at `b = true`
   the callback is `rwD_au`'s at an identity step: the call's linearization with `W`, giving `Φ σ`; the
   `kvWf c σ → step id` premise is the commit's). Then `k8sAuRWD_laws : RWLaws c key step W Φ (k8sAuRWD · c okS
   step W Φ)` given `hokS : ∀ ch, okS ch` and `regP <+: key` (`OpOkD` from `RWOp`: `PfxLocal` of the
   optDel/optPut txns as `k8sAu1D_optPut`; `RWOkD` = `RWStepOk`'s first part), and the mask weaken.
3. `callD.wp_proof`: `call`'s proof with `wp_CreateG`/`wp_DeleteG`/`wp_GuaranteedUpdateG` at the dist families.

**Build of record**: fk-lean1 `lake build …storage.etcd3.Link …k8s.etcd3.Serve` at `e34c3eddb8`: exit 0 (11571
jobs, 0 errors). `etc/tier-check.py --check`: ok. No top-level statement, axiom, trusted text or
`sorry` changed.

## Handoff K8-21 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **Steps 3 and 4 done: `callD.wp_proof` proved and linked** (`k8setcd3`'s
`wp_callD`). `Serve` stays unlinked until `runWatchD` (K8-6).

**Done:**
- `etcd_dist.kvPfxP_readAuHET` (`KVPfxHist.lean`, beside `kvPfxP_readAuHE`, 13-module cone): the share's
  persistent read AU `<∀∀ b, etcdKV σ ∗ ⌜kvRoom σ⌝ ∗ T b σ, COMM Q b σ>`, the □ callback taking `T b σ`.
  `readAuHE` is left as it was (not re-derived as the instance `T := True`: an AU telescope conversion, not
  worth it).
- `StoreRW.lean`: `rwD_au`/`pendD_rw` split into their steps `rwD_cb`/`pendD_cb` (at any next state `f`, with
  `hnext : KvNext σ (f σ)` for `kvNext_step`) and the AU wrappers (statements unchanged).
- `CallD.lean`: `k8sAuRWD`'s second clause is now `rwHandAu γk c step W Φ`. `rwD_read` → `rwD_readCb` (its
  step); `kvPfxP_readAuHTRW` (`readAuHET` at `rwMask`); `rwD_hand` (the read law from a hand step:
  `b = false` is `rwD_readCb`, `b = true` the step); `rwD_handCb`/`pendD_handCb` = `rwD_cb`/`pendD_cb` at
  `f := id`, `ok := false`, `hand := handD c step` (classical `decide (kvWf c σ → step (c.abs σ) = c.abs σ)`,
  `handD_eq`), so the token goes in at the read's commit. `k8sAuRWD_laws c okS hokS key (regP <+: key) step W Φ
  : RWLaws c key step W Φ (k8sAuRWD · c okS step W Φ)`.
- `Proof/.../k8s/etcd3/callD.lean`: `callD.wp_proof`, `call.lean`'s proof with `wp_{Create,Delete,
  GuaranteedUpdate}G` at `U := k8sAu1D`/`k8sAuRWD` and laws `k8sAu1D_optPut` (+ `stepOk_create`) and
  `k8sAuRWD_laws` (key `mkeyL`, `regP_mkeyL`). The private helpers are duplicated from `call.lean` (private,
  no clash); merging the two proofs into one generic lemma in a defs module is a possible cleanup.
- Link list `etc/link-lean-first-k8setcd3.txt`: `etcd3_store__{Create,Delete,GuaranteedUpdate}G: @`,
  `etcd3_callD: ...`; `Link.lean` regenerated.

**Next:** `runWatchD` (K8-6), then link `Serve`. Old `rwInv_readAu`/`rwInv_maker`/`k8sAusRW_kvAu1` (in-process,
unused since K8-20) are still to delete with the next change to those files.

**Build of record**: fk-lean1 `lake build …k8s.etcd3.Link …k8s.etcd3.Serve …storage.etcd3.Link` at `e244be8aeb`:
exit 0 (12341 jobs, 0 errors). `etc/tier-check.py --check`: ok. No top-level statement,
axiom, trusted text or `sorry` changed.

## K8-22 plan: `runWatchD.wp_proof` (written before the proof)

`runWatchD.wp_proof` (`Proof/.../k8s/etcd3/runWatchD.lean`, callee `runWatch.spec`) is `Apply.wp_proof`'s watch arm
(`etcd3/Apply.lean`, stage E of 7f-6) with the in-process invariant's watch lemmas (`etcd3/WatchQ.lean`) replaced by
dist ones over `kInvD` (new defs module `Proof/.../k8s/dist/StoreWatch.lean`):
- **Reused unchanged** (pure, about one history): `runWatch.spec` itself (generic in its read predicate `Q`), `watchOkL_stream_commit`,
  `watchFromL_of_kStreamOk`, `kStreamOk_hist`, `wevOk_of_rel`, `watchOkL_errs`, `decWEventsL_enc`, `kModeOk_of`, and
  `kOkD_obs` (the model's observation step, already in `StoreInv.lean`).
- **`watchQD γ c lb σ`**: `watchQ` with `KHistID` (one change per revision under `/registry/` only) for `KHistI`, and
  `kvKeysShortP c.pfx` (K8-12) for `kvKeysShort`. The pure facts it owes `runWatch.spec`: `kvKeysShortP c.pfx` from `keysOkP`
  (only workload keys under `/registry/`); `kvWritesDec` from `kvWfHist` and `OneChangeP` (a revision's one change under
  the prefix is its put's key's only change; the foreign changes beside it keep the view under `/registry/`,
  `filter_applyChanges_other`); `KHistW` (the bridge's, already prefix-only: `kpfxD`) from `KHistID`.
- **Foreign revisions in the event stream**: the read update fires at the share's state `σ`, ahead of the store's `σl` by
  foreign revisions; the firing catches the invariant up (`kInvDV_catchup`, as `getD_read_au`) to `σc` (`SameL σc σ`), so
  `Q`'s lower bound `monoListLbOwn γ.ch σ.changes` is of the store's history. The model has a quiet revision for each
  foreign one (`FClosed.foreign`, `foreignL`), so the events the watch reads (filtered by the `/registry/objs` scope) are the
  model's at the same revisions (`KRelH` at `σc`): no renaming here (the renaming, `SharedWatch.lean`, is the checker's).
- **Commit** (`watchD_commit`): at the invariant's `σl` (no catch-up needed: `σ.changes <+: σl.changes` from the lower
  bound), `kOkD_obs`. The seed bound (`kInvD_lb_seed`): the model's histories only grow (`SReach`/`PStep`), so `σl.rev ≥
  g0.st.rv`.

## Handoff K8-22 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **`runWatchD.wp_proof` proved; `runWatchD` and `Serve` linked** (`k8setcd3`'s
`wp_runWatchD`, `wp_Serve`). The plan above ("K8-22 plan") held; nothing the shared KV does not give was needed.

**Done:**
- `Proof/.../k8s/dist/StoreWatch.lean` (new, defs): `mem_applyChanges_put`, `writesDec_ofP` (`kvWritesDec` from
  `kvWfHist` and `OneChangeP`), `khistW_ofD`, `sameHist_of_khistD`, `khistID_sameL`; `kSpec_hist_le`, `sReach_hist_le`,
  `runF_hist_ge` (the model's histories only grow); `watchQD` (+ `_pure`, `_same`), `revOwnD_lb`, `watchD_read_au` (the
  firing catches `kInvD` up, as `getD_read_au`'s non-commit arm), `readAus_of_eq`, `watchD_readAus`, `watchD_commit`
  (`kOkD_obs` at the invariant's state), `kInvD_lb_seed`.
- `Proof/.../k8s/etcd3/runWatchD.lean`: `runWatchD.wp_proof (wp_runWatch : runWatch.spec)`, `Apply.wp_proof`'s watch arm
  with those lemmas; `runWatch.spec` itself unchanged (its read predicate is generic).
- `etc/link-lean-first-k8setcd3.txt`: `etcd3_runWatchD: runWatch`, `etcd3_Serve: etcd3_callD etcd3_runWatchD`; `Link.lean`
  regenerated.

**What K8-6's row named and is still open**: `runWatchD.spec` (as `Serve.spec`) takes `storeWatchOk sp c driverW γk`, the
store's watcher at the share's KV names, as a premise; the proof only fires the share's read updates (`kvReadAu γk`). That
`storeWatchOk` holds of the shared cluster (a dist `clientWatchOk` over `Watch_dist`: the watch's events filtered by the
`/registry/objs/` range, bookmarks at foreign revisions, a compacted stream as an Error event) is owed by whoever produces
it (`NewStoreOnly`'s post on the shared cluster, K8-7), not by `Serve`.

**Next:** K8-7 (`Serve` on an API server / `NewStoreOnly` on the shared cluster, with the `storeWatchOk` above), K8-8.
Cleanups still pending: old `rwInv_readAu`/`rwInv_maker`/`k8sAusRW_kvAu1` (in-process, unused since K8-20); `callD`'s
private helpers duplicated from `call.lean`. `notes/STATUS.md` not updated on this branch (the landing does it).

**Build of record**: fk-lean1 `lake build …k8s.etcd3.Link …k8s.etcd3.Results …k8s.all.TopLevelRobustness` at `f35ce6ab85`:
exit 0 (12738 jobs). `etc/tier-check.py --check`: ok. No top-level statement, axiom, trusted text or `sorry` changed.

## K8-23 plan: the dist `K` of `newKubeClient`, `NewStoreOnly` on it, the dist `storeWatchOk` (written before any proof)

**What the client is across machines.** `newKubeClient(eps)` is `kubernetes.New` over `clientv3.New`: the client
code is verified, only the servers are across machines. Since stage B′ (`isKv_of_kvClientAt`, `KVClientDist.lean`)
an auth-off view's client is `client.isKv api Γ.kv false` (each endpoint registering etcd's KV methods at the
view specs `etcdRangeSpecV`/`etcdPutSpecV`/..., `etcdSvcRest` of `S2Interim.lean`, writes never refusing); its
watch is `watchClientAt cl w eps V Γ` with the interim `Watch_dist`. So the dist `K` would be:
- `kvs := [Γ.kv]`, `eps := eps`, `live := True` (D1: `Serve.spec` takes `c.K.live`, so `False` would make it
  vacuous), `handle cl := kvClientAt cl api eps V Γ ∗ ⌜Γ.auth = false⌝` (+ the `ctx` field), `kvAt api :=
  client.isKv api Γ.kv false`, `txnAt tp ci cd b := txnObjAt tp eps ci cd b ∗ txnKvIs tp api` (as
  `client_Txn_dist.law`);
- its `Laws`: `get`/`list`/`optimisticPut`/`optimisticDelete` from `kubernetes.Client.{Get,List,Optimistic*}`
  re-proved over `isKv` (today's specs are over the in-process members' `kvRegsAt`; no axiom, four function proofs
  of ~300 lines over `kv.Get.spec`/`kv.Do.spec`/`txn.Commit.spec`, which are already over `isKv`); `kvGet`,
  `kvTxn`, `txnIf/Then/Else`, `casCommit`, `endpoints`, `ctxFields`, `kvField` from the client's own specs over
  `isKv` (no axiom). The writes' error arm (GAP-2) is **not** a gap any more: `txn.Commit.spec`/`kv.Do.spec`
  over `isKv` give `kvErr` (B′ made the `_dist` Txn axiom unnecessary here).

**GAP-1 (future-revision half), blocking `get`/`list` with `live := True`.** Both laws owe, in the error arm,
`key ≠ [] ∧ K.live → rangeErrSound o Q err`: if the error's description is `futureRevDesc`, a linearized read
`□ Q R σ` with `σ.rev < o`. Over the view nothing gives it: `etcdRangeSpecV γk`'s error outcome is
`□ ∀ d, Ψe d` (the caller must accept every description), so `kv.Get.spec` over `isKv` has only `kvErr err`.
In process it is proved (`etcdRangeSpecE`/`etcdRangeSpecEW`, `KVService.lean:578`, from `rangeErrReply`).
**Missing**: the view-level Range registration with `etcdRangeSpecE`'s error outcome, i.e. `etcdSvcRest`'s Range
entry at an `etcdRangeSpecVE γk` whose `Ψe` is owed only at the future-revision description with a fired read
update at a state below the asked revision (and, for K8-5's dist half, at the compacted description), and
`kv.Get.spec`'s `isKv` form carrying it (the plan's `KV_GetE_dist`, §2.2 of `k8s-dist-lean-plan.md`).
**Go behaviour backing it**: etcd's `mvcc` `rangeKeys` (`server/storage/mvcc/kvstore_txn.go`) returns
`ErrFutureRev` only when `rev > curRev`, after the linearizable read path (ReadIndex) on the member answering;
`v3rpc` maps it to `rpctypes.ErrGRPCFutureRev` ("etcdserver: mvcc: required revision is a future revision"),
the description `futureRevDesc`. This is the same code the in-process `etcdRangeSpecE` is proved over; across
machines only which member answers changes. A strengthening of the landed interim axiom `etcdSvcRest`: rule #8
(Upamanyu's OK, an `axiom`-skill review); not added here.
**`NewStoreOnly` on the dist `K`**: `NewStoreOnly.spec` is generic in `K` (proved, linked); instantiating it only
needs `k8sClient K cl`, i.e. `K.Laws`, so it waits on GAP-1 (and on the four re-proofs above).

**The dist `storeWatchOk`: no axiom gap, a library refactor.** `NewStoreOnly`'s post gives `storeWatchOk` from
`clientWatchOk cl γk`, which is the in-process `client.isClientWatcher V w ∗ ⌜V.kst = γk.st⌝`; that holds only
with the in-process servers' facts (`watchSrvFacts V`), so the dist client cannot meet it. `Watch_dist` gives
exactly the triple the library uses (`kvWatcherW w Γ.kv`, `WatchWorkDefs.lean:104`, via `kvWatcherW_of_dist`;
the auth row it drops is not used by the store, auth off; no `RequestProgress` in the store's watch). The fix
is the KV `K`'s pattern for the watch: `clientWatchOk cl γk := ∃ w, Watcher ↦□ watcherIfaceOf w ∗ kvWatcherW w γk
∗ ctxErrClientAllW` (move `kvWatcherW` to a k8s defs module), with two instances, in-process (from
`watcher.Watch.spec` at `isClientWatcher`, a hypothesis the linking modules pass) and dist (`kvWatcherW_of_dist`;
`ctxErrClientAllW` from `ctxErrClientAllW_of`). Sites to rework: `WatchCons.lean:497` and
`watchEventsLemmas.lean:42` (only `ctxErrClientAllW`), `watchChan__startWatching.lean:680` and
`compactor__runWatchLoop.lean:147` (apply the contract instead of `wp_Watch`; their specs drop the
`watcher.Watch.spec` callee, `Link` regenerated), `compactor/Main.lean:343` and `WatchEnvN.lean:209` (produce it
from the in-process instance). The whole k8s cone rebuilds (`etc/importers.py --count CompactorDefs.lean`
first). Whether the in-process `watcher.Watch.spec`'s post matches `kvWatcherW`'s (the auth row) must be checked
first (`--goal` at the two apply sites).

## Handoff K8-23 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **Plan written ("K8-23 plan" above); no Lean changed.** Of K8-7's three pieces:
- **The dist `K` of `newKubeClient`: stopped at GAP-1** (future-revision half). With `live := True` (forced:
  `Serve.spec` takes `c.K.live`), the `get`/`list` laws owe `rangeErrSound`, and the view's Range registration
  (`etcdSvcRest`'s `etcdRangeSpecV`, error outcome `□ ∀ d, Ψe d`) gives nothing about the description. Exactly
  what is missing and the Go behind it: the plan above. No axiom added. GAP-2 is gone: over `isKv`
  (`isKv_of_kvClientAt`, B′) the client's `txn.Commit`/`kv.Do` specs give `kvErr`. Independently of the gap, the
  four `kubernetes.Client` calls need their proofs redone over `isKv` (today over in-process `kvRegsAt`).
- **`NewStoreOnly` on the dist `K`**: nothing to prove beyond `k8sClient K cl` (the spec is generic in `K`); waits
  on the `K`.
- **The dist `storeWatchOk`**: no axiom gap (`Watch_dist` suffices), but a k8s-library refactor of
  `clientWatchOk` (plan above; 702 modules / 108k lines rebuild). Found while sizing it: the in-process instance
  is not free either. `watcher.Watch.spec`'s elements are `watchStateElemP V.kv … (□ (⌜V.nm = 1⌝ → watchCheckOk
  …))`, `Watch_dist`'s `watchStateElemP Γ.kv … True`: the in-process instance needs either an `isSpsc` producer-
  predicate weakening (to `True`) or the abstract contract keeping an extra-row parameter `R` (in-process the auth
  row, dist `True`), and `V.kv` vs `γk` (`clientWatchOk` today fixes only `V.kst = γk.st`). Decide that first
  (`--goal` at `watchChan__startWatching.lean:680` and `compactor__runWatchLoop.lean:147` to see which of
  `V.kv`/the row the proofs read).

**Next:** the coordinator's decision on GAP-1 (rule #8: a strengthened `etcdSvcRest` Range entry, `axiom` review);
meanwhile the watch refactor (one session, heavy cone) and the four `kubernetes.Client` re-proofs over `isKv`
(no axiom, can start now). Cleanups from K8-22 still pending.

**Build of record**: unchanged from K8-22 (`f35ce6ab85`, fk-lean1, exit 0); this session changed only this note.
`etc/tier-check.py --check`: ok. No top-level statement, axiom, trusted text or `sorry` changed.

## Handoff K8-24 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **The four `kubernetes.Client` calls are proved over a client of one KV** (no
axiom, no `sorry`, no statement changed), all new files beside the in-process ones in
`{Spec,Proof}/go_etcd_io/etcd/client/v3/kubernetes/`:
- `KvDefs.lean` (defs): `kvClientIs cl γ` (the client's `KV` field's `*kv` with `client.isKv api γ false`; the
  dist `K`'s handle gives it by `isKv_of_kvClientAt`), and **GAP-1's named hypothesis `kvGetFuture.law`**:
  `kv.Get.spec` with (1) in the error arm, for a checked (`v3rpc.rangeCheck = none`) linearizable range,
  `k8s.rangeErrSound rev (fun _ σ => Q σ) err`, and (2) the reply owned (`rangeRespMsgO`, as `kv.Do.spec`
  gives it; `kv.Get.spec` makes it persistent, which `Laws.list` and `Laws.kvGet` cannot use: `listRespIs`
  owns the `Kvs` slice). **Correction to K8-23's plan**: `Laws.kvGet` does not follow from `kv.Get.spec` as
  is; it needs an owned variant (`kv.Get.wp_proof` without its `rangeCallOut_persist` step, from
  `kv.Do.spec`; no axiom). GAP-1's packet should provide `kvGetFuture.law` (owned + future-sound) for the
  dist `K`. Also `kvLogOk_vals`, `readRev_le_of`, and `rangeCheck_page`/`sepL2_of_kvsIs` (moved from
  `Client__List.lean` for the import tiers: names and statements unchanged).
- `KvCommit.lean` (defs): `txnCommitKv.law` (linkvtxn's `txn_Commit_st.law` over `isKv` at one `γ`), proved
  from `txn.Commit.spec` (`txnCommitKv_of`).
- `Client__{Get,List,OptimisticPut,OptimisticDelete}Kv.lean`: `Client.*.specKv` (the in-process spec with
  `kvClientIs kc.Client' γ` for `isNewClient`/`clientWriteOnce`/`kvRegsAt`, the update at `γ` only, the
  range error's soundness under `key ≠ []` alone) and `Client.*.wp_proofKv`; Get/List take
  `kvGetFuture.law`, Put/Delete `txn.Commit.spec`.
- `KvLinked.lean` (linking): `Client.wp_{Get,List}Kv (h_get : kvGetFuture.law)`, `Client.wp_Optimistic{Put,
  Delete}Kv` closed. Not under `etc/gen-link.py` (variants with a law hypothesis); the dist `K` imports it.
The dist `K`'s `Laws.get`/`list` are then `Client.wp_GetKv h`/`wp_ListKv h` at `K.kvs = [Γ.kv]` (`[∧list]`
of one) with `h : kvGetFuture.law` a hypothesis of the construction; not written yet.

**The watch refactor: design** (not started in Lean; answers to K8-23's two questions).
- *The in-process watch's auth condition.* `watcher.Watch.spec` has (a) an extra precondition
  `□ (⌜V.nm = 1 ∧ 0 < n⌝ → authPubLbM … n)`, with `n` the caller's: the in-process instance takes `n = 0`,
  which discharges it; and (b) the element row `Au := □ (⌜V.nm = 1⌝ → watchCheckOk … om n …)` where
  `Watch_dist` has `True`. `watchStateElemP` uses `Au` only as `□ (⌜r.events ≠ []⌝ → Au)`. **Decision: the
  contract keeps the row existential** — no `isSpsc` weakening (that would need a Perennial lemma, and
  `isSpsc` is an invariant over `P`), no parameter: the post is `∃ R, isSpsc γw.spsc ch
  (watchStateElemP γ' γw norm Q R) (fun _ => True) ∗ …`. The library's proofs must then treat the row
  opaquely; check first with `--goal` at `watchChan__startWatching.lean:680` and `compactor__runWatchLoop.lean:147`
  that no proof reads it (K8-23: the store does not, auth off).
- *The partially fixed KV names.* `clientWatchOk` fixes only `V.kst = γk.st`, and the in-process post is at
  `V.kv`; `watchStateElemP` reads its `γk` in `cmpOkOf γk` (`kvCmpPermit γk`), not only `.st`. **Decision:
  the contract's post is at `∃ γ', ⌜γ'.st = γk.st⌝`**, exactly what the library knows today (so no in-process
  proof loses a fact); dist instance `γ' := Γ.kv = γk`. (Tightening to `γ' = γk` would need `V.kv = γk` from
  the in-process producers, `compactor/Main.lean:343`, `WatchEnvN.lean:209`: a later cleanup.)
- *The contract*: `kvWatcherK w γk := □ ∀ ctx cd om key opts_sl opts rev Q, {{ watchCtx ∗ outMD ∗ optsAt ∗
  ⌜isRangeWatchP ∧ ¬panics ∧ 1 ≤ rev ∧ watchSizeOk⌝ ∗ □ AU(γk) }} w.Watch … {{ ch γw, ∃ γ' R, ⌜γ'.st =
  γk.st⌝ ∗ isSpsc … (watchStateElemP γ' γw norm Q R) … ∗ spscConsumer … [] ∗ monoListIdxOwn γw.cur 0 (rev-1) }}`
  in a new k8s defs module (beside `CompactorDefs.lean`), the packages' `isPkgInit`s captured by the
  instances; `clientWatchOk cl γk := ∃ w, Watcher ↦□ watcherIfaceOf w ∗ kvWatcherK w γk ∗ ctxErrClientAllW`.
  In-process instance: from `watcher.Watch.spec` at `isClientWatcher V w` (`n = 0`), a lemma taking the spec
  as hypothesis, which `compactor/Main.lean` and `WatchEnvN.lean` apply (their linking modules pass
  `wp_Watch`). Dist instance: `kvWatcherW_of_dist` + `ctxErrClientAllW_of` (`R := True`, `γ' := Γ.kv`).
  Sites: `WatchCons.lean:497`, `watchEventsLemmas.lean:42` (only `ctxErrClientAllW`),
  `watchChan__startWatching.lean:680`, `compactor__runWatchLoop.lean:147` (apply the contract; their
  `watcher.Watch.spec` callee goes: `etc/link-lean-first-*.txt`, `Link` regenerated), the two producers.
  ONE cone build (~702 modules); `etc/theorem-tcb.py` of the in-process TopLevel theorems before/after,
  `diff -r` empty (method in `/shared/tmp/k8-12/`, `/shared/tmp/k8-13/`).

**Next:** the watch refactor as designed; `kv.Get`'s owned variant (`kv.Get.specO` from `kv.Do.spec`) for
`Laws.kvGet`; the dist `K` (`EtcdClientDist.lean`, linking) over `kvGetFuture.law`, waiting on GAP-1's packet
for the law's discharge.

**Build of record**: `f850463cdc` (the Lean of this session), fk-lean1, exit 0: the leaves of the new files and of
`Client__List.lean`'s 16 importers (k8s `all.TopLevelRobustness`, `compactor`/`etcd3`/`storage.etcd3` `Results`,
`KvLinked`). `etc/tier-check.py --check`: ok. No top-level statement, axiom, trusted
text or `sorry` changed.

## Handoff K8-25 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. **The watch refactor is done, as K8-24 designed** (`38ba9134bd`). No axiom, no `sorry`,
no top-level statement or trusted text changed.
- Checked first in the source: neither call site reads the auth row or the element's KV names. `startWatching:~760`
  and `runWatchLoop:~260` both drop the last two components of `watchStateElemP` (the row and `cmpOkOf γk`).
- New defs module `Proof/k8s_io/apiserver/pkg/storage/etcd3/KvWatcherDefs.lean` defines:
  - `kvWatcherK w γk`: the triple, with post `∃ γ' R, ⌜γ'.st = γk.st⌝ ∗ isSpsc … (watchStateElemP γ' γw norm Q R) …`
    and the pkgInits captured;
  - `clientWatchOk` (moved from `CompactorDefs.lean`): `∃ w, Watcher ↦□ … ∗ kvWatcherK w γk ∗ ctxErrClientAllW`;
  - the in-process instance `kvWatcherK_of_client`/`clientWatchOk_of_client`, from `watcher.Watch.spec` at `n = 0`;
  - `ctxErrClientAllW_of_client`.
- `client_Watch_field` (runWatchLoop) now goes through the contract. `runWatchLoop` and `startWatching` lost their
  `watcher.Watch.spec` callee (`etc/link-lean-first-k8s-etcd3.txt`, Link regenerated).
- The producers now take `wp_Watch`: `WatchEnvN.clientWatchOk_of_regs`, `k8s_compactor.{Main,MainPartition}` and
  `k8s_etcd3.{Main,MainPartition,MainCluster}`. They are linked in `etc/link-lean-first-k8setcd3.txt` (Link
  regenerated) and by hand in both `MainLinked.lean`.
- `WatchCons.clientWatchOk_ctxErr` and `storeWatchOk_ctxErr` now read `ctxErrClientAllW` directly.
- Dist instance still to write: `kvWatcherK w Γ.kv` from `kvWatcherW_of_dist` (`γ' := Γ.kv`, `R := True`), plus
  `ctxErrClientAllW_of`.

**Vocabulary diff: empty.** `etc/theorem-tcb.py` for `k8s_robust_single_process` and `k8s_authz_robust` was run
before (`/shared/tmp/k8-25/tcb-before/`) and after (`/shared/tmp/k8-25/tcb-after/`); `diff -r` is empty.

**`kv.Get`'s owned variant: drafted, never checked (session stopped for context).** The draft is in
`/shared/tmp/k8-25/draft/` and is not on the branch:
- `Spec_kv__GetO.lean` goes to `Spec/go_etcd_io/etcd/client/v3/kv__GetO.lean`: `kv.Get.specO` is `kv.Get.spec` with
  `rangeRespMsgO`.
- `Proof_kv__GetO.lean` goes to `Proof/…/kv__GetO.lean`: `kv.Get.wp_proofO` is `kv.Get.wp_proof` without
  `rangeCallOut_persist`. It unfolds `rangeCallOut` and `rangeStOk` in the success arm; the error arm is unchanged
  and still goes through `rangeCallOut_st`.

Copy both into place, then check them with `etc/lean-check.py`.

**Next:** check and commit `kv.Get.specO`. Then build the dist `K` over `kvGetFuture.law` and `NewStoreOnly` on it,
and the dist `storeWatchOk` over `kvWatcherK`.

**Build of record**: `38ba9134bd`, fk-lean1, exit 0. That is the cone of 703 modules through the 6 leaves:
- k8s `all.TopLevelRobustness`;
- `compactor`/`etcd3` `Results`;
- `dist.NoForeignErase`;
- `etcd3.SharedAccept`;
- the k8s etcd3 `Results`.

Log: `/shared/tmp/k8-25/build1.log`. `etc/tier-check.py --check`: ok.

## Handoff K8-26 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **`kv.Get.specO` committed** (`f905fc0bb2`): `Spec/go_etcd_io/etcd/client/v3/kv__GetO.lean`,
  `Proof/go_etcd_io/etcd/client/v3/kv__GetO.lean`. K8-25's draft failed in the error arm (`rangeCallOut_st`
  concludes with `rangeRespMsg`); it now builds `kvErr` directly.
- **The dist client contract** (`bcf24abee0`), `Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/`:
  - `EtcdClientDist.lean` (defs): `distEtcd eps V Γ` (`kvs := [Γ.kv]`, `live := True`, `handle cl := (∃ api,
    kvClientAt cl api eps V Γ) ∗ ⌜Γ.auth = false⌝`, `kvAt api := isKv api Γ.kv false`, `txnAt := ∃ addrs api,
    txnObjAt ∗ txnKvIs ∗ isKv`); `distEtcd_laws` (all twelve laws, from the `specKv`s, `kv.Get.specO`,
    `kv.Txn`, `txn.If/Then/Else`, `txn.Commit.spec`, `Client.Endpoints`: hypotheses); `distEtcd_laws.law`
    (`kvGetFuture.law → ∀ … , (distEtcd eps V Γ).Laws`); `k8sClient_dist` (`kvClientAt ⊢ k8sClient (distEtcd …) cl`).
  - `EtcdClientDistLinked.lean` (linking): `distEtcd_laws_law_holds`. When GAP-1's future half lands, the
    session discharging `kvGetFuture.law` applies it here.
  - **`Laws.casCommit` weakened**: `0 < sint.Z m.hdr.revision` became `0 ≤`. Across machines nothing bounds
    `σ.rev` below: a failed round (else branch, no change) answers at `σ.rev`, and no `etcd_dist` fact
    excludes `σ.rev = 0` (in process it came from the server's log). The one user, `Compact.lean`, cases on
    revision 0 (`revOk`'s left disjunct); `cas_commit` (in process) states `0 ≤` too. A library law, not a
    top-level statement: **check the vocabulary diff** (`etc/theorem-tcb.py` for `k8s_robust_single_process`
    and `k8s_authz_robust` against `/shared/tmp/k8-25/tcb-after/`) before landing; not done this session
    (context).
- **`NewStoreOnly` on `distEtcd`**: `NewStoreOnly.spec` is generic in `K` and takes `k8sClient K cl`, which
  `k8sClient_dist` gives from `distEtcd_laws_law_holds h_get`; no instance theorem written (nothing to prove).
- **Not started: task 3** (the dist `kvWatcherK` from `kvWatcherW_of_dist`, `γ' := Γ.kv`, `R := True`, plus
  `ctxErrClientAllW_of`, giving `storeWatchOk` on the shared cluster).

**Build of record**: `bcf24abee0`, fk-lean1, exit 0 (cone of K8-25's six leaves plus `EtcdClientDistLinked`, 12758 jobs; log
`/shared/tmp/k8-26/build1.log`). `etc/tier-check.py --check`: ok.

## Scope step K8-8 plan: the check's argument (`RunStore`'s check half; written by K8-27 before any proof)

**Target.** `RunStore` (`examples/k8s/dist/store.go`) panics in two places after `RunLin2`: `CheckShared`'s
`Illegal`, and `seeded.RealCheck`'s `Illegal` when the run had no compacted error, `FailureFree`, every raw answer
crossed (`!rawLost`) and `seeded.NoForeign`. Both must be excluded from `RunLin2`'s post.

**Specs available**: `RunLin2.spec` (post: `r = Ok -∗ ∃ lops, opsIoOk S lops ∗ ⌜IsLinearization S.M (histOf lops)
(List.range lops.length) ∧ HistOk lops⌝`), `HistoryRevs.spec`, `Seeded__NoForeign.spec`, `CheckShared.spec`
(`Illegal → ¬ Linearizable (sharedM g0 R 2) (histOf ops)`), `Seeded__SharedModel`, `realCheck.spec` (lowercase,
internal). **Missing specs** (export.go wrappers, each a few lines of Go): `Seeded.RealCheck` (over `realCheck`),
`FailureFree` (over `failureFree`), `AcceptAll`, `SeedShared`, `Seeded.NewCache`, `Record`; and `RunStore` itself.

**Pure pieces, in order** (each a defs-module lemma, `k8s/dist/StoreCheck.lean`, new):
1. `storeLin_shared`: `IsLinearization (pMF g0 decOp) (histOf lops) (List.range n)` (RunLin2's post at the store's
   `ModelSpec`, ghost `pMF`) ⇒ the ordered ops decode (`opsIoOk` ⇒ `boxIn`/`boxOut`, `decOp`) ⇒ `pMF_run` ⇒
   `SRun g0 ⟨g0,[]⟩ xs c'` ⇒ `searchRun_accepts` (needs `AnchorsOk (0 :: R.anchors) xs` from `HistoryRevs`' post,
   and `hseed`, `HWf g0` from `SeededAt`) ⇒ `Theory.run (sharedM g0 R 2) … = some S` in the same order ⇒ same-order
   transfer of `IsLinearization` (real-time order is the order's, not the model's: a lemma
   `isLinearization_of_run` beside `lintest/RunLemmas.lean`'s `isLinearization_order`, or reuse
   `isLinearization_map` of `RealModel.lean` if its premises fit) ⇒ `Linearizable (sharedM g0 R 2) (histOf lops)`.
   So `CheckShared`'s `Illegal` is excluded.
2. `storeLin_real`: with `FailureFreeL xs` and `NoForeignOk g0.st.rv xs m` (from the two wrappers' posts):
   `noForeign_erase` ⇒ `PRun g0 …` ⇒ `IsLinearization (linkv.pM (kSpec g0) decOp) (histOf lops) (List.range n)`
   (the converse of `pMF_run` for `pM`: check `RealGlue`/`SharedPend` for one; else prove it there) ⇒
   `realCheck_pure` (`GOks` from the decoded ops, `RunOk g0` = `runOk_seedShared` of K8-1, `hn` from the seeds'
   revision bound and `lops.length < 2^60`) ⇒ `realCheck.spec`'s premises ⇒ not `Illegal`.
3. Iris: the export.go wrapper specs (above) and `RunStore.spec`/proof; `SeedShared`'s `cli.Put` half
   (`wp_cliPut`, `KVCallsDist.lean`, at the `/registry/` share). The `apply` closure's `applySpec` is K8-7/K10's
   (`Serve` over `remote.Do`), out of this step: take it as a hypothesis of `RunStore`'s proof.

**Gaps known now**: none needing an axiom. Open to check first: whether `RunLin2`'s `S.M` for the store is literally
`pMF g0 decOp` (the store's `ModelSpec` with the foreign silent step) or needs a bridge; whether `rawLost`/compacted
counters need an invariant (they only gate `RealCheck`, so `storeLin_real` can take their truth as a premise only
in the branch reached).

## Handoff K8-27 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **Vocabulary check of K8-26's `Laws.casCommit` (`0 <` → `0 ≤`): unchanged.** `etc/theorem-tcb.py` for
  `k8s_robust_single_process` and `k8s_authz_robust` at `a5905a1870` (`/shared/tmp/k8-27/tcb-after/`); `diff -r`
  against `/shared/tmp/k8-25/tcb-after/` is empty, and `casCommit` appears in neither TCB.
- **The dist watcher handle** (`Proof/.../k8s/dist/WatchClientDistK.lean`, new, defs): `kvWatcherK_of_W`
  (`kvWatcherW w γk ⊢ kvWatcherK w γk`, at `γ' := γk`, `R := True`); `clientWatchOk_of_dist` (`watchClientAt cl w
  eps V Γ` + the three package inits ⊢ `clientWatchOk cl Γ.kv`, from `kvWatcherW_of_dist` and `ctxErrClientAllW_of`;
  hypotheses `Watch_dist.spec`, `context.ErrAny.spec`, `errors.AsTarget …EtcdError.ty`); `storeWatchOk_dist`
  (`NewStoreOnly`'s post `□ ∀ γk, clientWatchOk c.cl γk -∗ storeWatchOk sp c W γk` at the shared cluster's KV
  `Γ.kv`). No client fact was missing.
- **Scope step K8-8: plan written** ("Scope step K8-8 plan" above); no Lean yet. First: `storeLin_shared` (pure).

**Build of record**: `2827f067e8`, fk-lean1, exit 0 (`WatchClientDistK`, `EtcdClientDistLinked` and K8-25's six
leaves, 12767 jobs; log `/shared/tmp/k8-27/build1.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-28 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **`storeLin_shared`** (`Proof/.../k8s/dist/StoreCheck.lean`, new, defs): `IsLinearization (pMF g0 decOp) (histOf
  ops) π` with `ops` boxing `xs` (`HistoryRevs`' premise), `HWf g0`, the seed bound and `AnchorsOk (0 ::
  R.anchors) xs` ⇒ `IsLinearization (sharedM g0 R 2) (histOf ops) π`, the same `π` (decoding by `decOp_box`,
  `pMF_run`, `searchRun_accepts`); `storeLin_shared_linearizable` its `Linearizable` form, for any `π`.
- **Wrapper specs and proofs** (`etcd3/`, linked in `Link.lean`, list `etc/link-lean-first-k8setcd3.txt`):
  `FailureFree` (= `failureFree.spec`), `Seeded.RealCheck` (= `realCheck.spec` at `s.st0'`), `Seeded.NewCache`
  (`newWCache.spec` at floor `s.st0'.rv'`, premise `< 2^62`), `AcceptAll` (`acceptS`: one state, every operation
  allowed, `rep`/`ioOk` `True`; post the pieces of `isModel`, as `Model.spec`).
- **Not done**: `Record` (spec sketched: `isCache c tbl ∗ (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗
  cachedObjOk c (objOfL y))`, post `True`; the proof is `Apply.lean`'s `cache_tail`/`done_add` plus the watch
  branch over `decodeWEvents`/`lastObj`/`cache.putW`, all specified); `SeedShared` (needs `cli.Put` at the
  `/registry/` share, `wp_cliPut` of `KVCallsDist.lean`, and `SeededAt`'s post shape); `RunStore`.
- **FINDING: the plan's step 1 input does not exist; `RunStore`'s check half needs two spec changes first.**
  (a) `RunLin2.spec` takes ONE `ModelSpec S` for both `isModel S m` (the checker) and `applySpec S` (the ghost
  linearization). With `m = AcceptAll`, `isModel S m` forces `S.M` trivial: `stepSpec` needs `ok =
  (S.M.step s io).isSome` with `Step` always `true`, and `equalSpec` needs `Equal = true → s = t` for any two
  state values. So `RunLin2.spec` cannot give a `pMF` fact with `AcceptAll`. Needed: a `RunLin2` spec with a
  checker model `Sc` (`isModel Sc m`) apart from the ghost `S` (`applySpec S`, `libState`), premise `∀ h,
  Linearizable S.M h → Linearizable Sc.M h` and `S.ioOk ⊢ Sc.ioOk`, post `Linearizable S.M (histOf lops)` (the
  proof has it: `Hlin` before `checkResult_complete`, transported to porcupine's order by
  `isLinearization_reorder`, `lintest/RunLemmas.lean`) — not `IsLinearization … (List.range _)`: `lops` is in
  porcupine's order for `Sc`, which says nothing of `S`. `storeLin_shared` already takes any `π`.
  (b) `realCheck.spec` asks `IsLinearization (pM (kSpec g0) decOp) (histOf lops) (List.range lops.length)`: with
  `AcceptAll`'s order this is not available. Weaken it to `Linearizable` (any `π`): `realCheck_pure` uses it only
  through `kM_lin` (`isLinearization_map`, generic in `π`) and `realReplay_ok` (already takes `π`); the
  single-process callers pass `⟨List.range _, h⟩`. A spec change: ledger entry first (`notes/specs-only/ledger.md`),
  coordinator decision. Neither is a top-level statement.
- **Next**: decide (a)/(b) with etcd-grove-03; then `storeLin_real` (plan step 2, from `Linearizable (pM …)`),
  `Record`, `SeedShared`, `RunStore`.

**Build of record**: `2ff1fa6541`, fk-lean1, exit 0 (`k8s/etcd3/Link` and `k8s/dist/StoreCheck`, 12355 jobs; log
`/shared/tmp/k828-build1.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-29 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **Ledger** (`notes/specs-only/ledger.md`, two entries, approved etcd-grove-03 2026-11-28) for K8-28's findings
  (a) and (b).
- **(a) `RunLin2.specChk`** (`Spec/.../lib/lintest/RunLin2Chk.lean`, new, beside the unchanged `RunLin2.spec`):
  checker `Sc` (`isModel Sc m`) apart from the ghost `S` (`applySpec S`), premises `∀ h, Linearizable S.M h →
  Linearizable Sc.M h` and `∀ i o, S.ioOk i o ⊢ Sc.ioOk i o`; post on `Ok`: `opsIoOk S lops`, the length,
  `Linearizable S.M (histOf lops)`, `HistOk lops`. Proof `RunLin2.wp_proofChk` (`Proof/.../RunLin2Chk.lean`), with
  `isLinearization_reindex` (linearizability is independent of the order a history is listed in) and
  `linearizable_order`; linked as `RunLin2+Chk` (`etc/link-lean-first-lintest.txt`, `wp_RunLin2Chk`).
- **(b) `realCheck.spec` and `Seeded.RealCheck.spec`** take `Linearizable (pM (kSpec g0) decOp) (histOf lops)`;
  `kM_lin` generic in the order, `realCheck_pure` takes `Linearizable`; `Check` passes `⟨_, Hlin⟩`.
- **Vocabulary diff** (`etc/theorem-tcb.py`, `diff -r` against `/shared/tmp/k8-27/tcb-after/`) of
  `k8s_robust_single_process` and `k8s_authz_robust`: **empty**.
- **Not done**: `Record`: spec written, proof only begun (`wp_start`, then `sorry`), kept OFF the branch in
  `/shared/tmp/k829-wip/Record.{spec,proof}.lean` (spec: `isCache c tbl ∗ (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧
  y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y))`, post `True`; callees `decodeWEvents`, `lastObj`, `cache.putW`,
  `objOf`, `cache.put`, `Int64.Add` as `Apply.lean`'s `done_add`; `decodeWEvents` gives `wevsOwnM`, `lastObj` takes
  `wevsOwn`: `wevsOwnM_persist`). Add `Record: decodeWEvents lastObj cache__putW objOf cache__put` to
  `etc/link-lean-first-k8setcd3.txt` once proved.
- **GAP for `SeedShared`**: `wp_cliPut` (`etcd/dist/client/KVCallsDist.lean`) drops the response (`resp` and its
  header revision); `SeedShared` reads `resp.Header.Revision`. `kv.Put.spec`'s post has it (`putRespMsg resp m`,
  `m.hdr.revision = σ.rev + 1`): a `wp_cliPutR` keeping those is needed first. Then the loop's invariant against
  `seedSharedL` (`SeededAt`'s).
- **Next**: `Record`'s proof, `wp_cliPutR`, `SeedShared`, `storeLin_real`, `RunStore` (now over `RunLin2.specChk`).

**Build of record**: `802e4f2e0b`, fk-lean1, exit 0 (the 31 leaves of `etc/importers.py --leaves` of the changed
files, 20652 jobs; log `/shared/tmp/k829-build1.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-30 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **`Record`**: spec (`Spec/.../k8s/etcd3/Record.lean`, K8-29's) and proof (`Proof/.../Record.lean`: the watch
  branch over `decodeWEvents`/`wevsOwnM_persist`/`lastObj`/`cache.putW`, the other `Apply`'s `cache_tail` with
  the premise specialized at `⟨Hif, hE, hN⟩`, `done_add` copied from `Apply.lean`); linked
  (`etc/link-lean-first-k8setcd3.txt`, `wp_Record`).
- **The `wp_cliPutR` GAP was not one**: `CompactCallsDist.wp_cliPutR` (`etcd/dist/client/CompactCallsDist.lean`)
  already keeps the response: `putRespMsg resp m`, `m.hdr.revision = W64 (σ.rev + 1)`, `kvRevFits (σ.rev + 1)`,
  `kvRevLb`. Nothing added.
- **`SeedShared.spec`** (`Spec/.../k8s/etcd3/SeedShared.lean`, new, not yet proved or linked): `kvClientAt cl api
  eps V Γ` (auth off) and one AU per seed (`[∗list] k ∈ [kA, kB], AU … etcdKV Γ.kv (kvOpStep (seedOp k) σ) …
  COMM Q k σ`, `wp_cliPutR`'s masks); post on `ok`: `Q kA σ1 ∗ Q kB σ2`, `r_i = σ_i.rev + 1`, `1 < r1 < r2 <
  2^63`, and `SeededAt`'s ownership at `seedSharedL r1 r2`. The update is lost on a failed put (`RunStore` ends).
- **WIP proof** (OFF the branch): `/shared/tmp/k830-wip/SeedShared.proof.lean` (head done to the loop; `SeedRevsOk`
  for the invariant's puts `ps : List (w64 × KVState)`). Plan: `SeededAt`'s proof (its loop is `wp_for` after
  `wp_auto`, as there), invariant with `ps` (store `seedPrefL` at `(ps.map Prod.fst).getD 0/1`, `[∗list] p;k ∈
  ps;take j [kA,kB], Q k p.2`, the AUs of `drop j [kA,kB]`, `levelTok 0`); the body as `seedOne`'s
  (`context.wp_Background`, `client.background_ctx hAs`, `wp_storeKey`, `wp_encodeV0`, `wp_bytes_to_string`,
  `optsAt_nil`, `opSizeOk_opPutModel …`) with `etcd_dist_client.wp_cliPutR wp_Put …` and `iExactEq Hau; rfl` for
  `seedOp`; the header read as `RunCompact.lean` (`putRespMsg`, `hdrFull`); then `SeededAt`'s padding loop. Link
  with `@` for `kv.Put` (`v3.kv.wp_Put`, client `Link.lean`).
- **Next**: `SeedShared`'s proof and link, `storeLin_real`, `RunStore` (over `RunLin2.specChk`).

**Build of record**: `99721618ec` (code; this handoff commit adds notes only), fk-lean1, exit 0, no errors (`k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results` (the leaves of `etcd3/Link.lean`), `Spec…etcd3.SeedShared`; 12755 jobs; log `/shared/tmp/k830-build2.log`).
`etc/tier-check.py --check`: ok.

## Handoff K8-31 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **`SeedShared` proved** (`Proof/.../k8s/etcd3/SeedShared.lean`): `SeededAt`'s loop with each revision the one
  `cli.Put` answered with (`etcd_dist_client.wp_cliPutR`, `iExactEq Hau; rfl` for `seedOp`). Invariant: the puts done
  `ps : List (w64 × KVState)` (`SeedRevsOk`: `r = σ.rev + 1 < 2^63`, increasing from `1`), the store at
  `seedPrefL (rOf ps 0) (rOf ps 1) j`, `[∗list] p;k ∈ ps;take j [kA,kB], Q k p.2`, the AUs of `drop j [kA,kB]`; the
  pure step `seedShared_step`. The padding loop is `SeededAt`'s.
- **Linked in `SeedSharedLinked.lean`** (new, linking tier, `k8s_etcd3.wp_SeedShared`, takes `[NaInvG GF]`), NOT in
  the generated `Link.lean`: its spec is over `[HasExt netExt]` (`kvClientAt`), which `Link.lean`'s sections do not
  take (adding it there would add the instance to every linked theorem's signature). As `k8s/dist/
  EtcdClientDistLinked.lean`. Nothing imports it yet: `RunStore`'s link will (or `etcd3/Results.lean`).
- **`RunStore` not started in Lean.** Spec sketch (to write as `Spec/.../k8s/dist/RunStore.lean`; check with the
  coordinator before the proof, it fixes what the API server machines owe):
  `∀ [NetProtoGS] w eps addrs (epsL addrsL : List GoString) obs, errors.AsTarget EtcdError.ty → Nonempty (WEnv GF) →
  threadBound GF ≤ 2^30 → plainEndpoints addrsL →`
  `{{ isPkgInit k8s/dist ∗ levelTok 0 ∗ eps ↦*□ epsL ∗ addrs ↦*□ addrsL ∗` the cluster's `/registry/` share (what
  `NewClients` turns into `kvClientAt … Γ`, auth off, and the two seeds' AUs with `Q k σ` := the seed is in the shared
  history at `σ.rev + 1`) `∗` the API servers' contract (for every seeded store `g0 = seedSharedL r1 r2` the seeds'
  `Q`s establish: `remote.Do` at `addrs[c]` per `applySpec (pMF g0 decOp)`, and `so.Compacted → PastRead in ∨
  PinnedRead in`; K8-7/K10's, a premise) `∗ obsOk obs }} RunStore w eps addrs obs {{ r, RET #r; levelTok 0 }}`
  (post `True`: robustness is the absence of the four panics). Proof callees: `NewClients`, `wp_SeedShared`,
  `Client.Close`, `AwaitAccept`, `Seeded.NewCache`, `Record`, `Gen`, `RunLin2.specChk` (`Sc` = `AcceptAll`'s model, `S`
  = `pMF g0 decOp`), `HistoryRevs`, `CheckShared` + `storeLin_shared` (first panic), `FailureFree`, `NoForeign`,
  `Seeded.RealCheck` + `storeLin_real` (second panic). Open: the ghost link from the seeds' `Q` to `S`'s initial
  state (`g0`), and the `atomic` counters (`past`/`pinned`/`rawLost`: only gate branches, no invariant needed beyond
  ownership in the closure).
- **Next**: `storeLin_real`, then `RunStore`'s spec (above) and proof.
  (Build: 12757 jobs, exit 0.)

**Build of record**: `9300894151`, fk-lean1 (`k8s.etcd3.SeedSharedLinked`, `k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results`; log `/shared/tmp/k831-build3.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-32 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
- **`storeLin_real`** (`Proof/.../k8s/dist/StoreCheck.lean`, K8-8 step 2): `IsLinearization (pMF g0 decOp) (histOf
  ops) π`, `ops` boxing `xs`, `HWf g0`, the seed bound, `NoForeignOk g0.st.rv xs m`, `FailureFreeL xs` ⇒
  `IsLinearization (linkv.pM (kSpec g0) decOp) (histOf ops) π` (same `π`): `vals_histOf_box` (the linearized values
  are `ys.map box` with `ys ~ xs`, so the two wrappers' facts carry over by membership, through `plainIO`),
  `pMF_run`, `noForeign_erase`, `pRun_run` from `pInit`, then `pM_step`. `SharedAccept`'s `opAnchors_mono` is now
  `private` (it clashed with `NoForeignDefs`' when both are imported).
- **`RunStore.spec`** (`Spec/.../k8s/dist/RunStore.lean`; vocabulary `Proof/.../k8s/dist/RunStoreDefs.lean`:
  `storeDoOk`, the API servers' contract as `remote.Do` at `addrs[x.Client]` per lintest's `applySpec` over `pMF g0
  decOp` plus `Compacted → pastReadPubL ∨ pinnedReadL` and `Record`'s cache fact; `storeObsOk`). Post `levelTok 0`.
  Coordinator's decisions applied: shape as sketched; `g0` by quantification (the contract is a wand from the seeds'
  `Q`s at `r1 < r2`, `g0 = seedSharedL r1 r2`; **ordering checked in the Go**: `SeedShared` ends before
  `AwaitAccept` (dials then closes, no request) and `RunLin2`; `StoreNode` may run `NewStoreOnly` before the seeds,
  but no API server is *called* before them); the atomic counters need no premise (an invariant `∃ n, past ↦ n`
  inside the proof: `apply` runs concurrently, so the closure's resources are persistent); `threadBound GF ≤ 2^30`
  **kept**: `RunLin2.specChk` does not take it, but `NewClients.spec` does.
- **Premise table** (`RunStore.spec`):

  | Premise | Discharged by |
  |---|---|
  | `isPkgInit k8s/dist`, `context.isClosedchanInit`, `levelTok 0`, `eps ↦*□`, `addrs ↦*□` | the machine's own start (`MainDeployment` → `Orchestrator`, K12) |
  | `errors.AsTarget EtcdError.ty`, `Nonempty (WEnv GF)` | instances/Assumptions the top-level statement already has (`[rpctypes.Assumptions]`; etcd-dist's `WEnv`) |
  | `threadBound GF ≤ 2^30` | adequacy (`etcdThreads = 2^28`) |
  | `plainEndpoints epsL`, `membersAt epsL Γ`, `Γ.auth = false` | the cluster's setup (etcd-dist's start, `WellFormed`: no auth) |
  | the two seeds' AUs on `etcdKV Γ.kv` (`COMM Q k σ`) | the cluster setup's `/registry/` share (`kvPfxHP … regP`, as `Serve`'s firings) |
  | `↑lintestN ⊆ ⊤ \ E` | choice of `E` by the composition (K10's mask `drvED`-side) |
  | `0 ≤` counts, `Clients + Watchers < 2^31`, `Clients + Watchers ≤ addrsL.length` | `dist.WellFormed` (`AddrCount`), checked by `MainDeployment` first |
  | **`Clients·Ops + Watchers·WOps < 2^60`** (RunLin2's) | **NONE: FLAG.** `WellFormed` checks `Ops, WOps ≥ 0` only. Needs a Go bound in `WellFormed` (program change: coordinator) or RunLin2 without it |
  | the contract: from the seeds' `Q`s, `uint.nat r2 < 2^62` | **planned only**: statement packet D7(a) (K5's revision law from `srvLogCert`, time receipts); not yet available |
  | the contract: `libState (pMF g0 decOp).init`, `StoreCodec` returning a codec with `storeDoOk` at `g0` | the API servers' `Serve` proofs over `remote.Serve` (K10), at the composition's ghost state |
  | `storeObsOk obs` | the program's main (K12: the observer `MainDeployment` is given) |

  No premise is a new premise of the K1 statement; two have no discharger yet (bold).
- **Proof risks seen** (for `RunStore`'s proof): `Gen.spec`'s post does not say `x.Client' = id` (needed for
  `addrs[in.Client]` in range: strengthen `Gen.spec` or carry it in `cachedIn`); `CheckShared.spec` needs `RevsBelow`
  per op, to come from `(k8setcd3S g0).ioOk` (check it implies it); `RealCheck` needs `r2 + |lops| < 2^63` (from
  `r2 < 2^62` and `|lops| < 2^60`).
- **Not done**: `RunStore`'s proof and its link (context budget).

**Build of record**: `329394769d` (code; this handoff commit adds notes only), fk-lean1, exit 0, no errors
(`k8s.dist.StoreCheck`, `Spec…k8s.dist.RunStore`, `k8s.etcd3.Results`; 12418 jobs; log `/shared/tmp/k832-build2.log`).
`etc/tier-check.py --check`: ok.
- **Next**: `RunStore`'s proof (callees in K8-31's list, with `storeLin_shared`/`storeLin_real`) and its link
  (a new linking file beside `SeedSharedLinked.lean`); the coordinator's decision on the two flagged premises.

## Handoff K8-33 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
**Coordinator decisions (etcd-grove-03), recorded:**
1. **`Clients·Ops + Watchers·WOps < 2^60` is checked by `dist.WellFormed`** (Go, `examples/k8s/dist/deploy.go`,
   `d2aa661e81`): the store-bounds `if` also refuses `Ops ≥ 2^29`, `WOps ≥ 2^29` (first, so with `Clients,
   Watchers < 2^31` the products stay below 2^60 and the sum cannot overflow) and `Clients*Ops+Watchers*WOps ≥
   2^60`. `go vet`, `go test -short` of the package: ok; `etc/goose.py --project k8s-dist` changed only
   `WellFormed.impl` (and the `go:` line comments of the functions after it); `etc/goose.py --check`: clean.
   **For the K1 statement packet** (`notes/k8s-dist-statement-packet.md` on `k8s-dist-stmt/2026-11-28`, the
   coordinator updates it): its change list needs "WellFormed now bounds Clients·Ops + Watchers·WOps < 2^60".
   **[K8-38, B2 (b), coordinator]:** the packet's line is now: "the dist driver caps a watch answer at M = 200
   events (etcd3's `consume`, `maxEvents`: already in the Go), and `WellFormed` bounds ops by
   `Clients·Ops + Watchers·WOps < 2^48`".
   **Not done: the Lean side.** No `WellFormed` spec exists yet (K12's). Plan: `Spec/.../k8s/dist/WellFormed.lean`,
   pre `isPkgInit k8s/dist ∗ deploymentRepr d.Cluster' dc ∗ d.StoreAddrs' ↦*□ sa ∗ d.CompAddrs' ↦*□ ca`
   (+ `GodebugFips140Off`, deployment.WellFormed's), post `err = nil → ` the store bounds (exactly `RunStore.spec`'s
   numeric premises, incl. the new one) `∧ sint.Z (C+W) = sa.length` (via `AddrCount`); the proof needs specs of
   `AddrCount`, `NodeCount`, `storeClients` (none yet), `deployment.WellFormed`/`AddrOk` (exist), the `seen` map
   loops. Then `RunStore`'s numeric premises are discharged in K12's `MainDeployment` proof from that post (no
   change to `RunStore.spec` needed).
2. **`uint.nat r2 < 2^62` stays a premise** (the contract's, in `RunStore.spec`) for K10's revision law
   (statement packet D7(a)); `RunStore.spec`'s header says so.
3. **`Gen.spec`'s post now gives `x.Client' = id`** (`5d4828b5cb`; internal): `genFrom`, `genWatch`,
   `genWatchFrom` give it, `genList` keeps `y.Client' = x.Client'` (its `LK`/`LKf` carry it; `genWatchFrom`'s
   `WK5`/`WK` take the client). True of the Go: every path builds `Input{…, Client: id}` and `genList` never
   writes `Client`. **Vocabulary diff empty**: `etc/theorem-tcb.py` of `k8s_robust_single_process` and
   `k8s_authz_robust` (`/shared/tmp/k8-33/tcb-after/`) vs `/shared/tmp/k8-27/tcb-after/`: `diff -r` empty.
4. **`(k8setcd3S g0).ioOk` does NOT give `CheckShared.spec`'s `RevsBelow x y`.** Missing, exactly:
   - *outputs*: nothing in `ioOk` bounds `y.RV'`, `y.ErrRV'`, `y.ListRV'`, a list's items' RVs, the watch events'
     RVs (`decWEventsL y.WEvents'`, `t < 4`) or the RV of the object in `preMsgL x o`; `RevsBelow` needs each
     `< 2^62` (`OpAnchors (List.range 2^62)` and `y.RV' < 2^62`). They must come from the API servers' contract
     (`storeDoOk`'s per-call post: every revision an answer names is at most the store's revision then) plus a
     bound on the store's revision during the run (D7(a)'s law, as for `r2`);
   - *inputs*: `GenInA x`/`FloorOk` give `parseRVD x.MinRV' < 2^63` only (a watch's: `< 2^62 + 201`: a cached RV
     `< 2^62` plus up to 200); `PreRV'` is `rvStr` of a cached object's RV, unbounded by `ioOk`. With the
     outputs' revisions `< 2^62 - 201` (and `cachedIn`: cached objects are earlier outputs') the inputs'
     follow; with outputs only `< 2^62`, `RevsBelow`'s `2^62` is too tight for `MinRV` (needs `List.range (2^62 +
     201)` in `CheckShared`'s premise, or the store's revision bound lowered by 201).

**Premise table (`RunStore.spec`) changes**: `Clients·Ops + Watchers·WOps < 2^60` → discharged by `dist.WellFormed`
(Go check landed; its Lean spec is K12's, plan above). `uint.nat r2 < 2^62` → premise for K10's revision law
(D7(a)), by decision.

**Build of record**: `5d4828b5cb`+ the header commit (code), fk-lean1, exit 0, no errors
(`k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`, `k8s.etcd3.SeedSharedLinked`, `k8s.dist.StoreCheck`,
`Spec…k8s.dist.RunStore`; 12762 jobs; log `/shared/tmp/k833-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: `WellFormed`'s spec and proof (plan in 1); `RunStore`'s proof and link (`RevsBelow` per op needs
  item 4's facts in `storeDoOk` first: decide where the revision bound enters); `CheckShared`'s `RevsBelow`
  bound vs `MinRV`'s `+200`.

## Handoff K8-34 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no `sorry`, no top-level statement or trusted text changed.
**Coordinator decisions (etcd-grove-03), recorded:**
1. **`RevsBelow`: K9's landed `CheckShared.spec` is not loosened.** The store-revision bound `RunStore` assumes
   tightens from `2^62` to `2^61`, one named premise: `storeRevBound := 2^61` (`RunStoreDefs.lean`), **K10's
   revision law** (statement packet D7(a); time receipts bound revisions far below it). Every output revision is
   then `< 2^61`, a watch's `MinRV ≤ 2^61 + 201 < 2^62`.
2. **`WellFormed`'s Lean spec** (with `AddrCount`, `NodeCount`, `storeClients`) is K12's (K8-33's plan, "Handoff
   K8-33" item 1). `RunStore.spec` keeps `Clients·Ops + Watchers·WOps < 2^60` as a premise; its header marks it
   "discharged by `MainDeployment` from `WellFormed` (K12)".

**Done** (`128fb942f3`):
- `RunStore.spec`: `⌜uint.nat r2 < storeRevBound⌝` (was `< 2^62`); header updated for 1 and 2.
- `storeDoOk`'s post gains `⌜OutRevsBelow storeRevBound x so.Out'⌝`: every revision the answer names (`y.RV'`,
  `ErrRV'`, `ListRV'`, a list's items, the watch events with `t < 4`, the object of `preMsgL x o`) is below the
  bound. **This is what `storeDoOk` was missing** (decision 1's last case): its `ioOk` relates the answer to the
  store only through `rawOk`/`wrawOk`, with no numeric bound, and `RunStore` has no handle on the store's revision
  during the run; the answer's bound is the law's consequence at each call ("at most the store's revision then"),
  for K10 to give with `Serve.spec`'s post. Coordinator: confirm this placement of the law (contract post, same name
  as the `r2` premise).
- `OutRevsBelow`, `InRevsBelow` (the two halves of `RevsBelow`'s `OpAnchors`) and `revsBelow_of : OutRevsBelow
  storeRevBound x y → InRevsBelow (2^62) x y → RevsBelow x y` (proved, `RunStoreDefs.lean`).

**Still missing: the inputs' half (`InRevsBelow (2^62) x y`).** Nothing `RunStore` holds gives it:
`Gen.spec`'s post has `GenInA x` (a watch's `MinRV < 2^62 + 201` only, nothing for a unary input) and `FloorOk f x`
(a lower bound); it does not relate `x.MinRV'`/`x.PreRV'` to the cache's objects, and the cache carries no bound
(`cacheInv`'s `cachedObjOk` has none; the watchers' cache "carries no fact"). Exactly what would close it:
- (I1) a bound in the cache: every object of `cacheInv` (unary, `get`) and of the watchers' cache (`getW`) has
  `uint.nat o.ResourceVersion' < B` (`isCache c tbl` indexed by `B`, or a separate persistent cache fact);
  `Record.spec` keeps it from the answer's `OutRevsBelow B` (now in `storeDoOk`'s post), `newCache`/`newWCache`
  start it empty;
- (I2) `Gen.spec`'s post: under (I1) at `B`, `InRevsBelow (max (uint.nat f) B + 201) x y` for every `y` (Go:
  `minRV` returns `floored(r, floor)`, `r` a cached RV, or at most `r + 200`; `genWatch` a cached RV plus at most
  200; `withPre` the `rvString` of a cached RV). With `f = r2 < 2^61` and `B = 2^61`: `< 2^61 + 201 < 2^62`.
  A post strengthening of an internal spec: `genFrom`, `genList`, `genWatch`, `genWatchFrom`, `minRV`, `withPre`'s
  proofs follow; the single-process result's uses of `Gen.spec` are unaffected (stronger post).
Then `RunStore`'s proof gets `RevsBelow` per operation from `revsBelow_of` (RunLin2's history: each op an
`apply` call, whose `x` is `Gen`'s and `y` `storeDoOk`'s).

**Not started: `RunStore`'s proof and its link** (blocked on I1/I2 for `CheckShared`'s premise; the rest of the
proof, seeds through `RunLin2`, does not need them and can go first).

**Build of record**: `128fb942f3` (code), fk-lean1, exit 0, no errors (`k8s.all.TopLevelRobustness`,
`k8s.etcd3.Results`, `k8s.etcd3.SeedSharedLinked`, `k8s.dist.StoreCheck`, `k8s.dist.CheckShared`,
`Spec…k8s.dist.RunStore`; 12762 jobs; log `/shared/tmp/k834-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: I1/I2 (cache bound, `Gen.spec`'s input-revision post) once the coordinator confirms; `RunStore`'s proof
  (seeds, `AwaitAccept`, `NewCache`, the `apply`/`gen` closures, `RunLin2`, `HistoryRevs`, `CheckShared`,
  `RealCheck`) and its linking file (as `SeedSharedLinked.lean`).

## Handoff K8-35 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no top-level statement or trusted text changed. **One WIP `sorry`**
(`RunStore.wp_proof`, commit marked WIP; no `Link`/`Results` reaches it, so no root's trust base changes).
**Coordinator decisions (etcd-grove-03), recorded:**
1. **Item 2 confirmed:** `storeDoOk`'s `OutRevsBelow` stays in the API servers' contract. Its discharger is the
   API server side: `Serve`'s proof (its answers come from the store) plus K10's revision law (the store's
   revision `< storeRevBound`).
2. **I1, I2 approved** (internal): I1, the cache keeps "every cached object's revision `< B`", maintained by
   `Record` from `OutRevsBelow`; I2, `Gen.spec`'s post bounds input revisions by `max(floor, B) + 200`. After the
   `Gen.spec`/cache change, run the vocab diff of `k8s_robust_single_process` and `k8s_authz_robust` against
   `/shared/tmp/k8-27/tcb-after/`: it must be empty, or stop and write what changed.

**Premise table, changes to K8-32's** (`RunStore.spec`):

| Premise | Discharged by |
|---|---|
| `storeDoOk`'s `OutRevsBelow storeRevBound x so.Out'` (contract post; its watch half bounds every decoded event but an error's, `e.t ≠ 4`: accepted, coordinator K8-42) | K10: a server's events have types 0–3 (the store's objects) and 5 (the zero object), all from the store at revisions `< storeRevBound`; (K8-46, ledger 2026-11-28 "`RevsLBelow`") the revision an error message names (`rvOfMsg`) is the store's, from etcd's compacted or future error, and a list's decoded items are the store's objects; with `Serve.spec`'s proof (answers from the store) and K10's revision law (store revision `< storeRevBound`) — decision 1 |
| **`storeDoOk`'s `x.Kind' = 5 → ¬ WFailed → |decWEventsL WEvents'| ≤ 200`** (new, K8-43; coordinator etcd-grove-03: the answer is the **API server's** `consume` — the client's `apply` closure only calls `remote.Do`, the events come from `etcd3.Serve` → `runWatch` → `watchEvents` → `consume` on the server; so the bound is a contract post, not a closure fact) | K10 links it: `Serve` via `consume.spec`'s `rs.length ≤ 200` (K8-38), carried through `watchEvents`/`runWatch`/`Serve` posts and the codec |
| `uint.nat r2 < storeRevBound` | K10's revision law (K8-34) |
| `Clients·Ops + Watchers·WOps < 2^48` (K8-38: was `2^60`; B2 (b)) | `MainDeployment` from `WellFormed` (K12, K8-34) |
| **`receiptBound GF ≤ 2^63`** (new, K8-35: `CounterClock.spec` takes it, as the driver's `Check.spec`) | adequacy (as `threadBound`) |
| **`[∗list] a ∈ addrsL, ∃ P Q, addrProto a P Q`** (new, K8-37: `AwaitAccept`'s dials) | K10 (the store servers' `svcAddr`) |
| **`histCost … ≤ 2^62`** (B2, **coordinator K8-38: option (b), a driver cap** — supersedes K8-37's (a) receipts; not a premise: `< 2^48` ops × per-op cost `7 + 200 + K`, "Handoff K8-38"; the watch half is `consume`'s cap, the list half `K` is open) | the `2^48` op bound (above) and `consume.spec`'s `≤ 200`; list items: open (Handoff K8-38) |

**Done** (`dd1fec1972`, WIP):
- New callee specs (post `True`; no caller relies on the answers): `Spec/.../k8s/etcd3/SetFeatures.lean`,
  `Spec/.../etcd/dist/client/AwaitAccept.lean`, `Spec/.../k8s/dist/{ended,itoa}.lean`. No proofs yet (task 3's
  link needs them: `SetFeatures` from `noStreaming`/`watchList`, `AwaitAccept` over `net.DialTimeout`/`Close`/
  `time.Sleep`, `ended` trivial, `itoa` from `strconv.Itoa`).
- `RunStore.spec` gains `receiptBound GF ≤ 2^63` (above).
- `Proof/.../k8s/dist/RunStore.lean`: `RunStore.wp_proof` through `SetFeatures`, `zap.NewNop`, `NewClients`
  (`kvClient_of_new`; `clientCoreAt_of_new'`, a copy of `LeaseDefs`' without its unused `v3rpc.Assumptions`, which
  `RunStore.spec` does not take), `SeedShared`, `Close`, the contract's wand (from the seeds' `Q`s: `libState`, the
  codec's triple, `r2 < 2^61`), `AwaitAccept`, `obs.Ready`, `Seeded.NewCache` (`hf62` from `seedSharedL_ok`),
  the atomics' allocation, `StoreCodec` (`storeDoOk_persistent`, local), `AcceptAll`. Then `sorry`.

**Blockers found** (task 1 cannot reach `CheckShared` without them):
- **B1 (lintest API): the client index.** The `apply` closure indexes `addrs[in.Client]`; `in.Client = id`
  (`Gen.spec`), and `lintest.genSpec` gives `gen` only `0 ≤ id` (`Defs.lean`), not `id < clients + clients2`
  (true in Go: `RunLin2` spawns `runClient(id, …)` for those ids). So the index is unprovable against
  `RunLin2.specChk`. Fix: `genSpec` with the bound (a parameter `n`, `{{ 0 ≤ id < n }}`), `runClient`'s and
  `RunLin2`'s proofs carry it (27 files use `genSpec`; or a `genSpecB` + `RunLin2.specChkB` variant). A lintest
  API change: coordinator.
- **B2 (`HistoryRevs.spec`'s premises).** `histCost xs ≤ 2^62` is not provable from RunLin2's op bound
  (`7·|xs|` alone reaches `7·2^60`), and `HistOpOk` (a successful list's items decode, `PreRV` shorter than 32)
  has no source: `Gen`'s post does not give `x.PreRV'.length < 32` and `storeDoOk` does not give decodable items.
  Options: K9-18's (a) step receipts / (b) Go caps (`notes/k8s-dist-k9.md`, "The counts the bounds need"), or a size
  law in `storeDoOk` beside `OutRevsBelow` plus a smaller op bound (`< 2^58`) from `WellFormed`. Coordinator.
- Small, for the RunLin2 step (no decision needed): `Linearizable (pMF g0 decOp) h → Linearizable acceptM h`
  (no lemma yet; `acceptM` steps every op), and a clock namespace disjoint from `lintestN` (as `Check.lean`'s
  `clockN`).

**Not started:** I1, I2 (approved; next after B1/B2 are decided or in parallel: they do not depend on them),
the rest of `RunStore`'s proof, its link.

**Build of record**: `dd1fec1972`, fk-lean1, exit 0, 0 errors (`k8s.dist.RunStore` (proof), the four new specs;
5356 jobs; one `sorry` warning, `RunStore.wp_proof`'s WIP; log `/shared/tmp/k835-build1.log`).
`etc/tier-check.py --check`: ok.
- **Next**: coordinator on B1/B2; I1, I2 (approved); then `RunStore`'s proof from `CounterClock` on and its link
  (as `SeedSharedLinked.lean`), with proofs of the four new callee specs.

## Handoff K8-36 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no top-level statement or trusted text changed (rule #8); `WellFormed`
unchanged (B2 below). **One WIP `sorry`**, unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).
**Coordinator decisions (etcd-grove-03), recorded:**
- **B1:** a variant of `lintest.genSpec` with `id < clients + clients2`, beside the old one (its users unchanged);
  `RunLin2.specChk` takes it (new, K8-29, no other users).
- **B2:** option (c): (c1) `WellFormed`'s bound to `Clients·Ops + Watchers·WOps < 2^56`; (c2) `HistOpOk` as a size law **[Superseded K8-37: coordinator chose (a); `WellFormed` stays `< 2^60`.]**
  in `storeDoOk` if the API server enforces it; else STOP and write up what is needed, beside K9-18's (a)/(b).
- **I1/I2:** proceed as approved; vocab diff after.

**Done:**
- **B1** (`e5e809ec46`): `genSpecB f inOk n` (`{{ 0 ≤ id < n }}`) in `lintest/Defs.lean`, with `genSpec_genSpecB`,
  `genSpecB_mono`. `runClient.spec` (internal to lintest, used by `RunLin2.wp_proof`/`wp_proofChk` only) takes
  `genSpecB gen inOk n` and `id < n`; `RunLin2.wp_proof` passes `genSpec_genSpecB` (so `RunLin2.spec` and
  `genSpec`'s 27 users are unchanged), `RunLin2.specChk` takes `genSpecB gen inOk (clients + clients2)`.
- **I2, start** (`Calls.lean`, pure): `cRV c hasC` (the cached revision, `0` without one), `minRVL_le` (`minRV`'s
  string parses to `≤ max(floor, cRV) + 200`, for `d ≤ 200`), `withPreL_pre` (`withPre`'s `PreRV` is the input's
  own or parses to `≤ cRV`). Note `parseRVD [] = some 0`.
- Proofs of three of K8-35's four new callee specs: `Proof/.../k8s/etcd3/SetFeatures.lean`,
  `Proof/.../k8s/dist/{ended,itoa}.lean` (`itoa` over `strconv.Itoa.spec`). Not linked yet (with `RunStore`'s
  link). **`AwaitAccept` has no proof yet** (`net.DialTimeout`/`Conn.Close`/`time.Sleep`, nested loop).

**B2: STOP. `histCost xs ≤ 2^62` does not follow with `2^56` operations, whatever the server enforces per answer.**
`opCost x y = 7 + |decoded watch events| + |decoded list items|`. A list answer holds at most the store's objects
(the workload's four keys, `workloadKeys`, plus seeds), but **a watch answer is bounded by time, not count**:
`consume` (watch.go) collects every event the store's `Watch` delivers until `watchDuration`, and a watch from an
old `MinRV` replays every change since it; the API server (`Serve`, which runs `runWatch`) has no cap either. So
one answer can hold up to (writes so far) `≤ 2^56` events, and `histCost` up to `2^56·(11 + 2^56)`. The size half of
`HistOpOk` (successful lists' items decode) *is* enforced (the server answers with `encodeItems`), and its `PreRV`
half (`< 32` bytes) is `Gen`'s (`rvString` of a `w64`, ≤ 20 digits), not the server's; neither bounds the count.
`WellFormed` is therefore left at `2^60` (c1 alone buys nothing). What would close it, for comparison:
- **(a)** K9-18's step receipts (Perennial change, receipts through every loop): faithful, no program change, long.
- **(b)** K9-18's driver cap (stop recording after `N` ops, exit on an output decoding to `> M` elements):
  `histCost ≤ (7 + 2M)·N`; a change to the statement's program.
- **(c')** a per-answer cap in the store's server, `consume` stopping after `M` events (say `M = 32`, a real run's
  watch within `watchDuration` sees a handful), giving `storeDoOk` a size law `|decWEvents| ≤ M ∧ |decItems| ≤ K`
  (discharged by `Serve` as `OutRevsBelow`), and (c1)'s `< 2^56`: `histCost ≤ 2^56·(7 + M + K) ≤ 2^62` for
  `M + K ≤ 57`. A change to the server program (rule #8: coordinator), and it changes what a watch answer is (a
  watch with more than `M` events is cut short; the checker's model must accept a truncated stream).
- **(d)** no program change: restate `HistoryRevs`' premise over *distinct* revisions (its sorts take one entry per
  recorded revision, duplicates included; deduplicating per key before sorting bounds them by the store's
  revisions `< 2^61`): a change to `HistoryRevs`' Go code (etcd3, K9's) and proof.
Coordinator: pick one; (b) or (d) look cheapest.

**I1/I2 plan (not done beyond the lemmas above; no spec changed yet):**
- I2's helper posts gain `RevsFrom f c hasC x` := `(∀ q, parseRVD x.MinRV' = some q → uint.nat q ≤ max (uint.nat f)
  (cRV c hasC) + 200) ∧ (x.HasPreRV' = true → ∀ q, parseRVD x.PreRV' = some q → uint.nat q ≤ cRV c hasC)`:
  `genFrom.spec`, `genList.spec` (from `minRVL_le`, `withPreL_pre`), `genWatchFrom`/`genWatch` (its own clamp
  `c.RV ≥ 2^62 → hasC := false` only lowers `cRV`). B-free, so the single-process result is unaffected.
- I1: `cacheInv`'s maps carry `uint.nat ob.ResourceVersion' < B` (unary and watchers' map: `getW`'s post is
  `True` today, so its `(o, true)` needs the bound), `isCacheB c tbl B` with `isCache c tbl := isCacheB c tbl
  (2^64)` (an abbrev: single-process specs unchanged), `Record.spec` over `isCacheB` with the stored objects' bound
  (from `OutRevsBelow`, moved to etcd3's defs, name unchanged), `Seeded.NewCache`/`newCache`/`newWCache` start it.
- `Gen.spec`'s post over `isCacheB c tbl B`: `InRevsBelow (max (uint.nat f) B + 201) x y` from `RevsFrom` and the
  cache bound. Files: `Cache.lean`, `cache__{get,put,getW,putW}`, `newCache`, `newWCache`, `Seeded__NewCache`,
  `Record`, `Gen`, `genFrom`, `genList`, `genWatch(From)`, `Check` (≈ 1800 lines of proof touched).
- Then the vocab diff against `/shared/tmp/k8-27/tcb-after/`.

**Build of record**: `3fba94a208`, fk-lean1, exit 0, 0 errors (`k8s.all.TopLevelRobustness`, `k8s.etcd3.Results`,
`k8s.etcd3.SeedSharedLinked`, `k8s.dist.{StoreCheck,CheckShared,RunStore,ended,itoa}`, `k8s.etcd3.SetFeatures`,
`lintest.Link`; 12779 jobs; one `sorry` warning outside generated code, `RunStore.wp_proof`'s WIP; log
`/shared/tmp/k836-build2.log`). `etc/tier-check.py --check`: ok.
- **Next**: coordinator on B2 (a/b/c'/d); I1/I2 as planned above; `AwaitAccept`'s proof; `RunStore`'s proof from
  `CounterClock` on (with `genSpecB`: `Gen.spec`'s `x.Client' = id` and the bound give `addrs[in.Client]`) and its link.

## Handoff K8-37 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, no top-level statement or trusted text changed (rule #8). **One WIP
`sorry`**, unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).

**B2, coordinator decision (etcd-grove-03, recorded K8-37): option (a), step receipts, deferred to K10.** No Go
change, `WellFormed` stays at `2^60` (K8-36's scope note's "2^56" for the statement packet is undone: back to
`2^60`), no driver or server cap. `RunStore` was to take `histCost … ≤ 2^62` through one named premise in a defs
module (`histCostBound`, like `storeRevBound`), K10 discharging it from time receipts.

**K8-37: not added — every placement available today is a premise K10 cannot prove (STOP, coordinator).**
`storeRevBound` works because it bounds a value the premise's prover produces (the store's revision, each answer's
revisions: `storeDoOk`'s per-answer `OutRevsBelow`). `histCost` is a *sum over the run's history*, and the only
facts RunStore has of the history are `RunLin2.specChk`'s post: `opsIoOk S lops` (persistent: `ModelSpec.ioOk_pers`),
its length, `HistOk`, linearizability. A law of the form "`opsIoOk S lops` (and these facts) ⊢ `histCost ≤ 2^62`",
pure or Iris, persistent or one-shot, is false as soon as one answer is large (`opsIoOk` of a list holds of the list
with one entry repeated `N` times), so K10 could not prove it; a pure `∀ xs, … → histCost xs ≤ 2^62` is false
outright and would make `RunStore.spec` vacuous. A sum needs *linear* receipts, collected per operation:
- **The statement K10 proves (proposal):** `storeDoOk`'s answer post gains `⧗ (opCost x so.Out')` (one time receipt
  per recorded operation and per decoded element: the client's decode, inside `remote.Do`, takes a step per element;
  `wp_go_step_receipt'`); `RunStore.spec` gains `receiptBound GF ≤ 2 ^ 62` (adequacy's, as `threadBound`; the k8s
  specs already assume `ReceiptBoundLe GF (2^48)`) — or, one name: `histCostBound := 2 ^ 62` with
  `receiptBound GF ≤ histCostBound`. Then `[∗list] p ∈ xs, ⧗ (opCost p)` = `⧗ (histCost xs)` (`receipt_add`)
  and `receipt_lt` gives `histCost xs < receiptBound GF ≤ 2^62`.
- **What RunStore needs for it (not K10's, lintest's):** `RunLin2.specChk` (new, K8-29, only `RunStore` uses it) and
  `runClient.spec` carrying a per-operation linear payload `Pay : GoInterface → GoInterface → IProp GF` from the
  apply closure's post (`applySpec`'s, a variant `applySpecP`) to the post (`[∗list] o ∈ lops, Pay o.Input'
  o.Output'`): `runClient`'s loop keeps `[∗list]` of its ops' payloads, `RunLin2` joins the clients' (the final
  `lops` a permutation of the concatenation). `Pay := fun _ _ => emp` for `RunLin2.spec`'s users (unchanged).
- Why it follows from receipts: `Robust`'s step bound (fewer than `bound` steps) with `ReceiptBoundLe` fixes
  `receiptBound`; a machine cannot hold more than `receiptBound` distinct receipts (`receiptToks_nodup`), and each
  recorded element was paid by a distinct decode step.
Until decided, `RunStore.wp_proof`'s WIP `sorry` stays (the `HistoryRevs` call needs it).

**`AwaitAccept`: its spec was not provable; fixed (`20d5038e61`), proof not written.** `net.DialTimeout.spec`
takes an update that deposits the new connection's acceptor end at the address (`dial_rdl_au`, from the address's
`addrProto a P Q`, `GooseLang/Ext/Net/Proto.lean`); K8-35's spec had only `addrs ↦*□ addrsL`. Now
`AwaitAccept.spec` takes `∀ [NetProtoGS]` and `[∗list] a ∈ addrsL, ∃ P Q, addrProto a P Q`, and `RunStore.spec`
the same premise (premise table: **the API server machines' addresses' protocols, K10's**, from the store servers'
`svcAddr S a = addrProto a (reqP S a) (repP S)`). The proof to write: the range loop over `addrs` with an early
`return false` (inner `doFor` over `acceptTries`): `DialTimeout` with `dial_rdl_au` (and `addrTok_ok`/
`addrProto_tok` for `addrOk`; `et`/`ed` from `net`'s init, as `remote/Pkg.lean`'s `et_init`/`ed_init`), on success
`Conn.Close` as `remote/attempt.lean`'s failed-write branch (`sendTok_connIs`, `close_au`), on failure
`time.Sleep` (`mvccfull/runner__endEpoch.lean` takes `time.Sleep.spec`).

**I1/I2: not advanced** (K8-36's plan stands; the vocab diff waits for it). **`RunStore` from `CounterClock` on:
not advanced** (it needs B2's form at `HistoryRevs`, and `AwaitAccept`'s proof for the link).

**Build of record**: `20d5038e61`, fk-lean1, exit 0 (K8-36's targets plus `AwaitAccept`'s spec; 12779 jobs; one `sorry` warning outside generated code, `RunStore.wp_proof`'s WIP; log `/shared/tmp/k837-build.log`). `etc/tier-check.py --check`: ok.
- **Next**: coordinator on B2 (the proposal above: receipts in `storeDoOk`'s answer and a payload through
  `RunLin2.specChk`, or another placement); `AwaitAccept`'s proof; I1/I2 as K8-36 planned; then `RunStore`.

## Handoff K8-38 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom or top-level statement changed (rule #8). The Go program changed by
coordinator's decision (below). **One WIP `sorry`**, unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).

**B2, coordinator decision (etcd-grove-03, recorded K8-38): option (b), a driver cap.** Supersedes K8-37's (a)
(per-operation receipts threaded through lintest: too heavy). **Finding: the watch cap was already in the Go.**
etcd3's `consume` returns at `len(evs) >= maxEvents` (`maxEvents = 200`, the Kubernetes test's WatchConfig), as well
as at `watchDuration`; K8-36's "a watch answer is bounded by time, not count" was wrong. So `M = 200`, and `consume`
needs no change.
- **Go** (`76a0856fea`): `WellFormed` bounds `Clients·Ops + Watchers·WOps < 2^48` (was `2^60`); the per-factor
  guards (`n < 2^31`, `Ops, WOps < 2^29`: each product `< 2^60`, the sum `< 2^61`, no overflow) kept; a test case
  (`TestWellFormed`: `2^20·2^28` refused as "store workload bounds"). `go vet`, `go test` of `examples/k8s/dist`
  (risk tests included): ok. `etc/goose.py --project k8s-dist` changed only `WellFormed.impl` (and later `go:`
  line comments); `etc/goose.py --check --project k8s-dist`: clean.
- **Arithmetic:** `histCost xs = Σ opCost ≤ |xs|·(7 + 200 + K)` with `K` the decoded list items per answer;
  `|xs| < 2^48` (RunLin2's ops) gives `histCost < 2^62` for `K ≤ 2^14 − 207 = 16177` (margin: the store's objects
  under `/objs/` are the four workload keys and the two seeds).
- **Can the cap hide a checker failure?** No more than the Kubernetes test does: the cap is the test's own
  `maxEvents`, unchanged; it shortens what one watch answer records to a gap-free prefix (as the timer does), and
  the checker validates what was recorded; a fault visible only after a watch's 200th event is missed by that
  answer, as upstream. `WellFormed`'s tighter bound only refuses deployments of `≥ 2^48` operations.
- **Lean** (`534ce0fb27`): `consume.spec`'s post gains `⌜rs.length ≤ 200⌝` (proof: loop invariant
  `rs.length < 200`, the `maxEvents` branch's test); `watchEvents` takes it (`%Hlen200`, not yet in its post).
  `RunStore.spec`'s op premise is `< 2^48` (K12 from `WellFormed`).
- **Not covered by the cap (write-up, coordinator):**
  1. **List items (`K`).** `opCost` counts a successful list's decoded items; a list with `Limit = 0` answers every
     object in scope, and nothing bounds the count: not `storeDoOk`, not `k8setcd3S`'s `ioOk`, not `pMF`'s step
     as far as RunStore can see. Options: (i) a size law in `storeDoOk` beside `OutRevsBelow`, `OutSizeOk x y :=
     |decWEvents| ≤ 200 ∧ |decItems| ≤ K`, K10 discharging the watch half from `Serve.spec` (carry `consume`'s bound
     through `watchEvents`/`runWatch`/`Serve` posts) and the list half from the store's keys under `/objs/` (the
     driver's six, if no other writer uses the prefix); (ii) a pure lemma from `Linearizable (pMF g0 decOp) h`
     if the model's list step pins the items to the state (keys ⊆ seeds ∪ `wkKeysL`, `InOk`); (iii) a Go cap on
     lists (`genList` always sets `Limit ≤ 16`): a change outside `consume`/`WellFormed`, coordinator.
  2. **`HistOpOk`'s two halves**: `x.PreRV'.length < 32` is `Gen`'s (`rvString` of a `w64`, ≤ 20 digits: extend
     I2's `RevsFrom` post with it, into RunStore's `ioOk`); a successful list's items decode is the server's
     (`encodeItems`): a third conjunct of (i)'s `OutSizeOk`, K10's from `Serve.spec`.
  The watch half alone does not close `histCost ≤ 2^62`; `RunStore.wp_proof`'s `HistoryRevs` call waits for 1–2.

**Not advanced:** I1/I2 (K8-36's plan stands; vocab diff after), `AwaitAccept`'s proof (K8-37's plan), `RunStore`
from `CounterClock` on.

**Build of record**: `534ce0fb27`, fk-lean1, exit 0, 0 errors (K8-37's targets; 12779 jobs; one `sorry` warning
outside generated code, `RunStore.wp_proof`'s WIP; log `/shared/tmp/k838-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: coordinator on B2's list half and `HistOpOk` (1–2 above: (i), (ii) or (iii)); I1/I2 as K8-36 planned,
  then the vocab diff; `AwaitAccept`'s proof; `RunStore` from `CounterClock` on and its link.

## K8-39 task A: the list-item bound `K` and `HistOpOk` (scope only, no Lean; coordinator decides)

**Facts read** (`examples/k8s/etcd3/k8setcd3.go`, `export.go`; `MDefs.lean`, `SharedSem.lean`, `RunLin2Chk.lean`):
- `Gen` draws keys from `workloadKeys()` only (`genFrom`'s `keys[ki]`): `InOk x` (in `GenIn`, hence in
  `k8setcd3S.ioOk`'s `GenInA`) has `x.Key' ∈ wkKeysL` (4 keys). Lists scan `/objs/…` (`InOk`: `"/objs/" <+:
  x.ListKey'`), so a list sees every key under `/registry/objs/`. `SeedShared` puts two more (`ns-1/pod-1`,
  `ns-2/pod-2`). Six keys in all, if nothing else writes under the prefix.
- **`NoForeign` does not help:** it is checked *after* `HistoryRevs` and `CheckShared` (and only selects the
  "model only" verdict); it is about foreign *revisions*, not keys. Foreign writers (compactors, other
  workloads) write *outside* the prefix (`export.go:132`).
- **The model keeps it to six:** `SSilent.foreign` (`foreignL`) keeps the store's items; items change only by
  `kSpec` writes of inputs in the history (pending ones too), all `InOk`. `RunLin2.specChk`'s post has
  `Linearizable S.M (histOf lops)` with `S = k8setcd3S g0`, known **before** `HistoryRevs` runs.
- **`HistoryRevs` decodes items only for `Kind = KList ∧ Err = ENone`** (and events only for `KWatch ∧ !WFailed`),
  but `opCost` counts `decItemRVsL y.Items'` of every output: an `EOther` answer's `Items'` is not pinned by the
  model (`ansOf` → `.err`) nor by `rawOk`, so `opCost` as defined charges bytes no one bounds.

| option | sound? | cost | who |
|---|---|---|---|
| (1) size law `\|decItems\| ≤ K` in `storeDoOk` | yes as a law; but K10 cannot prove it from `Serve` alone: the count is the store's keys under the prefix, a fact of the *run's* state (`libState`'s `S` is arbitrary in the atomic update), so K10 would need the same six-key invariant | statement-side law + K10 invariant over all writers of etcd | K10, and a cross-machine key-set invariant |
| (2) lemma from linearizability + model | yes: reachable configs of `pM (kSpec g0)` keep keys ⊆ seeds ∪ `wkKeysL`, no duplicates (`foreignL` keeps items; writes are `InOk` inputs); an ok list's `y` is the model's answer (`plainOut`), `Items' = encItemsL os`, `os` a sub-list of ≤ 6 items | pure Lean, this branch: a reachable-config invariant over `kSpec`'s steps (create/delete/update; lists/gets/watches keep), a lemma from `Linearizable` to "each ok output is a step from a reachable config"; plus (4) | this branch (RunStore side) |
| (3) Go cap | `genList` always `Limit ≥ 1`: needs K10 to prove the server honors `Limit` (same proof size), changes the workload (upstream's 70% unlimited lists). A `panic` on `> K` items in `apply`: the proof must still show it never fires (= (2)). An `os.Exit`: sound, cheap, but hides a fault (`etc/exit-check.py`: checkers panic) | Go change to the statement's program (rule #8) | coordinator |
| (4) tighten `opCost` to what `HistoryRevs` decodes | yes: `opCost x y := 7 + (if Kind=5 ∧ ¬WFailed then events) + (if Kind=4 ∧ Err=0 then items)` (it bounds the maps `HistoryRevs` builds, which skip the rest); a defs change in `HistRevsDefs.lean` and `HistoryRevs`' proof, not statement vocabulary (to check with the vocab diff) | small, needed by (2) anyway | this branch |

**Recommendation: (4) + (2).** No program change and nothing for K10: `K = 6 ≤ 16177`. To verify first: that
`linkv.pM`'s `.ok y` step pins `plainOut y` (so `Items'`) to the model's answer.

**`HistOpOk`:**
- `x.PreRV'.length < rvPatL.length`: `Gen`'s (`rvString` of a `w64`, ≤ 20 digits, or empty). Extend I2's `RevsFrom`
  post with it; it reaches `lops` through lintest's `inOk` (`genSpecB gen inOk n`) or a RunStore-local `S` whose
  `ioOk` adds it (`specChk` takes `S` with `∀ h, Linearizable S.M h → Linearizable Sc.M h`). This branch, small.
- Ok lists' items decode: also from (2): an ok list's `Items' = encItemsL os` decodes; `Items'.length < 2^64` from
  the Go slice (or `os`' sizes: ≤ 6 items of bounded fields). No `Serve` law needed. Fallback, if (2) is refused:
  a `storeDoOk` law `OutItemsOk x y := x.Kind' = 4 → y.Err' = 0 → (decItemRVsL y.Items').isSome ∧ …`, K10's from
  `Serve` (`encodeItems`), which still leaves `K` to (1) or (3).

## Handoff K8-39 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **One WIP `sorry`**,
unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it). Stopped at the context limit (coordinator).

**Task A** (`258f28f2da`, section "K8-39 task A" above): the table of options for `K` and `HistOpOk`. **Recommendation:
(4) + (2)**: tighten `opCost` to what `HistoryRevs` decodes (items only for ok lists, events only for unfailed watches),
then bound ok lists by the model: `Linearizable (k8setcd3S g0).M (histOf lops)` (in `RunLin2.specChk`'s post, before
`HistoryRevs`) and a reachable-config invariant (keys ⊆ seeds ∪ `wkKeysL`, foreign steps keep items) give `K = 6`. No
program change, nothing for K10. `PreRV` length: `Gen`'s post (extend `RevsFrom`), into RunStore's `ioOk`. To check
first: that `linkv.pM`'s `.ok y` step pins `plainOut y`.

**Task B, I2 helpers done** (`9ccf0795bf`): `Calls.lean` gains `RevsFrom f c hasC x` (K8-36's plan), `revsFrom_lit`,
`parseRVD_nil_le`, `parseRVD_rvStr_le`, `flooredL_leB`, `withPreL_revsPre`. Posts: `genFrom.spec`, `genWatchFrom.spec`,
`genWatch.spec` gain `RevsFrom f c hasC x`; `genList.spec` gains `y.PreRV' = x.PreRV' ∧ y.HasPreRV' = x.HasPreRV'`
and the `MinRV` bound. Proofs updated (`genList`'s `LK`/`LKf`, `genWatchFrom`'s `WK5` carry `HasPreRV'`/`PreRV'`); `Gen`'s
proof adjusted, `Gen.spec` unchanged.
**Not done:** I1 (the cache bound `B`: `isCacheB`, `Record` from `OutRevsBelow`, `newCache`/`newWCache`/`NewCache`),
`Gen.spec`'s `InRevsBelow (max f B + 201)` post, and the vocab diff (no statement vocabulary touched yet: only
helper specs below `Gen.spec`). `AwaitAccept`'s proof and `RunStore` from `CounterClock` on: not advanced.

**Build of record**: `9ccf0795bf`, fk-lean1, exit 0, 0 errors (K8-38's targets; 12779 jobs; log
`/shared/tmp/k839-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: coordinator on task A; I1 and `Gen.spec`'s post per K8-36's plan, then the vocab diff; `AwaitAccept`; `RunStore`.

## Handoff K8-40 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **One WIP `sorry`**,
unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).

**Coordinator decision on the list bound `K` (K8-39 task A): (4) + (2).** Recorded here and in the premise table below.
- **(4) done** (`dafdb8c223`): `opCost` (`HistRevsDefs.lean`) and `insL` (`HistoryRevs.lean`) charge events only for
  `Kind = 5 ∧ ¬WFailed` and items only for `Kind = 4 ∧ Err = 0` (what `HistoryRevs` decodes). Neither `opCost` nor
  `histCost` is on `lean` (branch-local), so changed in place, no variant. `HistoryRevs`' proof adjusted (three
  membership steps: `(iterate 7 right); exact …`). **Vocab diff** (`etc/theorem-tcb.py` on `k8s_robust_single_process`
  and `k8s_authz_robust`, `/shared/tmp/k8-40/tcb-after/` against `/shared/tmp/k8-27/tcb-after/`): `diff -r` **empty**.
- **(2) done** (`dafdb8c223`, new defs module `Proof/.../k8s/dist/ListBound.lean`, no `sorry`). Checked first: the model's
  ok step does fix the items: `decOp` answers `.ok (plainOut y)` (`Items'` kept), `PStep.ok` answers `(kstepL x c.st).2`
  = `mlistL x c.st` for a list (not an observation: `isObs` is `Kind = 5`), whose `Err' = 0` answers are `listOutL`'s
  `encItemsL s.items.reverse` (`s` the loop over the read store's items in scope; the read store is `h.st` or a past
  one, `histAtL`). The invariant: `CfgIn K c` (the store and every past store `StoreIn K`: keys `Nodup` and ⊆ `K`;
  pending writes `WriteIn K`), kept by `SSilent` (pending applies, perms, foreign revisions) and `PStep`
  (`setItemL_in`: `setItem`'s sorted insert keeps keys `Nodup`; `delItemL_in`). Result:
  `lin_list_items (hg0 : HStIn K g0) (hops : OpsIn K h) (hlin : Linearizable (pMF g0 decOp) h) (hop : op ∈ h)
  (hd : decOp op.val = some (x, .ok y)) (hk : x.Kind' = W64 4) (he : y.Err' = W64 0) :
  ∃ os, y.Items' = encItemsL os ∧ os.length ≤ K.length`. Generic in `K`; the instance `K = seeds ++ wkKeysL` (6 keys,
  `K ≤ 16177` is all the bound needs) and `OpsIn` (from `ioOk`'s `GenInA`: `InOk`'s `Key' ∈ wkKeysL`) are RunStore's.
  Note: `lin_list_items` is over `pMF g0 decOp` (RunStore's `S`, with foreign revisions), as K8-35 planned.
- **Not yet**: ok-list *decoding* (`HistOpOk`'s `(decItemRVsL (encItemsL os)).isSome ∧ length < 2^64`):
  `decItemRVsL_encItemsL` takes the decodability as a premise; it needs field-size facts of the stored objects
  (another reachable-config conjunct in `CfgIn`, or a lemma that `encItemsL` always decodes). `PreRV` length:
  `Gen`'s post, still to add (I2).

**Premise table (`RunStore.spec`), K8-40**: the list-item bound `K` of `histCost ≤ 2^62` is **discharged on this branch**
(decision (4) + (2): `opCost` tightened, `lin_list_items` with `K = 6`); no `Serve` law, no Go change, nothing for K10.

**Not done** (context): I1 (`isCacheB`, `Record` from `OutRevsBelow`, `newCache`/`newWCache`/`NewCache`), I2's `Gen.spec`
post `InRevsBelow (max f B + 201)` (and `PreRV'.length < rvPatL.length` in it), `HistoryRevs` in `RunStore`'s proof.

**Build of record**: `dafdb8c223`, fk-lean1, exit 0, 0 errors (K8-39's 11 targets + `k8s.dist.ListBound`; 12780 jobs; log
`/shared/tmp/k840-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: I1; I2 (`Gen.spec`'s post, with the `PreRV` length); the decodability of ok lists' items (above); the vocab
  diff after I2 (it touches `Gen.spec`, statement-adjacent); `AwaitAccept`; `RunStore` (`lin_list_items` with
  `K = seeds ++ wkKeysL`, `histCost` bound from `|xs| < 2^48`).

## Handoff K8-41 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **One WIP `sorry`**,
unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).

- **I1 done** (`fe66878f91`): `cacheInv c tbl B` keeps every object of both maps (unary and watchers') below `B`
  (`mapRVsBelow`, `Cache.lean`); `isCacheB c tbl B`, `isCache c tbl := isCacheB c tbl (2^64)` (abbrev: `Apply.spec`
  unchanged). `cache.{get,getW}` give the bound, `cache.{put,putW}` take it (a Lean premise), `newCache`/`newWCache`/
  `Seeded.NewCache` start at any `B`, `Record.spec` takes `OutRevsBelow B x y`. `OutRevsBelow`/`InRevsBelow` moved
  from `k8s.dist.RunStoreDefs` to `k8s.etcd3.Calls` (names unchanged; `RunStoreDefs` opens `k8s_etcd3`).
  **Contract change (internal, `storeDoOk`'s post, discharged by the API server side / K10):** `OutRevsBelow`'s watch
  half now bounds every decoded event's object but an error's (`e.t ≠ 4`, was `e.t < 4`): `Record` caches
  `lastObj`'s, which skips only types 4 and 5, and decoded types reach 255; a server's events are `toWEvL`'s (types
  0-3 carry the store's objects, 5 the zero object), so it is no harder to discharge. `revsBelow_of` adjusted.
  `RunStore` builds its cache at `B = storeRevBound`.
- **I2 done** (`9adb740f84`): `RevsFrom` gains `x.PreRV'.length ≤ 8` (`withPreL_preLen`, `rvStr_length`;
  `genWatchFrom`'s `WK5` keeps `PreRV' = []`); `Gen.spec` is over `isCacheB c tbl B` and its post adds
  `⌜(∀ y, InRevsBelow (max (uint.nat f) B + 201) x y) ∧ x.PreRV'.length ≤ 8⌝` (`inRevsBelow_of_revsFrom`).
  With `f = r2 < 2^61`, `B = 2^61`: below `2^62` (`revsBelow_of`'s input half); `8 < rvPatL.length` (33).
  **Vocab diff** (`etc/theorem-tcb.py` on `k8s_robust_single_process`, `k8s_authz_robust`, `/shared/tmp/k8-41/tcb-after/`
  against `/shared/tmp/k8-27/tcb-after/`): `diff -r` **empty**.
- **Item 3 (ok-list decoding), half done** (`970ddc940a`, `ListBound.lean`, no `sorry`, no new premise or law):
  `lin_list_fit (hg0 : HStFit g0) (hops : OpsFit h) (hlin) (hop) (hd) (hk : Kind 4) (he : Err 0) :
  ∃ os, y.Items' = encItemsL os ∧ ∀ o ∈ os, ObjFit o` (`ObjFit o := fitsD o ∧ o.Value'.length ≤ 2^20`; `WriteFit x`:
  a write's key halves (`splitKeyL`), UID, node, app `< 256`, value `≤ 2^20`, i.e. `GenIn`'s `InOk` + `Val'` bound
  + `splitKeyL` of a `wkKeysL` key). Same route as `lin_list_items` (objects only ever come from writes and seeds).
  **Left for item 3** (pure, no premise): (a) one `os` with both `length ≤ K.length` and `ObjFit`: run the two
  invariants together (`run_inv` with `SetIn K S ∧ SetFit S`, `mlistL_items`+`mlistL_fit` merged), or prove
  `encItemsL` injective; (b) `decItemRVsL_encItemsL_isSome (hl : (encItemsL os).length < 2^64) (hf : ∀ o ∈ os, fitsD o)`
  beside `decItemRVsL_encItemsL` (`HistRevsDefs.lean`): its proof's prelude through `hunf`, then
  `rw [he', decodeD_encode tagV1 (Or.inl rfl) o (hf o _)]`, `Option.isSome_map`, `ih`; (c) `(encItemsL os).length`
  from `ObjFit` (`encodeWith`'s length from the fields' and value's) and `os.length ≤ 6`: far below `2^64`.
  In `RunStore`: `HStFit (seedSharedL r1 r2)` by `simp`/`decide` on the seeds, `OpsFit` from `ioOk`'s `GenInA`.
- **Item 4** (`HistoryRevs` in `RunStore`'s proof, `K = 6`): not started (RunStore's proof is WIP from
  `CounterClock` on).

**Build of record**: `970ddc940a`, fk-lean1, exit 0, 0 errors (K8-40's 12 targets; 12780 jobs; logs
`/shared/tmp/k841-build{1,2,3}.log`). `etc/tier-check.py --check`: ok.
- **Next**: item 3's (a)-(c); `AwaitAccept`; `RunStore` (I1/I2's `Gen`/`Record` posts give `RevsBelow` per op through
  `revsBelow_of`; `lin_list_items`/`lin_list_fit` for `HistoryRevs`).

## Handoff K8-42 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **One WIP `sorry`**,
unchanged: `RunStore.wp_proof` (no `Link`/`Results` reaches it).

- **Coordinator decision (etcd-grove-03), recorded**: `OutRevsBelow`'s watch half bounds every event but an error's
  (`e.t ≠ 4`), accepted. The K10 discharger row (table after "Handoff K8-34"-era decisions, `storeDoOk`'s
  `OutRevsBelow` row) now reads: a server's events have types 0–3 (the store's objects) and 5 (the zero object), all
  from the store at revisions `< storeRevBound`.
- **Item 3 done** (`274738a67d`, pure, no premise or law): `decItemRVsL_encItemsL_isSome` (`HistRevsDefs.lean`: items
  whose fields fit decode); in `ListBound.lean`: `mlistL_itemsFit`/`lin_list_itemsFit` (one `os`, both
  `os.length ≤ K.length` and `ObjFit`: the two invariants run together), `encItemL_length_fit`,
  `encItemsL_length_fit` (`≤ os.length * (24 + 5*255 + 2^20)`), `lin_list_decodes` (`K.length ≤ 6` → decodes, `< 2^64`).
- **Item 4, pure half done** (`79f5b3be22`, `ListBound.lean`): **K is `wkKeysL` (four keys; the seeds' `kA`, `kB`
  are among them)**, under the `≤ 6` budget. `seedSharedL_in`/`seedSharedL_fit` (any `r1 r2`), `writeIn_of_genInA`/
  `writeFit_of_genInA` (so `OpsIn wkKeysL`/`OpsFit` from per-op `GenInA`), `lin_hist_lists` (over `histOf lops`,
  `HistoryRevs.spec`'s `Forall₂`: the list half of `HistOpOk` and `≤ K.length` decoded items; needs the `etcd3`
  `Assumptions`/`sem` for `decOp_box`), `histCost_le`, **`historyRevs_premises`**: `xs.length < 2^48`, `PreRV' ≤ 8`,
  `≤ 200` decoded events per unfailed watch, and `lin_hist_lists`' facts give `∀ p, HistOpOk` and `histCost ≤ 2^62`
  (per-op cost `≤ 213`).
- **Open (for `RunStore`'s `HistoryRevs` step)**: (i) RunLin2's post gives only `opsIoOk S lops`: the `S` of
  `RunStore` must carry per op `GenInA x`, `x.PreRV'.length ≤ 8` (from `Gen`'s post via `inOk`), and (ii) **a decoded-event
  bound `≤ 200`** per unfailed watch answer, which nothing gives yet: `consume` returns `≤ 200` events, but the dist
  answer comes over the codec from `storeDoOk`. Proposal: add `⌜x.Kind' = W64 5 → so.Out'.WFailed' = false →
  ((decWEventsL so.Out'.WEvents').getD []).length ≤ 200⌝` to `storeDoOk`'s post (internal contract, K10: the server's
  answer is `consume`'s, encoded). **Coordinator's call** before Lean. (iii) `xs.length < 2^48` from RunLin2's count
  (`lops.length = Clients·Ops + Watchers·WOps < 2^48`).
- **RunStore's proof**: still at `AcceptAll` (no new steps; context budget). Next there: `CounterClock`, then
  `RunLin2.specChk` (the `apply` closure's `applySpec` over `storeDoOk`, `gen` with `genSpecB`), then `HistoryRevs`
  with `historyRevs_premises` + `lin_hist_lists (K := wkKeysL)` + `seedSharedL_in/_fit`.

**Build of record**: `79f5b3be22`, fk-lean1, exit 0 (K8-41's 12 targets; logs `/shared/tmp/k842-build{1,2}.log`). `etc/tier-check.py
--check`: ok.

## Handoff K8-43 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **WIP `sorry`s**, all
in `RunStore.wp_proof` (no `Link`/`Results` reaches it): the `apply` closure, the `gen` closure, the tail after `RunLin2`.

- **Watch bound, coordinator decision (etcd-grove-03), recorded**: the recorded watch answer is the **API server's**
  `consume` (the client's `apply` closure only calls `remote.Do`; the events come from `etcd3.Serve` → `runWatch` →
  `watchEvents` → `consume` on the server). So the bound is a contract post: `storeDoOk`'s post gains `⌜x.Kind' = W64 5 →
  so.Out'.WFailed' = false → ((decWEventsL so.Out'.WEvents').getD []).length ≤ 200⌝` (`7a7eeb247d`); discharger K10,
  "`Serve` via `consume.spec`" (K8-38's `rs.length ≤ 200`, carried through `watchEvents`/`runWatch`/`Serve` and the
  codec). Premise table: new row.
- **Spec defect found and fixed** (`412f19b7bf`, ledger entry 2026-11-28 "`RunLin2.specChk`'s post"; **for coordinator
  review**): `specChk` gave the slice only under `r = Ok`, but `RunLin2` returns `nil` otherwise and `RunStore` ignores `r`
  (timeout `CheckTimeout = 5m`), passing `lops` on. The post is now `∃ lops, lsl ↦* lops ∗ opsIoOk S lops ∗ ⌜(r = Ok →
  |lops| = …) ∧ |lops| ≤ … ∧ Linearizable S.M (histOf lops) ∧ HistOk lops⌝`; `RunLin2.wp_proofChk` re-proved (non-`Ok`:
  `lops = []`). Only `RunStore` uses `specChk`.
- **RunStore** (`b681c19baf`, WIP): in `RunStore.lean`, `k8sdistClockN` (+ disjointness), `acceptS_lin`, **`distS g0`**
  (the clients' `ModelSpec`: `M = pMF g0 decOp`, ioOk = `k8setcd3S g0`'s ∗ `⌜∃ x y, boxIn/boxOut ∧ RevsBelow x y ∧
  PreRV' ≤ 8 ∧ ≤ 200 events⌝`), **`inOkD c g0 n`** (`gen`'s promise: `GenInA`, `FloorOk g0.st.rv`, `0 ≤ Client' < n`,
  `InRevsBelow (2^62)`, `PreRV' ≤ 8`, `cachedIn`). Proof: `CounterClock` done; `RunLin2.specChk` applied with
  `Sc = acceptS`, `isModel` and the clock/`libState` framed. **Left**: (a) the `apply` closure's `applySpec` over `Hdo`:
  its subgoal has only persistent context, so **before** `wp_apply wp_Run` persist `addrs`/`codec`/`tbl` pointsto and put
  `past`/`pinned`/`rawLost` in invariants (`ownInt64`/`ownBool` from `zero_val`: as `mvccfull/OpenLemmas`'
  `ownInt64_of_zero`, `etcd3/InitLinked`'s `ownBool`; `sync.atomic.Int64.wp_Add` etc. are Perennial's); the post's
  `distS` ioOk: `revsBelow_of` (`OutRevsBelow` from `Hdo`, `InRevsBelow` from `inOkD`) and the new 200 bound; (b) `gen`:
  `Gen.spec` with `f = sd.st0'.rv'` (`Hs0rv`, `Hg0rv`: `= r2 < 2^61`), `InRevsBelow (max f B + 201)` weakened to `2^62`
  (`B = storeRevBound`), `x.Client' = id < clients + watchers ≤ |addrsL|` (`hlen`); (c) after `RunLin2`: `Hio`
  (`opsIoOk (distS …) lops`) gives the `Forall₂` `xs` and per-op facts, `Hl` the count (`< 2^48`) and `Linearizable`;
  then `historyRevs_premises` + `lin_hist_lists (K := wkKeysL)` + `seedSharedL_in/_fit` for `HistoryRevs`, then the
  observer's `History`, `CheckShared`.
- **Link**: `RunStore.wp_proof` will need the atomics' specs (or Perennial's proved `sync.atomic.*.wp_*` used directly,
  as `mvccfull` does).

**Build of record**: `b681c19baf`, fk-lean1, exit 0, 0 errors (K8-42's 12 targets; one `sorry` warning outside generated code, `RunStore.wp_proof`'s WIP; log `/shared/tmp/k843-build1.log`). `etc/tier-check.py --check`: ok.
- **Next**: (a), (b), (c) above, in that order; then `RunStore`'s link.

## Handoff K8-44 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **WIP `sorry`**: one,
in `RunStore.wp_proof` (no `Link`/`Results` reaches it): the tail after `RunLin2`.

- **Coordinator decisions (etcd-grove-03), recorded**: K8-43's `RunLin2.specChk` post fix (covers every case, empty unless
  `Ok`) is **accepted** (internal; `RunStore` its only user). The watch bound in `storeDoOk`, discharged by "`Serve` via
  `consume.spec`", is **accepted**.
- **Done** (`RunStore.lean`): (1) `addrs`/`codec`/`tbl` persisted; `past`/`pinned`/`rawLost` each in an invariant under
  `k8sdistAtomN` (plain ownership, `ownInt64_zero`/`ownBool_zero`), with local triples `wp_Int64_Add_inv`,
  `wp_Int64_Load_inv`, `wp_Bool_Store_inv`, `wp_Bool_Load_inv` over Perennial's `sync.atomic.*.wp_*` (imports
  `Perennial.Proof.sync.atomic.Link`, base tier); (2) the `gen` closure from `Gen.spec`; (3) the `apply` closure
  (`applySpec` over `Hdo`: AU passed through, `PastRead`/`PinnedRead` + counter adds, `Record`, `rawLost`, post via
  `revsBelow_of`).
- **Spec defect found and fixed** (ledger 2026-11-28 "`storeDoOk`"; **for coordinator review**): `storeDoOk`'s triple was
  of `remote.Do(…, #StoreAttempt)`, but `StoreAttempt` is already a `val` and `#` is `intoVal` (not the identity), so it
  was about a call the closure never makes. Now `(Val StoreAttempt)`. No discharger existed yet.
- **Left**: (c) after `RunLin2`: `HistoryRevs` via `historyRevs_premises` + `lin_hist_lists (K := wkKeysL)` +
  `seedSharedL_in/_fit`. **Caution**: `lin_hist_lists` needs `OpsIn wkKeysL`/`OpsFit` of `histOf lops`, i.e. `GenInA`
  of every recorded input; `distS.ioOk` does not carry `GenInA` (only `inOkD` does). Check whether `k8setcd3S`'s ioOk
  gives it; otherwise add `GenInA x` to `distS`'s ioOk pure part (the `apply` closure has `hga` at hand, a one-line
  change in its post). Then the observer's `History`, `CheckShared`; then `RunStore`'s link (it now also uses
  Perennial's atomics directly, no new hypotheses).

**Build of record**: `7a333e1e21` + this note, fk-lean1, exit 0 (K8-42's 12 targets; one `sorry` warning in k8s/dist,
`RunStore.wp_proof`'s WIP; log `/shared/tmp/k844-build1.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-45 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No axiom, top-level statement, trusted text or Go changed (rule #8). **WIP `sorry`**: one,
in `RunStore.wp_proof` (no `Link`/`Results` reaches it): right after the `HistoryRevs` call.

- **Coordinator decisions (etcd-grove-03), recorded**: `storeDoOk`'s `remote.Do(…, StoreAttempt)` fix (no `#`) is
  **accepted**; nothing discharges it yet. **`GenInA`**: approved to add `GenInA x` to `distS`'s `ioOk` if
  `k8setcd3S`'s does not supply it. **Not needed**: `k8setcd3S`'s `ioOk` carries `GenInA x`; `distS_opsIoOk_pure`
  joins it with `distS`'s own pure part (`Input_intoVal_inj` identifies the two boxed inputs). `distS` unchanged.
- **Done** (`RunStore.lean`): the `comp` string (atomic loads, `itoa`, `wp_join`); the observer's `History`
  (`wp_join` over `lsl ↦* lops ∗ obs_ptr ↦ obs`); `HistoryRevs` via `distS_opsIoOk_pure`, `exists_boxed_xs` (the
  boxed `xs`), `opsInFit_of_boxed` (`OpsIn wkKeysL`/`OpsFit`), `lin_hist_lists` and `historyRevs_premises`.
- **Blocked: `CheckShared`** (ledger 2026-11-28 "`HistoryRevs` / `CheckShared`: `RevsLBelow`", **for coordinator
  decision**): its premise `RevsLBelow R` (every revision of `R`, `byKey`/`fastByKey` included, below `2^62`) does
  not follow from `HistoryRevs.spec`'s post (only `AnchorsOk` and nonzero anchors). Proposed: `HistoryRevs`' post
  adds "every revision of `R` is one recorded for some operation" (exact `recL`, export.go:219-264; the proof's
  `allSt` tracks the coarser `insL` already), and a per-operation bound on `recL`; the one revision no spec bounds is
  `rvOfMsg(out.ErrMsg)` for a message not of `preMsgL` form: add it to `storeDoOk`'s `OutRevsBelow` (undischarged)
  or to `distS`'s `ioOk`. The rest of the bound: `inOkD`'s `∀ y, InRevsBelow` (unconditional, pick `y`), `Gen`'s
  cached-object bound, `OutRevsBelow`. Then `CheckShared` (its other premises are at hand: `Hwf`,
  `seedSharedL_*`, `HistOk` from `Hl`, `RevsBelow` from `Hops`, `seeded`/`Hh0`/`Hhs` to persist) and
  `storeLin_shared`; then `FailureFree`, `NoForeign`, `RealCheck` + `storeLin_real`.

**Build of record**: `bef1089d9d` (this note's first version), fk-lean1, exit 0, 0 errors (K8-42's 12 targets,
`/shared/tmp/k841-targets.txt`; one `sorry` warning in k8s/dist, `RunStore.wp_proof`'s WIP; log
`/shared/tmp/k845-build1.log`). `etc/tier-check.py --check`: ok.

## Handoff K8-46 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28`. No Lean change committed (stopped at the context limit before a check came back):
the branch is K8-45's build of record (`bef1089d9d`, Lean unchanged since). No axiom, top-level statement, trusted
text or Go changed (rule #8).

- **Coordinator decision (etcd-grove-03), recorded** (ledger 2026-11-28 "`HistoryRevs` / `CheckShared`: `RevsLBelow`",
  premise table's `OutRevsBelow` row): `HistoryRevs.spec`'s post gains `RevsLBelow R`; `rvOfMsg(out.ErrMsg)`'s bound
  goes into `storeDoOk`'s `OutRevsBelow`.
- **Drafted** (`etc/lean-check.py` of `HistoryRevs.lean` with the patch: 0 errors, the `sorry`s only; the fk-lean1
  worktree still holds the patched files, uncommitted): `/shared/tmp/k846-wip.patch` (`git apply` on this branch): `RecBelow` in `HistRevsDefs`
  (premise of `HistoryRevs.spec`, post `∧ RevsLBelow R`, `SharedModelDefs` imported by the spec); `OutRevsBelow`
  (`Calls.lean`, now importing `HistRevsDefs`) gains `rvOfMsgL y.ErrMsg' < B` and the decoded items' bound (**ask
  the coordinator** to confirm the items half, ledger); `HistoryRevs.wp_proof`: `S` becomes `uint.nat v < 2^62 ∧ v ∈
  flatMap insL`, `hrc := Hrec _ …` per operation, 11 `sorry -- BOUND` at the `Hnum'`/`Hobj'` sites (each: the
  matching `hrc` conjunct with the branch's facts), the anchors' bound done (`hSB`), `byKey`/`fastByKey` `sorry`:
  carry `∀ v ∈ Lb, S v` (and `Lf`) in the inner loop, keep `wp_Sort`'s `Perm` (now `-`), and give `slOwn` a `⌜∀ v ∈
  L, S v⌝` so `slOwn_choose` yields the bound of `fb`/`ff`. The patch's `sorry`s are in a linked proof: never commit
  them; finish, then `RunStore`'s call (`RecBelow` from `InRevsBelow`, the cached bound, `OutRevsBelow`).
- **Then**: the vocab diff (`k8s_robust_single_process`, `k8s_authz_robust` vs `/shared/tmp/k8-27/tcb-after/`; must
  be empty), `CheckShared` + `storeLin_shared`, then `FailureFree`, `NoForeign`, `RealCheck` + `storeLin_real`.

## Handoff K8-47 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` @ the commit of this handoff; build of record `5d1b5287c1` (fk-lean1, targets
`k8s.all.TopLevelRobustness`, `k8s.dist.RunStore`, `k8s.etcd3.Results`, `k8s.etcd3.SeedSharedLinked`: built; the only
`sorry` is `RunStore.wp_proof`'s, K8-45's, reached by no Link/Results). `etc/tier-check.py --check` passes. No axiom,
top-level statement, trusted text or Go changed (rule #8).

- **Coordinator decisions (etcd-grove-03), recorded** (ledger "`HistoryRevs` / `CheckShared`: `RevsLBelow`", K8-47
  decision): `OutRevsBelow` bounds a list's items as `decItemRVsL` decodes them (discharger `Serve` + K10's store bound,
  as for the error message): confirmed. `HistoryRevs.spec`'s premise `RecBelow`: accepted (`RunStore` supplies it).
- **Done** (`89ec2b621e`, `5d1b5287c1`): `HistoryRevs.wp_proof` with no `sorry`: premise `∀ p ∈ xs, RecBelow (2^62)`,
  post `∧ RevsLBelow R` (the 11 record sites from `RecBelow`; `byKey`/`fastByKey` via `slOwn`'s `⌜∀ v ∈ L, v < 2^62⌝`,
  the inner loop's `HLbS`/`HLfS` and `slices.Sort`'s `Perm`, `slOwn_choose` giving the bound). `OutRevsBelow` gains
  `rvOfMsgL` and the decoded items. `Gen.spec`'s post gains the cached object's bound (ledger "`k8s_etcd3.Gen.spec`").
  `Seeded.NoForeign.spec` takes `RecBelow` too (ledger "`Seeded.NoForeign.spec`"). `RunStore`: `recBelow_of`
  (`RunStoreDefs`), carried by `inOkD`, `distS`'s `ioOk` and `DistOpOk` (last conjunct), passed to `HistoryRevs`.
- **Vocab diff: empty.** `etc/theorem-tcb.py` of `k8s_robust_single_process` and `k8s_authz_robust` at `5d1b5287c1`
  (`/shared/tmp/k8-47/tcb-after/`, 220 files) against `/shared/tmp/k8-27/tcb-after/`: `diff -r` empty.
- **Next: `CheckShared` in `RunStore`, blocked on a spec decision** (ledger "`k8s_dist.CheckShared.spec`: the mode's
  range", **for the coordinator**): store.go:58 indexes `[]string{…}[mode]` before the `Illegal` test, and
  `CheckShared.spec` bounds `mode` only under `Illegal`; proposed post `0 ≤ sint.Z mode ≤ 2`. Then, at the
  `sorry` (RunStore.lean ~638): add `wp_CheckShared` as a callee (import its spec); premises `Hwf`, `rv ≤ 2^62`
  (`Hg0rv`, `Hrb`), the seeded items' length, `HR.2.2`, `Hl.2.2.2` (`HistOk`), `fun o ho => (Hops o ho)` with `.1` of
  `DistOpOk`; resources `Hpkg`, `context.isClosedchanInit` (`context.isClosedchanInit_of_init` + `iPkgInit`, as in
  `cluster3/StartCluster.lean`), `Hst0`, `Hh0` made persistent, `Hhs`, `Hrevs`, `Hlops`. The `Illegal` panic:
  `obtain ⟨π, hπ⟩ := Hl.2.2.1` and `storeLin_shared_linearizable` (`hA := HR.2.1`, `hseed` from `seedSharedL_in`).
  Then `FailureFree`, `NoForeign` (pass `(Hxs p hp).2.2.2.2`), `RealCheck` + `storeLin_real`.

## Handoff K8-48 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` @ the commit of this handoff; build of record `b736110e62` (fk-lean1, targets
`k8s.all.TopLevelRobustness`, `k8s.dist.RunStoreLinked`, `k8s.etcd3.Results`, `k8s.etcd3.SeedSharedLinked`: exit 0).
**No `sorry` left on the branch's k8s-dist path**: `RunStore.wp_proof` is complete. `etc/tier-check.py --check`
passes. No axiom, top-level statement, trusted text or Go changed (rule #8).

- **Coordinator decision (etcd-grove-03), recorded** (ledger "`k8s_dist.CheckShared.spec`: the mode's range"):
  approved; `CheckShared.spec`'s post gives `0 ≤ sint.Z mode ≤ 2` in every case, `CheckShared.wp_proof` re-proved
  (`bcaed2be27`).
- **Spec change (routine, ledger "`k8s_etcd3.realCheck.spec`, `Seeded.RealCheck.spec`: the history slice at any
  fraction")**: both take `sl ↦*{dq} lops` (new binder `dq` after `dur`); `RunStore` holds only a discarded fraction
  of the history slice by then (`19d2300dad`).
- **Done** (`88ac5b97e8`): `RunStore.wp_proof`'s tail: `CheckShared` (the mode's name indexed in range; the `Illegal`
  panic refuted by `storeLin_shared_linearizable`, `hseed` from `seedSharedL_ok`), `ended`, the compacted counts,
  `FailureFree`, `rawLost`, `NoForeign`, `RealCheck` (`Linearizable (pM (kSpec g0))` from `storeLin_real`;
  `RunOk` from `runOk_seedShared`; `opsIoOk (k8setcd3S g0)` from `distS`'s by `distS_opsIoOk_k8s`), whose post
  excludes the second panic. New callees of `RunStore.wp_proof`: `wp_CheckShared`, `wp_FailureFree`, `wp_NoForeign`,
  `wp_RealCheck`.
- **Linked** (`b736110e62`): `k8s/dist/RunStoreLinked.lean`, `wp_RunStore` over every callee's linked proof,
  **except `AwaitAccept`** (`etcd/dist/client`, spec only, no proof): `wp_RunStore` takes `AwaitAccept.spec` as a
  hypothesis. Next: prove `AwaitAccept` (a loop of `net.DialTimeout` + `Conn.Close` over `addrProto`, K8-37's
  `dial_rdl_au`), then drop the hypothesis.
- **Vocab diff: empty.** `etc/theorem-tcb.py` of `k8s_robust_single_process` and `k8s_authz_robust` at `b736110e62`
  (`/shared/tmp/k8-48/tcb-after/`, 220 files) against `/shared/tmp/k8-27/tcb-after/`: `diff -r` empty.

## K8 complete (K8-49, 2026-11-28; premise table re-derived by K8-50 from `RunStore.spec` and `RunStoreDefs.lean`)

- **Proved and linked**: `RunStore.wp_proof` (no `sorry`, K8-48) and `wp_RunStore` in `k8s/dist/RunStoreLinked.lean`
  over every callee's linked proof, with **no hypothesis**: `AwaitAccept.wp_proof`
  (`Proof/.../etcd/dist/client/AwaitAccept.lean`, K8-49) linked there as `wp_AwaitAccept` over `net.DialTimeout`,
  `net.Conn.Close`, `time.Sleep`. `wp_RunStore` takes the instance `etcd.dist.client.Assumptions` (K8-50: it adds
  nothing to the statement, see "Handoff K8-50"). Build of record `fcaa7a3fab` (K8-50, after the merge of `lean`).
- **Premise table** (every premise of `RunStore.spec`, in its order; the discharger is the stage that owes it):
  | premise | discharger |
  |---|---|
  | `[NetProtoGS]`, `[k8s.dist.Assumptions]` (instances; the latter gives `etcd.dist.client.Assumptions`) | **K12** (the start; the statement's instance binder) |
  | `errors.AsTarget rpctypes.EtcdError.ty` (a fact about the Go type) | **K12** (as `k8s_all`'s statement-free lemma) |
  | `Nonempty (WEnv GF)`, `Γ.auth = false`, `membersAt epsL Γ`, `plainEndpoints epsL`, `eps ↦*□ epsL` | **K12** (etcd's start, as `etcd_robust`'s) |
  | `threadBound GF ≤ 2^30`, `receiptBound GF ≤ 2^63`, `lintestN ⊆ ⊤ \ E` | **K12** (the adequacy's constants) |
  | `0 ≤` each of `w.Clients'/Watchers'/Ops'/WOps'`; `Clients' + Watchers' < 2^31`; `Clients' * Ops' + Watchers' * WOps' < 2^48` | **K12** (`WellFormed`, the workload generator; the `2^48` bound is new) |
  | `Clients' + Watchers' ≤ addrsL.length`, `addrs ↦*□ addrsL` | **K12** (the deployment's API-server list) |
  | `isPkgInit k8s.dist`, `context.isClosedchanInit`, `levelTok 0` | **K12** (the machine's start) |
  | `[∗list] a ∈ addrsL, ∃ P Q, addrProto a P Q` (`AwaitAccept`'s and `RunStore`'s) | **K10** (`svcAddr S a = addrProto a (reqP S a) (repP S)`) |
  | the two seed AUs on `etcdKV Γ.kv` (`seedOp kA`, `seedOp kB`), each with `kvRoom` | **K12** (the KV share of the start, `KVPfxDist`) |
  | the seed continuation: `r2 < storeRevBound` (`2^61`) | **K10** (the store servers' revision bound) |
  | its `libState` at `(pMF (seedSharedL r1 r2) decOp).init` | **K10/K12** (the linearization ghost state allocated at the start) |
  | its `StoreCodec` triple giving `storeDoOk c g0 libState E addrsL cd`, i.e. for each `remote.Do` at an API server: the linearization step into `libState`; `ioOk (k8setcd3S g0)`; `OutRevsBelow storeRevBound` (incl. decoded items and the error message); the watch `≤ 200` events (the driver's cap, via `Serve`/`consume`); `Compacted → pastReadPubL ∨ pinnedReadL`; `cachedObjOk` of a named success; `threadTok` returned | **K10** (the `remote.Do` instance for the store, from `Serve`'s spec; its `Compacted` arm is GAP-1's compacted half, its `Get`/`List` through `kvGetFuture.law`, below) |
  | `storeObsOk obs` (`Ready` runs; `History` nil or keeps the slice) | **K12** (the driver's `Main` passes the observer) |
  | `kvGetFuture.law` (`rangeErrSound`; not `RunStore.spec`'s, the dist `K`'s, `EtcdClientDist.lean`) | **discharged** (K8-52, `e2cea1ee28`): `kvGetFuture_law_holds` in `KvLinked.lean` from `client.v3.kv.wp_GetG` via `kvGetFuture.law_of_specG` (`KvGetFuture.lean`), no axiom, no `sorry`; `Client.wp_{Get,List}Kv` and `distEtcd_laws.law` no longer take it |
- **Not premises** (callers' obligations inside `storeDoOk`, not owed by a discharger): `GenInA x ∧ FloorOk`,
  `cachedIn c x`, `threadTok` (the client's, given back).
- **Statement packet change lines**: `WellFormed` gains the bound `Clients·Ops + Watchers·WOps < 2^48`; the 200-event
  watch cap is the test's own (the driver's), not etcd's. No new instance binder (`etcd.dist.client.Assumptions`
  comes from the program's package's `Assumptions`).

## Handoff K8-49 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` @ this handoff; build of record `3156b7ae15` (fk-lean1, targets
`k8s.all.TopLevelRobustness`, `k8s.dist.RunStoreLinked`, `k8s.etcd3.Results`, `k8s.etcd3.SeedSharedLinked`: exit 0).
`etc/tier-check.py --check`: ok. No axiom, top-level statement, trusted text or Go changed (rule #8).

- **Coordinator decision (etcd-grove-03), recorded**: K8-48's `realCheck.spec`/`Seeded.RealCheck.spec` change
  (the history slice at any fraction, binder `dq`) is **accepted**: a weaker pre on an internal spec (ledger entry
  "`k8s_etcd3.realCheck.spec`, `Seeded.RealCheck.spec`: the history slice at any fraction").
- **Done**: task 1, `AwaitAccept` proved and linked, `wp_RunStore`'s hypothesis dropped (`3156b7ae15`).
  Note: an incremental `lean-check` reported a spurious kernel error (`_proof_1_15` type mismatch); a fresh check
  (`--stop`, then `-a`) and the build were clean.
- **Not done (stopped at the context limit)**: task 2, the merge of `lean` (`ed57edc694`): a trial merge was clean
  (auto-merged `k8s/all/PkgTable.lean`, `notes/STATUS.md`, the ledger, `status-history.md`) but aborted unbuilt;
  next session: merge, build the four targets, `etc/tier-check.py --check`, vocab diff of
  `k8s_robust_single_process` and `k8s_authz_robust` against `/shared/tmp/k8-27/tcb-after/` (name lean-only diffs as
  base), then whether `kvGetFuture.law` follows from `etcdRangeSpecV`'s future arm. Task 3's "K8 complete" section
  above is partial: re-derive the premise table from `RunStore.spec`.

## Handoff K8-50 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` @ this handoff; merged `lean` @ `8c699df439` (`fcaa7a3fab`, clean). Build of
record `fcaa7a3fab` (fk-lean1, the four targets with full module names: exit 0, 12792 jobs, 2507s). `etc/tier-check.py --check`: ok (207 known). No axiom, top-level statement, trusted text, spec
or Go changed (rule #8); notes only.

- **fk-lean1**: the merge moved the Perennial pin to `4b18a8f4b`, which fk-lean1 did not have: pushed it to
  `~/eg/perennial.git` (branch `pin-4b18a8f4b`), built `~/eg/perennial-4b18a8f4b` (`~/eg/pbuild-4b18a8f4b.sh`,
  `.lake` seeded from `perennial-e2eda8223`, EXIT 0). Targets need full module names
  (`Proof.github_com.mit_pdos.etcd_grove.examples.k8s.all.TopLevelRobustness`, ...).
- **Vocab diff** (`etc/theorem-tcb.py` at `fcaa7a3fab`, `/shared/tmp/k8-50/tcb-after/`, against
  `/shared/tmp/k8-27/tcb-after/`): `k8s_authz_robust` empty; `k8s_robust_single_process` differs only in the line
  numbers of three `ApiVocab.lean` premises (211→216, 867→872, 1080→1085; text identical). **All from `lean`**
  (`86e060e769`, raft.Step admits a forwarded MsgProp, shifted the file); none from this branch.
- **`etcd.dist.client.Assumptions`** (task 2): the Goose-generated class of the package: `Result.TypeAssumptions`
  (the struct's representation and field get/set steps) and one `FuncUnfold X [] X.impl` per function (60). All
  definitional facts of the translation (the name's body is the translated body), none about Go's or the world's
  behaviour. Bound by the landed `etcd_robust.spec`, `etcd_robust_nocrash.spec` (`etcd/dist/TopLevelRobustness`)
  and kvremote's. **Adds nothing to the k8s statement**: `k8s.dist.Assumptions` (the program's package, already
  bound by `RunStore.spec`'s `∀ [...]`, and by the k8s dist statement as every program's package class) has
  `import_client_Assumption` as an instance field; the k8s statement binds it as `etcd_robust` does. Avoidable
  in `wp_RunStore` by an internal spec change (`AwaitAccept.spec` as `∀ [client.Assumptions], ...`, instantiated
  from `k8s.dist.Assumptions` inside `RunStore.wp_proof`), not done: no gain. Not a `distEtcd` field (it is not a
  contract of the client; `AwaitAccept` uses only `AwaitAccept_unfold`).
- **Premise table** (task 3): re-derived ("K8 complete" above). K8-49's had five rows; missing were the instance,
  `AsTarget`, the view/members/endpoints, the bounds on `threadBound`/`receiptBound`/`E`, the nonneg and `< 2^31`
  workload bounds, `addrsL.length`, init/levelTok, the seed AUs, `libState`, `storeDoOk`'s other clauses
  (`ioOk`, `Compacted`, `cachedObjOk`) and `storeObsOk`. `kvGetFuture.law` is not a `RunStore.spec` premise (the
  dist `K`'s, `EtcdClientDist.lean`); kept, marked so.
- **`kvGetFuture.law`** (task 4): **No**, not from `etcdRangeSpecV`'s future arm alone, and not short.
  (1) `kv.Do.spec`'s range arm (`rangeCallOut`) and so `kv.Get.spec` drop the server's error description: their
  error arm is `kvErr` only; `retryKVClient.Range.spec` carries it (`ifcErrOut … Ψe err`), and `kv.Do`'s proof
  discards it. (2) `ifcErrOut` gives `Ψe d` only under `∀ a ∈ addr, noRefusalAt a` (and `d ∈ handlerDescs`); the dist
  `isKv` (`isKv_of_kvClientAt`, `KVClientDist.lean:178`) gives `kvWriteNR` by the per-method NR registrations of
  Put/DeleteRange/Txn, not `noRefusalAt`, and none for Range. **Plan**: (a) `kvViewAt_range`: Range's NR
  registration at the view (as `kvViewAt_put`; from `Serve_dist`'s registration); (b) an `ifcErrOut` route under
  the method's NR registration in place of `noRefusalAt` (check `grpcInvokerOk`/`attemptPre` reads NR; a grpc-side
  lemma, not an axiom); (c) `kv.Do` range branch re-proved with `Ψe := fun d => ⌜d = futureRevDesc⌝ → ∃ σ, □ Q σ ∗
  ⌜σ.rev < rev⌝` (the arm's content), through `toErr` keeping `descIs`, giving `rangeErrSound`; (d) `kv.GetO`'s
  proof over it, with `isKv` strengthened by (a) (or a dist handle), giving the law. About 2-3 sessions; (b) is
  the risk.

## Handoff K8-51 (2026-11-28)

Branch `k8s-dist-k8/2026-11-28` @ this handoff: notes only on top of `0cec809fff`; build of record still `fcaa7a3fab`
(K8-50). The Lean work is **backed out, unbuilt as a cone**, into `/shared/tmp/k851-wip/k851-gap1-law.patch` (11 files,
+303/-60) and `/shared/tmp/k851-wip/k851-ledger.patch` (its ledger entry); both `git apply --check` clean on this head.
Stopped at the context limit (coordinator). No axiom, top-level statement, trusted text or Go change (rule #8).

- **Riskiest step (b) settled: yes, no axiom needed.** `grpcInvokerOk` already gives, without a `kvMethod` gate,
  `isGrpcRpcsNR addrs method -∗ ⌜d ∉ refusalDescs⌝`, so `ifcErrOut`'s gate can be
  `⌜kvMethod method⌝ -∗ noRefusalFor method addr -∗ ⌜d ∈ handlerDescs⌝ -∗ Ψe d` (`noRefusalFor` moved above it).
  The interceptor proof keeps that wand (`HnrF`, built with `Hnd` from `HnrW`) for the refresh branch
  (`ifcErrOut_absurd` now takes `⌜kvMethod⌝ -∗ noRefusalFor -∗ ⌜False⌝`); `rangeErrΨ_of_ifc` supplies the pure arm.
- **(a)**: `etcdKvSvc`'s Range entry is already `nr = true`; `kvViewAt` gains `isGrpcRpcNR a Range`
  (`kvViewAt_range`), `kvWriteNR`'s flagged arm gains `isGrpcRpcsNR addr Range` (`kvWriteNR_range`),
  `isKv_of_kvClientAt` supplies it.
- **(c)/(d) done differently from K8-50's plan (no `kv.Do`/`kv.Get` spec change)**: new defs module
  `client/v3/kubernetes/KvGetFuture.lean`: `futureΨ` (persistent error outcome), `rangePre_VF` (`rangePre_V` at
  `futureΨ`), `sortValid_of_rangeCheck`, and `kvGetFuture.law_of_specG : kv.Get.specG → kvGetFuture.law` (no sorry).
  `kvGetFuture.law` is now over `isKv … false` (its users pass `false`). `KvLinked`: `kvGetFuture_law_holds`
  (from `client.v3.kv.wp_GetG`, `LinkMembers`); `Client.wp_GetKv`/`wp_ListKv` and `distEtcd_laws.law` lose the
  hypothesis.
- **Checked** (`lean-check`, fk-lean1, 0 errors each): `InvKVConn`, `Client__unaryClientInterceptor`, `KVService`,
  `KVClientDist`, `KvGetFuture`, `Client__GetKv`, `Client__ListKv`, `KvLinked`. **Not checked**:
  `EtcdClientDistLinked.lean` (edited: `intro _ _ eps V Γ`, no `h_get`), the other importers of `ifcErrOut`/
  `kvWriteNR`/`kvViewAt` (`kv__Do`, `kv__Get`, `EtcdInvoke`, `InvTxnBuilder`, `Results*`, `EtcdClientInProc`; they use
  the changed defs opaquely, expected fine), the four targets, `tier-check`, the vocab diff.
- **Next session**: `git apply` both patches, commit, build the four targets (full module names) plus
  `…k8s.dist.EtcdClientDistLinked` under flock + cap, `etc/tier-check.py --check` (new module `KvGetFuture` is defs
  tier; `KvLinked` linking imports `LinkMembers`), vocab diff of `k8s_robust_single_process`/`k8s_authz_robust`
  against `/shared/tmp/k8-27/tcb-after/` (expect empty: no statement reaches the changed defs), land. Then the premise
  table's last row ("`kvGetFuture.law` … open") becomes closed.

## Handoff K8-52 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28` @ this handoff; build of record `e2cea1ee28` (fk-lean1: the four targets
`k8s.{all.TopLevelRobustness, dist.RunStoreLinked, etcd3.Results, etcd3.SeedSharedLinked}` plus
`k8s.dist.EtcdClientDistLinked`, full module names, exit 0). No axiom, top-level statement, trusted text or Go change
(rule #8).

- **K8-51's patches applied** (`3d44d47615`, with the ledger entry); built with the 68 `--leaves` of their importers
  (`etc/importers.py --leaves --git HEAD`, less one `notes.` module that is no Lake target) plus the targets: exit 0,
  14939 jobs, nothing to fix. `kvGetFuture.law` is discharged (premise table above).
- **Merged `lean` @ `80859392a7`** (`636b1826e6`, the `MarshalIRR` soundness fix; same Perennial pin `4b18a8f4b`,
  clean merge). It broke two proofs of this branch that passed `txnNoZeroEnd_txnOf` (the conjunct is gone):
  `KvCommit.lean:97`, `EtcdClientDist.lean:331` now pass `txnPlain`'s two halves (`e2cea1ee28`; proofs only).
- **`etc/tier-check.py --check`**: ok (207 known), before and after the merge.
- **Vocab diff** (`etc/theorem-tcb.py`): before the merge (`/shared/tmp/k8-52/tcb-after/`) identical to K8-50's
  (`/shared/tmp/k8-50/tcb-after/`); against `/shared/tmp/k8-27/tcb-after/` only the three `ApiVocab.lean` line shifts
  K8-50 named (lean's). After the merge (`/shared/tmp/k8-52/tcb-merged/`): `k8s_authz_robust` empty;
  `k8s_robust_single_process` only line shifts of premises from `lean` (`auth/Buckets.lean` 78→82,
  `etcdserver/txn/Requests.lean` 126→146, 137→157), text identical. The `MarshalIRR` fix changes no vocabulary the
  k8s statements reach.
- **Next**: land (`etc/land.sh`), per the coordinator.


## Handoff K8-54 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28` @ this handoff (fixes in `9ce40c2394`, on K8-53's `36209779dc`). Fixes for K8-53's
gates failures (fk-lean1 log `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-gates-20261129-005403.log`). No axiom,
top-level statement, trusted text or Go change (rule #8).

- **Build of record for the fixes**: fk-lean1, `9ce40c2394`, the five `--leaves` of `store__CreateG`'s importers
  (`k8s.{all.TopLevelRobustness, compactor.Results, dist.RunStoreLinked, etcd3.Results}`,
  `k8s_io.apiserver.pkg.storage.etcd3.Results`): exit 0 (47s incremental), no error.
- **Collections** `k8s.txt` (5 axioms), `k8s-compactor.txt` (5 axioms, 5 opaques): shrunk by hand to exactly the
  gates' "gone" list (what `--check --update` writes). Reason: since K8-25 the store's watcher is a contract
  (`kvWatcherK`, `clientWatchOk`, `KvWatcherDefs.lean`); `watchChan.startWatching` and `compactor.runWatchLoop` no
  longer take `client.v3.watcher.wp_Watch` (Link diff), so the client's watch stream (`newWatcherGRPCStream`:
  `NewStream`, `streamKeyFromCtx`, `WithCancelValCtx`, the `pbWatch*` registrations) and, for the compactor, the
  server-model opaques its spec named, are no longer reached. To confirm in the next gates run.
- **Bounds** (391 → 383, baseline rewritten 384 → 383; nothing raised):
  - `spec-rev` `store__CreateG.lean`: the law's post states the store's facts as `rdFacts c σ` (the same text, as
    `deleteOnce`/`updateOnce` do); `store__Create.lean` unfolds `rdFacts` (proof only).
  - `spec-thread` `examples/k8s/etcd3/{callD,runWatchD,Serve,newStore,NewStoreOnly}` (5): allowed
    (`etc/bounds-allow.txt`), the dist copies of the already-allowed `call`/`runWatch`/store `New`, passing the
    store's list-path bound on (the existing follow-up: move it into `isStore`).
  - `spec-thread`, `spec-receipt` `examples/k8s/dist/RunStore`: allowed, the dist deployment's driver (owner of the
    bounds, as `etcd3`'s `Main`).
- **Left**:
  1. `gen-specs-pkginit` NOT done: the script reads Perennial at the pin (`$PERENNIAL_DIR`; no `.lake/packages`
     here) — run it after the merge with `PERENNIAL_DIR` at the new pin, commit.
  2. Merge `lean` (https; head was `7c82026654`, contains `7a84fbe021`): NOT started. The Perennial pin moves
     `4b18a8f4b` → `284d1037f` (build it on fk-lean1 first); fix N3's renames on this branch as proof text.
  3. Rerun `etc/gates.sh` on fk-lean1; vocab diff vs the new lean (`etc/theorem-tcb.py`, `/shared/tmp/k8-54/`);
     update `/shared/tmp/k8-53/queue.md` (head, base, gates, tcb, shrink reason, bounds, statement/axiom lists).
  4. `ifcErrOut` question unresolved. Two `lessorAt`s exist (client `client/v3/InvLessor.lean:234`, server
     `lease/InvLessor.lean:664`); `Serve_dist.spec`'s text names neither directly. A real-constant check is
     written: `/shared/tmp/k8-54/Reach.lean` (walks the constants of `Serve_dist.spec`, prints any path to
     `ifcErrOut`/`noRefusalFor`/`lessorAt`/`isEtcdConn`/`etcdInterceptorOk`); run it with `lake env lean` in a built
     tree (caveat: `@[no_expose]` bodies are not seen).


## Handoff K8-56 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28` @ this handoff (K8-56's merge commit `80dd822a33` of `lean` @
`e4cb379088`, antithesis-fwd RawNode specs and N3-3a; clean; Perennial pin unchanged `284d1037f`). No axiom, top-level
statement, trusted text or Go change (rule #8).

- **Merge**: clean; no branch file uses the changed RawNode specs or N3-3a's modules. `notes/nomode-n3/m1.sh` has
  nothing to do here (K8-55's merge already carried N3 m1: "0 declarations with st₀", then `drop_st0.py` crashes on the
  empty set); its rename step, rerun on the renamed tree, only corrupts two docstrings (`KVModelM.lean`, `ReqOn.lean`):
  reverted. Do not rerun it on this branch.
- **Targeted build RED** (fk-lean1, log `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-20261129-045021.log`, local copy
  `/shared/tmp/k8-56/targets.log`; targets the four k8s ones of K8-52 plus `RawNodeApiLinked`, `ApplyCmpArmOn`,
  `RestartLeasesOn`). Three modules fail, all from the reflect-ext merge (K8-55's `lean` @ `11b0f7c6ec`, never built
  before now), not from today's merge:
  1. `client/v3/kubernetes/KvLinked.lean:39,54,60`: failed to synthesize instance (most likely `[HasExt reflectExt]`,
     which results take per theorem since reflect-ext: `etc/link_exts.py`).
  2. `examples/k8s/dist/StoreWatch.lean:63-65,103-104`: the same instance failures, then `introN` fails.
  3. `examples/k8s/etcd3/NewStoreOnly.lean:124`: `iapply` of `⌜o ≠ GoInterface.nil⌝` where the goal now wants
     `⌜reflectM.notRType o⌝` (reflect-ext's `errReflOk`/notRType premise).
  Not fixed (coordinator, K8-56 past its context stop). Next: fix these (proof text; add the `[HasExt reflectExt]`
  binders as lean's own linking modules do; check none is an exported premise), rebuild the targets, then gates.
- **Vocab diff** vs `lean` @ `e4cb379088` (source-only, `etc/theorem-tcb.py`, 52 theorems, scripts
  `/shared/tmp/k8-56/{run-tcb.sh,cmp.py}`, output `/shared/tmp/k8-56/premdiff.txt`): identical to K8-53's — no premise
  change in any statement; only `ifcErrOut` changed, in the axiom vocabulary of `etcd_kv_safe_nocrash` and
  `putget_safe` (stronger; whether `Serve_dist`'s TCB really reaches it or it is the `lessorAt` name collision is
  still unconfirmed: `/shared/tmp/k8-55/Reach.lean` not run).
- **Queue draft**: not rewritten (build red); `/shared/tmp/k8-53/queue.md` remains K8-53's.

## Handoff K8-57 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28` @ this handoff (repairs in `8ea4c6306b`, on K8-56's `b15d5e6d3a`). No axiom,
top-level statement, trusted text or Go change (rule #8).

- **Repairs** (proof text, lean's own reflect-ext pattern):
  1. `client/v3/kubernetes/KvLinked.lean`: `[HasExt reflectExt]` per theorem on `kvGetFuture_law_holds` and the four
     `Client.wp_*Kv` (as lean's `kubernetes/Link.lean` `Client.wp_Get`/`wp_List`/`wp_Optimistic*`).
  2. `k8s/dist/EtcdClientDistLinked.lean`: the same on `distEtcd_laws_law_holds` (a leaf; nothing imports it).
  3. `k8s/dist/StoreWatch.lean`: `variable [sem : go.Semantics]` in `section pure` (`StoreCfg` takes it since
     `8a85ae2aab4`; internal lemmas only).
  4. `k8s/etcd3/NewStoreOnly.lean:124`: `reflectM.notRType o` from `objAtD_ptr` + `reflectM.notRType_ptr`, as lean's
     `newStore.lean`.
- **Targeted build RED** (fk-lean1, K8-56's seven targets; log `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-20261129-051125.log`,
  local `/shared/tmp/k8-57/targets.log`): the four repaired modules build, `k8s.all.TopLevelRobustness` builds; one new
  failure, previously masked: `k8s/etcd3/SeedSharedLinked.lean:41` (`wp_SeedShared`): `HasExt reflectExt` not
  synthesized (from `client.v3.kv.wp_Put`). Not fixed (coordinator stop at 80k). Next: `theorem wp_SeedShared
  [HasExt reflectExt] :` (same pattern; check its users take it), rebuild the targets (`RunStoreLinked`,
  `etcd3.Results` not yet built), then gates, then `/shared/tmp/k8-57/queue.md` from `/shared/tmp/k8-53/queue.md`.

## Handoff K8-58 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28`: one spec per function (the coordinator's instruction; ledger 2026-11-29 entries).
- `aeeb55ea12`: `RunLin2`'s twin collapsed. `RunLin2.wp_proofChk` is the one proof; `specChk`'s post on `Ok` also gives
  `IsLinearization Sc.M (histOf lops) (List.range _)`; `RunLin2.spec` (unchanged) = `RunLin2.spec_of_specChk` at
  `Sc := S` (`Spec/.../lintest/RunLin2Chk.lean`); `Proof/.../lintest/RunLin2.lean` deleted; `RunLin`, `k8s_etcd3.Check`
  take `specChk`; Links (`--lintest`, `--k8setcd3`) link `RunLin2+Chk` only.
- `c26a316742`: `kv.Get`'s twin collapsed. `kv.Get.wp_proofO` (in `Proof/.../client/v3/kv__Get.lean`) is the one proof,
  `kv.Get.wp_proof` = `kv.Get.spec_of_specO` of it; `Proof/.../kv__GetO.lean` deleted.
- Audit: corollaries already: `store.{Create,Delete,GuaranteedUpdate}` from the `…G` specs, `runWatchD` from
  `runWatch.spec`. Twins left (large, for decision): `callD` beside `call`; `Client.{Get,List,OptimisticPut,
  OptimisticDelete}.wp_proofKv` beside lean's in-process proofs.
- Gates at `c26a316742`: all passed (fk-lean1, `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-gates-20261129-054931.log`); land request draft `/shared/tmp/k8-58/queue.md`.

## Handoff K8-59 (2026-11-29)

Branch `k8s-dist-k8/2026-11-28` (the user, 2026-11-29: the twins collapse before landing; ledger entry 2026-11-29).
- `e7560e4a83`: `call`'s twin collapsed (there is no Go `callD`: both specs are of `call`). `call.specG`
  (`Spec/.../etcd3/callG.lean`) is the one spec: `call.spec` with the write updates abstract families
  (`callPreG` in `Calls.lean`: `UC`, persistent `UD`, `UU`) and the laws the store's `…G` writes need. `call.wp_proofG`
  (`Proof/.../etcd3/callG.lean`, the former `callD.lean` proof) is the one proof; `call.wp_proof` (`callPre_eq`,
  `k8sAu1_kvAu1`, `k8sAuRW_laws`) and `callD.wp_proof` (`k8s_dist.callPreD_eq`, `k8sAu1D_optPut`, `k8sAuRWD_laws`) are
  ~50-line instances. `call.spec`, `callD.spec` textually unchanged; list entry `etcd3_call+G`, Link regenerated.
  Checked (`lean-check -a`, fk-lean1: 0 errors); build of record fk-lean1, the three `--leaves`
  (`k8s.all.TopLevelRobustness`, `k8s.dist.RunStoreLinked`, `k8s.etcd3.Results`): exit 0
  (`/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-20261129-121526.log`). `etc/tier-check.py --check`: ok. Gates not rerun.
- Design of the second collapse (`Client.{Get,List,OptimisticPut,OptimisticDelete}` in-process vs `…Kv`):
  `/shared/tmp/k8-59/client-design.md` (one `specV` per method over a `ClientView` with `kvField`/`rangeLaw`/`txnLaws`
  premises; lean's `Client.*.spec` corollaries, textually unchanged; `specKv` deleted). Awaiting the user; no Lean yet.

## Handoff K8-60 (2026-11-29)

Building the approved Client design (`/shared/tmp/k8-59/client-design.md`; ledger 2026-11-29 "`Client.*.specKv`").
START HERE:
- Done (risk 1 settled): `Proof/.../client/v3/kubernetes/View.lean`: `ClientView` (the design's five fields), `kvField`,
  `rangeLaw` (stated over any `gs` with a `serializable = false` premise; the ok arm `rangeRespMsgO ∗ □ Q σ ∗` the
  six facts both lower calls give, readRev form; error arm under `rangeCheck = none ∧ W.live`), `inProcView ms V H`
  (`H`: the handle's extra, `emp` for Get/List, `clientWriteOnce` for the writes), `inProc_kvField`,
  `inProc_rangeLaw` (from `client_range_any.law`, the context-error disjunct folded as the old Get proof did),
  `kv_rangeLaw` (any view with `kvs = [γ]`, `kvAt = isKv · γ false`, from `kvGetFuture.law`).
- Get done: `Spec/.../Client__GetV.lean` (`Client.Get.specV`), `Proof/.../Client__GetV.lean` (`wp_proofV`, from
  `wp_proofKv`), `Proof/.../Client__Get.lean` now the 12-line instance (`Client.Get.spec` untouched); list entry
  `Client__Get: Client__Get+V =client.client_range_any_law_holds`, `Client__Get+V: WithRev WithLimit`; Link
  regenerated (`etc/gen-link.py --k8s > Link.lean`: it prints to stdout). All checked `lean-check -a` on fk-lean1
  (`/shared/tmp/k819-lc.sh`), 0 errors, Link included. Not built; gates not run.
- Next, in order: List the same way (its range law is `rangeLaw`; copy Get's pattern); `ClientView.txnLaws` (the
  design §2.1: `kv.Txn`, `If`/`Then`/`Else` over `txnAt`, `Commit` with `[∧list] γ ∈ kvs, kvOpAu1 …` fired at most
  once; template `inProcEtcd_laws`'s `casCommit`), `inProc_txnLaws`, `kv_txnLaws`, then Put/Delete `specV`/`wp_proofV`
  and their instances (`H := clientWriteOnce`); then the dist `K` (`EtcdClientDist{,Linked}.lean`) from `specV` at
  `K8sEtcd.view`-like data, delete `Client__*Kv.lean` (Spec and Proof), `KvLinked.lean` (move `kvGetFuture_law_holds`
  to a linking module that survives); `etc/importers.py --leaves`, build on fk-lean1, gates.

## Handoff K8-61 (2026-11-29)

The Client collapse (`/shared/tmp/k8-59/client-design.md`; ledger 2026-11-29 "`Client.*.specKv`") is finished in Lean.
START HERE:
- One spec per method: `Spec/.../client/v3/kubernetes/Client__{Get,List,OptimisticPut,OptimisticDelete}V.lean`
  (`Client.*.specV` over a `ClientView`), one proof each (`Proof/.../Client__*V.lean`, `wp_proofV`); lean's
  `Client.*.spec` (files untouched) are their instances at `inProcView` (`Proof/.../Client__*.lean`, ~12 lines each).
- `View.lean`: `ClientView.txnLaws` (structure: `kvTxn`/`txnIf`/`txnThen`/`txnElse` as `K8sEtcd.Laws`', `commit` as
  linkvtxn's `txn_Commit_st.law` with `W.txnAt`), `inProc_txnLaws` (view with `clientWriteOnce`), `kv_txnLaws`
  (single-KV view, builder `txnKvIs`, from `txnCommitKv_of`).
- Forms decided: the write `specV` take `□ W.handle kc.Client'` (kvField consumes the handle, kvTxn needs it again;
  both instances' handles are persistent); the commit law's update is `callUpd` (as both lower laws), not `kvOpAu1`;
  `K8sEtcd.view` is defined in `EtcdClientDist.lean`, not `EtcdClient.lean` (no rebuild of the k8s store stack).
- Dist: `distEtcd_laws` takes the four `specV` and `kvGetFuture.law`; get/list are `exact specV …`, put/delete box the
  handle; `kvField`, `kvTxn`..`txnElse` come from `distEtcd_kvField`/`distEtcd_txnLaws`. `casCommit` unchanged.
- Deleted: the four `specKv` specs and proofs, `KvLinked.lean`, `kvClientIs` (+ its instance, `kvClientIs_of_dist`).
  `kvGetFuture_law_holds` is in `EtcdClientDistLinked.lean` (namespace `kubernetes`).
- Lists: `etc/link-lean-first-k8s.txt` `Client__*+V` entries; Link regenerated (`etc/gen-link.py --k8s > Link.lean`).
- Checked: every changed file `lean-check -a` on fk-lean1, 0 errors. Net since K8-59's head: -610 lines.
- Built: the six leaves on fk-lean1 (log `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-20261129-141420.log`, exit 0);
  gates green at 31d8f8f3af (`.../k8s-dist-k8_2026-11-28-gates-20261129-142029.log`; tcb 355 axioms, 0 sorries) after one
  fix: `etc/bounds-allow.txt` allows `callG`'s `threadBound` premise (K8-59's one spec of `call`, as `call`/`callD`).
- Left: nothing of the collapse; a twin check of `examples/etcd/dist/client`'s `*.wp_proofKv` is a separate item.

## Handoff K8-62 (2026-11-29)

- `579472ed63`: merged `lean` @ `8800f38d91` (isMetaBackend soundness fix, #63 raft stale-config fix); no code conflict
  (only STATUS/ledger/status-history, by the merge drivers; two STATUS entries beyond ten moved to status-history by hand).
  Perennial pin unchanged (`284d1037f`).
- Gates at `579472ed63`: all passed (fk-lean1, 4636s, 31540 jobs; tcb 355/0/86; 70 collections match; bounds 383;
  `/home/ubuntu/eg/logs/k8s-dist-k8_2026-11-28-gates-20261129-143205.log`).
- Land request draft: `/shared/tmp/k8-62/queue.md`. Vocab diff at `579472ed63` vs lean: no premise changed in the 52
  statements; only `ifcErrOut` in two theorems' axiom vocabulary, as at K8-56 (`/shared/tmp/k8-62/premdiff.txt`).
- Open: `ifcErrOut` reaching `Serve_dist`'s TCB still unconfirmed (client `InvLessor.lessorAt` vs server
  `lease.InvLessor.lessorAt`: same short name, theorem-tcb's closure is by name); `examples/etcd/dist/client` `*.wp_proofKv` twin check.
