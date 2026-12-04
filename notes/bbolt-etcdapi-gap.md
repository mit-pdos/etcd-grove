# `bbolt_etcd_robust`: spec-gap map and estimate (2026-12-04, etcd-grove#88)

This note assesses how fast `bbolt_etcd_robust.spec` would prove:
- the statement: `Spec/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/TopLevelRobustness.lean`;
- the program: `examples/bbolt/etcdapi`;
- the branch: `i88-bbolt-etcdapi/2026-12-04`.

The assessment is made against the bbolt specs on `lean` (`Spec/go_etcd_io/bbolt/`, over the Linux file extension
`fsExt`). The yardstick is netscw's plan (`notes/bbolt-netscw-proof-plan.md`: gaps B1 to B10, §6's estimate). This is
read-only: no proof is written, and none starts before Upamanyu approves the program and the statement.

**Summary.** Limiting the workload to etcd's API removes netscw's most expensive gap, nested buckets (B1; route A's +15 to
30 sessions). It also removes the read-only error arms (B4), the writer's `Prev`/`Last` (B5) and `nil` options (B6):
etcd's options are the ones `Open.spec` was written for.

Three things remain, as for netscw:
- the durability core: the crash-aware first `Open` (B7), `Commit`'s synced mark (B8) and the reader's synced view (B9);
- the bounds (B10);
- `DB.View` and the root cursor `Tx.Cursor` (B2, B3).

What etcd uses beyond netscw adds work back:
- **defragmentation**, etcd's only use of `DB.Sync`: a `NoSync` temporary database, `Close`, a rename over the live file
  and a reopen, all under crashes;
- **snapshots**: `Tx.WriteTo` into a file, reopened by `Open`;
- **a read transaction shared by goroutines.**

Snapshots and the shared transaction are cheap on bbolt's side, because their specs exist. Defragmentation is not cheap.

Estimate: **25 to 43 sessions** as approved, about netscw's route B (26 to 42), against route A's 40 to 70 with nested
buckets. It is **21 to 36 without defragmentation** and **20 to 33 without defragmentation and snapshots**. The bbolt
side is 7 to 14.5 sessions, against netscw's 7.5 to 15.5 (B2 to B10), and 5.5 to 11.5 without defragmentation.

## 1. Per API call

Status: **covered** (an existing spec fits as is), **strengthen** (a spec exists, a new case or post is needed), **new**
(no spec).

| call (etcd's use) | spec on `lean` | status | what is missing |
|---|---|---|---|
| `bolt.Open(d/db, etcd's options)`, first boot | `Open.spec` (`optsAtNoErrS`: `Timeout` 0, `NoFreelistSync`, `InitialMmapSize ≤ maxMapSize`; `OptsM.ok`: MAP_POPULATE allowed) | **strengthen** (B7) | a crash-aware first boot: a file absent, empty or partly initialized (`openOK_initPartial` is done, the pure part). etcd's own open needs it too |
| `bolt.Open(d/db)` after a crash | `Open.specC` (`fileHoldsMDurC` → `boltCrashRec`) | covered | |
| `bolt.Open(d/db.tmp, etcd's options + NoSync)` (defrag) | `Open.spec` at `sy = false` | covered | the name `db.tmp` absent at the call: the server removes it first (`os.Remove`, `Spec/os/Remove.lean`) |
| `bolt.Open(d/snap)` of a `WriteTo` image | `Open.spec` over `nameHolds`, from `fileHolds_of_image` (`Api.lean`) | covered, bridge needed | the file's bytes as an `os` write stream left them, to `fileHolds` then `fileHoldsM` (the size `< maxMapSize`); a law if `fileHolds → fileHoldsM` is not one already |
| `DB.Begin(false)`, `DB.Begin(true)` | `DB.Begin.spec` (read: the `AU` at the meta copy, `threadTok` lent; `nc` crash-aware) | covered | |
| `Tx.Commit` | `Tx.Commit.spec` | **strengthen** (B8) | the success post's synced mark (`boltSynced γ (ν+1)`) and the law `boltCrashRec_synced`, so that an acknowledged commit is `Dn` after a crash |
| `Tx.Rollback` (open transaction) | `Tx.Rollback.spec` (returns nil: the server's panic on an error is provable) | covered | the server never rolls back a closed transaction (it does not after a failed `Commit`, unlike etcd's `defragdb`) |
| `DB.View` | none | **new** (B2) | the `managed` flag in `boltTx`'s invariant, and `View`'s own `Rollback` |
| `Tx.Bucket` | `Tx.Bucket.spec` (any fraction of a read transaction) | covered | |
| `Tx.CreateBucketIfNotExists` | spec: error iff the name is empty, premise `n.length ≤ maxKeySize` | covered | the checker's names are non-empty and short (the protocol carries it) |
| `Tx.DeleteBucket` | spec: `ErrBucketNotFound`'s value if absent; `ErrIncompatibleValue` only for `""` | covered | the server's `err == ErrBucketNotFound` comparison reads the global (`globalAddr … ↦□ err`) |
| `Bucket.Put`, `Bucket.Delete` | specs: deterministic success inside the limits | covered | |
| `Bucket.Get` | `Bucket.Get.spec` (fraction `q`) | covered | |
| `Bucket.ForEach` | `Bucket.ForEach.spec` (fraction `q`, per-entry callback triple) | covered | |
| `Bucket.FillPercent = 0.9` | the `FillPercent` field law (`Api.lean`, write transactions) | covered | |
| `Bucket.Cursor` + `Seek`/`First`/`Next` | `Bucket.Cursor.spec`, `Cursor.{Seek,First,Next}.spec` (fraction `q`, over `bktEnts m`) | covered | |
| `Tx.Cursor` + `First`/`Next` (the root: `Hash`, `defragdb`) | none | **new** (B3) | a root cursor over the bucket names (values nil) as a public `boltCur`. The internal root cursor exists (`Tx.Bucket` seeks the root), so this exposes it; no `Tx.ForEach` is needed |
| `Tx.WriteTo(fileWriter{f})` | `Tx.WriteTo.spec` (read-only, fraction `q`, `io.writerPlain` writer; post `boltImage bs D` and `boltImageRcpt`) | covered | `io.writerOk` of the workload's `fileWriter` (a `Write`-only wrapper of `*os.File`), from the WAL's `os` writer stream (`Proof/os/WriterStream.lean`). This is a workload-side bridge |
| shared read `Tx` (one goroutine per operation) | fractional `boltTx tx γ q T` on every read spec; `Rollback` takes `1` | covered | split and join the fraction around the wait group (`tokJoin`), on the workload side |
| `DB.Sync` (defrag's temporary database) | none | **new** | non-crash mode: `fdatasync`, `nil` or `¬ FsNoErr`. Nothing durable is needed from it, because `Close` syncs too (below) |
| `DB.Close` (live and temporary databases, defrag; the snapshot's) | `DB.Close.spec` (non-crash: `fileHoldsM`), `DB.Close.specC` (crash: `fileHoldsMDurC`) | **strengthen** | the temporary database is opened in non-crash mode (`NoSync`) and must come back **durable** (`fileHoldsMDurC`) to be renamed over `db`. `Close` already syncs first (the fork's `f55d3ca`), so this is a new post for the non-crash spec. The live database's `Close` is `specC` |

The `os` calls (all existing `fsExt` specs, the WAL's):
- `os.Remove` (`Remove`, `RemoveN`);
- `os.OpenFile(O_CREATE|O_EXCL)` (`OpenFileS`);
- `File.Write` (`WriteLong`, `WriterStream`);
- `File.Close`;
- `os.Rename` in crash mode (`RenameS.specFileS`);
- the directory's `Open`/`Sync` (`File.Sync.specDirS`).

## 2. netscw's gaps, one by one

| netscw gap | etcdapi | why |
|---|---|---|
| B1 nested buckets (S3; +15–30 sessions) | **gone** | etcd's backend has top-level buckets only |
| B2 `DB.Update`, `DB.View` | `View` only | etcd's `Hash` uses `View`; no `Update` |
| B3 `Tx.ForEach`, `Tx.Cursor` | `Tx.Cursor` only | `Hash` and `defragdb` walk the root with a cursor |
| B4 read-only error arms, named errors, `Rollback` of a closed tx | **gone** | writes are never sent in read-only transactions, read-only transactions never `Commit`, and no `Rollback` follows a failed `Commit`. The one named error needed (`ErrBucketNotFound`) is in the spec |
| B5 the writer's `Prev`/`Last` | **gone** | etcd never moves a cursor backwards |
| B6 `Open` with `nil` options | **gone** | etcd's options are `Open.spec`'s |
| B7 crash-aware first `Open` | **needed** | the same server start |
| B8 `Commit`'s synced mark | **needed** | an acknowledged commit must survive |
| B9 the reader's synced view (F1, fixed in the fork) | **needed**, as the law F1's fix makes true | as netscw |
| B10 bounds (`2^29` threads, `2^62` receipts in `Open.spec`) | **needed** | same statement bounds |
| new: `DB.Sync`, a durable non-crash `Close` | **needed** (defrag) | |
| new: the snapshot's reopen (`WriteTo` image → `Open`) | **needed** (snapshot) | |

## 3. The workload's own proof (no precedent in bbolt)

These items are like netscw §2 and are smaller in places:
- **The model is a flat map of buckets**, about bbolt's `Data` itself. It replaces netscw's persistent tree, so the
  `runOp` refinement and the model closures are simpler: no recursive `rep`, no `treeOf (dump T) = T` induction.
- **Error codes:** besides "no such bucket" there is none to refine. The server panics on etcd's `Fatal` paths, and the
  specs above make each of those unreachable.

New against netscw:
- **Defragmentation under crashes.** The server's generation invariant gets a phase.
  - Before the rename, `db.tmp` is not in the invariant and `db` holds `D` durably.
  - Between the rename and the directory sync, `db` names either inode, and both hold `D` durably: defrag holds `mu`
    exclusively, so `D` cannot change.
  - After the sync, `db` names the new inode. The reopen is `Open.specC`'s.
  - A crash at any point leaves `db` holding `D` durably; a stale `db.tmp` is removed by the next defragmentation.
- **The snapshot:**
  - `WriteTo` through `fileWriter`;
  - the bytes, then `fileHolds` and the reopen;
  - `hashRead` of the copy, then `Close` and `Remove`, under `snapMu` (the file `snap` is the mutex's).

  A crash leaves a stale `snap`, never read; the next snapshot removes it.
- **The shared transaction:** forked readers each hold a fraction of `boltTx`; `Rollback` runs after `wg.Wait`.
- **The server's `mu`:** a `sync.RWMutex`, a reader per connection. It needs the thread bound, which the statement
  already has (`rwmutexMaxReaders`).

## 4. Estimate

A session is one agent working day; netscw §6's ranges are given for comparison.

| work | etcdapi (sessions) | netscw route B |
|---|---|---|
| spikes: pure linearization theorem, B8/B9 laws, first `Open`, session protocol (F1/F2 already decided) | 4–6 | 6–8 |
| bbolt: `View`, `Tx.Cursor` (B2, B3) | 2–4 | 3–5 (B2–B4, B6) |
| bbolt: writer `Prev`/`Last` (B5) | 0 | 1–3 |
| bbolt: durability and first boot (B7–B9) | 3–6 | 3–6 |
| bbolt: bounds (B10) | 0.5–1.5 | 0.5–1.5 |
| bbolt: `DB.Sync`, a durable non-crash `Close` (defrag) | 1.5–3 | — |
| wire, codec, protocol (sessions, shared, defrag requests) | 2–3 | 2–3 |
| server: `runOp` over `Data`, sessions, shared tx, generations | 3–4.5 | 3–5 |
| server: snapshot (writer bridge, image to `Open`, copy's read) | 1.5–3 | — |
| server: defragmentation and its crash phases | 2.5–4 | — |
| abstract log, witness theorem, history invariant | 2–3 | 2–3 |
| checker: flat-map model closures, clients, rounds, receipts | 2–3.5 | 4–6 |
| top level | 1–1.5 | 1–2 |
| **total** | **25–43** | **26–42** (route A, nested: 40–70) |

Without defragmentation, remove the `Sync`/`Close` row and the defrag row (−4 to −7): **21 to 36**. Without snapshots as
well (−1.5 to −3): **20 to 33**. The bbolt side is 7 to 14.5 sessions as approved, against netscw's 7.5 to 15.5 (B2 to
B10). It is 5.5 to 11.5 without defragmentation.

The answer to the question in #88: **restricting to etcd's API makes the proof feasible over top-level buckets without
bbolt's largest refactor (B1).** That saves the 15 to 30 sessions route A adds, the same saving netscw's route B gets by
restricting netscw. It is not much faster than route B. The etcd-specific additions (defragmentation, snapshots) cost
about what the dropped gaps (B4 to B6) and the simpler flat model save. The bbolt durability core
(B7 to B9) is still the riskiest and largest bbolt item, and it is shared with etcd's own crash proofs, so it pays twice.

### Defragmentation, costed separately

Upamanyu approved the program with defragmentation in (2026-12-04, #88 7404006364) and asked for it to be costed on its own.

| defragmentation only | sessions |
|---|---|
| bbolt: `DB.Sync` (non-crash), `DB.Close` of a non-crash database handing back a durable file | 1.5–3 |
| server: `defrag`/`defragdb` (the copy over the root cursor and `ForEach`, the `limit` re-`Begin`s, `FillPercent`), and the generation invariant's crash phases across the `Close`, rename, directory sync and reopen | 2.5–4 |
| **total** | **4–7** (16% of the total) |

Defrag does not dominate, but it has the least precedent, so it goes last (coordinator-E, #88 7404038267). The rest is
proved first with defrag's request served by `server.defrag`, whose `wp_proof` stays a per-function axiom until proved (a trust change, reviewed before it lands), so that nothing else waits
on it. The statement does not change, and `bbolt_etcd_robust` is done only once defrag is proved. The order:
- the durability core (B7–B9);
- the workload's linearization proof and session protocol;
- B2, B3, B10;
- defrag.

## 5. Risks

- **B7–B9:** as in netscw §4. The second sync's phase may not be visible where `Commit` returns, and the first
  `Open`'s crash cases are the largest bbolt unknown.
- **The non-crash `Close` made durable:** the non-crash database's file is outside bbolt's crash invariant. Its
  `OsMeta` must settle after `Close`'s `fdatasync`. If the non-crash proof does not track it, defrag's temporary database
  must be opened in crash mode, which `Open.specC` does not cover: it needs an existing durable file and options that
  sync.
- **`Tx.Cursor`:** the root's entries have nil values. The public `boltCur` is over `bktEnts` (key, value) lists, so
  the root cursor may need its own entry list (`rootEnts`) and `First`/`Next` specs for it.
- **The snapshot's image bytes:** they come from a stream of `Write`s. Tying `WriterStream`'s per-byte candidates to
  `boltImage`'s values (the `xs.map Prod.fst` of `fileHolds_of_image`) needs the file's bytes to have no crash
  candidates that matter. The file is never read after a crash, so non-crash ownership suffices.
