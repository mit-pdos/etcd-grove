# The proof of `netscw_robust`: plan and estimate (2026-12-03)

The plan for proving `netscw_robust.spec` (`Spec/github_com/mit_pdos/etcd_grove/examples/bbolt/netscw/TopLevelRobustness.lean`,
definitions in `Proof/.../examples/bbolt/netscw/TopLevelDefs.lean`; program `examples/bbolt/netscw`, branch
`bbolt-scw/2026-12-03` at `e8035a75f1`). No proof is written yet. The plan follows the `dsverify` skill's spec-first phases
(`SPEC-FIRST.md`): decisions, then spikes on the riskiest steps, then the interface, review, freeze, and the proofs.

**Summary.** The statement **cannot be proved as it stands**. Two findings make it false in the model (§1: F1, F2). F1 is a
real bbolt bug, reproduced on ext4 with real power losses (2026-12-04). F2 is not a bug on the stock-ext4 configuration (measured):
the model is more conservative than ext4. Each needs a decision before the interface is drafted. bbolt's proved API covers the
server only in part (§3). Its data model has top-level buckets only, while netscw nests buckets up to depth 3. That one gap,
lifting bbolt's 190k-line proof to nested buckets, would more than double the cost. The recommended route is in stages:
netscw over top-level buckets first, then nested buckets as bbolt's stage S3. Estimates are in §6, questions for
Upamanyu in §8.

## 1. Findings that block the statement as written

**Decided 2026-12-04 (Upamanyu; branch `bbolt-f1f2/2026-12-04`).** F1: fixed in the goosed fork
(`upamanyus/bbolt@9084601`, `writeMeta` holds `metalock` across the meta sync; the pin of project
`bbolt`); `Tx.writeMeta`'s proof re-checked, its spec unchanged, so the reader's "synced only" fact is
still to be stated in bbolt's specs (B9 becomes that law, no server barrier). F2: the file extension
now models ext4 (a file's `fsync` commits its own creation, `OsState.commitCreated`;
`examples/osfs/semantics/meta_file_fsync.go`, pending review), so no program change. The text below
is the plan as of 2026-12-03.

**F2 superseded 2026-12-09 (PI: no fs promise that fsync(2) disclaims).** The file extension no longer lets a
file's `fsync` commit its creation (`OsState.commitCreated` deleted; `meta_file_fsync.go` rewritten; ledger
2026-12-09), so (b) is withdrawn and the program is fixed instead, a variant of (a): netscw's `Server` calls
`syncDir(d.Dir)` (`os.Open`, `Sync`, `Close`, as etcdapi's) right after a successful `bolt.Open` and returns on
its error, before it serves; `bolt.Open` keeps creating the file. The proof of `Server` then gets the name's
durability from the directory's `Sync` (`osLogLb` past the create entry to `osCommitLb`), as etcdapi's `Server`
does (branch `fsdir-fix/2026-12-09`). Q2 below is answered by this.

**F1: a reader can see a commit that a power loss then undoes** (`issues/bbolt-reader-sees-unsynced-commit.md`,
`blocks-proof: yes`; reproduced 2026-12-04, below). `Tx.writeMeta` releases `metalock` after the meta page's `writeAt` and before its `fdatasync`. A
`View` that begins in that window reads the new commit and its answer reaches the checker. A power loss before the
`fdatasync` then brings the file back at the previous meta page. The writer `W` has an unknown outcome (pending), the known
`View` saw `W`'s value, and the next audit does not see it. No linearization exists, so `Check` panics. The model allows
this execution: `OsCrash` loses unsynced bytes, and `BoltCrashDb` only rules out a torn meta page. bbolt's frozen specs
allow it too: `Tx.Commit.spec` fires its update at the meta write, and `boltCrashRec` falls back to `Dl` until the commit
is synced. The netscw tests did not catch it: the window is a few milliseconds, and until `robust-powerloss/2026-12-03`
the harness's power losses were ineffective (`notes/robustness.md`).

**Reproduced** (2026-12-04, `TestReaderSeesUnsyncedCommit`, `issues/bbolt-reader-sees-unsynced-commit/`): a child process
commits `k = 1, 2, ...` and runs `View`s, reporting each new value over a pipe to the test process; the test cuts power
(dm-flakey drops writes, as the fixed harness does), kills the child, remounts, reopens and reads `k`. Results:
- no widening, random cuts: 0 lost reads in 100 trials, although 67 of them held a value read before its `Update`
  returned. dm-flakey cannot drop a write already submitted (`dmsetup suspend` waits for it), so this harness cannot cut
  inside a fast disk's sync;
- a slow disk (dm-delay on every write, bbolt unmodified): 19/100 at 5 ms, 23/100 at 20 ms (random cuts); 20/20 at
  100 ms (cut at the first report); 10/10 on upstream `main` (`d0fa177`) and 10/10 on v1.5.0;
- bbolt's own failpoint `beforeSyncMetaPage` at `sleep(3000)` (`make gofail-enable` in a copy of the fork): 5/5.

No trial lost an acknowledged commit; every reopened database passed `Tx.Check`. Still on upstream `main`
(`tx.go:606-615`). Not reported upstream (no matching issue; #1335 is a related but different bug).

**Fix options** (Q1):
- (a, recommended) the server makes a read-only transaction's view durable before answering it, in `serve` after `View`
  and in `serveSession` at a read-only session's end. Either `db.Sync()` (a new crash-mode `DB.Sync` spec: an
  `fdatasync` after the reader's `Begin` syncs the version it saw, because that meta write is no longer in flight), or a
  barrier `db.Begin(true)` + `Rollback()`: the writer lock waits for the in-flight commit's second sync, and
  `boltCrashRec_new`'s internals already carry that synced mark (`regX`). Writable transactions need nothing: `Begin(true)`
  sees only synced data, and an acknowledged `Commit` is synced.
- (b) Weaken the checker, so that reads of unacknowledged commits may be undone by a crash. This does not fit porcupine's
  model without a crash event in the history, and it would state less than bbolt users need.

**F2: the database file's name is never made durable** (`nonissues/bbolt-create-dir-not-synced.md`, recorded
`blocks-proof: no` for etcd; it **blocks this proof**). The first `bolt.Open` creates `d.dir/db` and never `fsync`s
`d.dir`. In the file extension, `Fsync` of a file "commits no name" (`GooseLang/Ext/Fs/Impl.lean`, `"Fsync"`). So after
the first boot's acknowledged commits, a crash may leave no `db` at all. The next boot then creates an empty database, the
audit reads `∅`, and the checker panics. On the stock-ext4 configuration (ext4) a file's `fdatasync` commits the journal transaction
that created it, so this is a gap in the model, not a bug of the stock-ext4 configuration. **Measured** (2026-12-04, `TestNewFileNameSurvivesPowerLoss`,
`nonissues/bbolt-create-dir-not-synced/`): after `bolt.Open` and one `Update`, power cut at once, directory never synced,
the file and the commit survived 100/100 (after `Open` alone, the file 100/100); a plain unsynced file (the control) was
gone 100/100. So F2 is the model's conservativeness, not a bbolt bug on the stock-ext4 configuration. **Fix options** (Q2):
- (a) the server creates `d.dir/db` (`os.OpenFile(O_CREATE)`), `fsync`s `d.dir`, and only then calls
  `bolt.Open`, which initializes an empty file. This is the user-side fix the nonissue names. It needs `os` specs over
  `fsExt` that the WAL proof already has.
- (b) a trusted change to `fsExt`: a successful `fsync`/`fdatasync` of a regular file commits its own creation (ext4's
  behavior, measured above; it needs its semantics example in `examples/osfs/semantics/`). It costs no program change and
  makes the model match the stock-ext4 configuration, but adds trust. With the measurement, either is defensible: (a) adds no trust, (b) keeps the
  approved program.

## 2. The proof's shape

**Top level** (template: `KvRaft/.../kvsimple/TopLevelRobustness.lean`, `Net/Statement/DistCrashAdequacyKvnet.lean`):
- `Net.robust_of_dist_crash_adequacy_fsT` (`Net/Statement/DistCrashAdequacy.lean`) at `Q := bbolt.BoltCrashDb`, `X := emp`.
- netscw's own instances for `netscwSemantics`: `HasExt`, `FsSemOk` (`Fs.fsSemWithS_ok etcdSQ _ (Fs.noIoErr_noMapLockErr_keeps
  allIo allIo)`) and `GooseCrashInterp`, after `etcdstart/NetExtsCrash.lean`. `kvraftExts_hasFs` is `rfl` against
  `fs_semantics` and does not fit.
- The case split on `WellFormed`, as kvsimple's: a malformed deployment gives empty `Pc`/`Ps`.
- **The start** allocates the address's protocol (`addr_set_proto`), the abstract history (§2.3) and the checker's share.
- **The crashing machine** has generations `netPc L = addrProto … ∗ histGlobals ∗ srvGen L`. `srvGen` is "no file yet" or
  "the file `db` holds `D` durably (`fileHoldsMDurC`), and `D` is the state at the durable end of the abstract log".
- **A crash**: `boltCrashRec_crash` gives `D' ∈ {Dl, Dn}`. A ghost step truncates the abstract log to `D'`, legal because
  only an unsynced entry can be dropped (§2.3).

### 2.1 The server (crashing machine)

`Server`:
- `Open` is crash-aware: first boot (absent, empty or partly initialized file) or restart (`Open.specC`).
- Then `Listen` and the accept loop, one goroutine per connection, each with its `threadTok` (lent to a reader's `Begin`).

`serve`/`serveSession`:
- `recv` decodes a request whose bytes meet the address protocol `P`, so they are a whole encoded request (codec round
  trip, §2.4).
- The transaction runs through bbolt's specs.
- The answer is a frame meeting `Q`.

`runOp` refines the model: for each of the nine kinds, at the root and in a bucket, its result and its effect on bbolt's
`Data` equal `apply` on the abstraction `treeOf(D)`, with the `DeleteBucket("")` latitude `allowed` already has.
Sub-pieces:
- `scanCursor`: `Seek`/`Next`/`Last`/`Prev` give `bktEnts` in order, so they give `scan`.
- `dumpBucket`/`dumpRoot` (`ForEach`/`Tx.ForEach`) give `dump`.
- `code`: bbolt's error values.

Linearization points:
- **read-only**: `Begin(false)`'s update, at the meta copy.
- **writable that commits**: `Commit`'s update, at the meta write. The base equals the state at `Begin(true)` because the
  transaction holds `rwlock` (`boltTx_base`).
- **writable that rolls back**: any point while `rwlock` is held, e.g. right after `Begin(true)`.

### 2.2 The checker (stable machine)

- `Check`/`checkRound`: the fork loop with `sync.tokJoin` (one adder), `wg.Wait`, `audit`, then `CheckOperations` returning
  true (porcupine's spec: true iff `Linearizable`).
- `client`/`oneShot`/`session`/`dial`/`roundTrip`/`random*`.
- `history.now`/`add` under `h.mu`: the invariant ties every clock reading to the abstract log's durable length at that
  reading.
- The model closures (`modelFrom`'s `Init`/`Step`/`Equal`/`Hash`) against a Lean `runTxn` over an abstract tree. Template:
  kvwitness's `ModelDefs`/`Model`, about 750 lines for a flat map.
  - The trees: a recursive persistent `rep`, each node's maps read-only, subtrees shared.
  - `Equal`: soundness only, `sameTree` by induction over any iteration order (`wp_map_for_range`).
  - `Hash`: memory safety only.
  - `ioOk`: boxed `Txn`/`Outcome` with read-only nested slices.
  - `treeOf (dump T) = T` for the audit.

### 2.3 The invariant that makes porcupine accept

**The abstract log** is global ghost state, shared by both machines:
- entries `(txn token, tree after)`, appended at each commit's linearization point;
- a monotone **durable length** `δ`, raised when an entry's commit is synced: `Commit` returned, or the server's F1 barrier
  for an entry a reader saw;
- a crash truncates the log to `δ` or `δ + 1`, matching the record's `Dl`/`Dn`; entries `≤ δ` survive every crash.

**Evidence** an operation holds when its outcome is known:
- **a writable commit**: its entry's index `k`, `k > δ(call)`, entry `k` durable before `ret`;
- **a read-only transaction or a writable rollback**: it read the state after entry `k`, `k ≥ δ(call)`, `k` durable before
  `ret`, which is why F1's fix is needed.

The real-time order follows. If `ret A < call B`, then `A`'s index is at most `δ(call B)`, which is at most `B`'s index;
a write appended after `call B` has an index above `δ(call B)`.

**The witness** (a new pure theorem, `LinTheory.LogOk.linearizable` adapted to one flat history with infinite returns),
the round's log prefix up to the audit's index, in order:
- each write at its index;
- each read after the write of its index, reads at one index ordered by call;
- every unknown-outcome operation not in the prefix at the end, where `never` returns and `Step` accepts any unknown
  outcome.

**Rounds**: `roundInv` passes on that `r.start` represents the state at the audit's index (durable), and that `r.pending`
holds the tokens of the unknown writable commits. A pending transaction that already landed at an index `≤ k` goes at
the end of later rounds; one that lands later goes at its index. Each token lands at most once (one connection, one
commit).

### 2.4 Wire and protocol

- `enc`/`dec` with sticky `ok`. Round trip: `d.b = enc x ++ r` gives `x` and `r` back with `ok` unchanged (kvraft's
  `Codec.lean` pattern: `decU64_enc`, `decB_putB`).
- `send`/`recv`/`readFull` with deadlines: `deadline_au` with `rdlTok` from `dial_rdl_au`/`accept_*rdl_au`, one
  `c.Write` by `write_acc`.
- **The address protocol** `P`/`Q` (template: lib/remote's slot, `Net/Proof/.../lib/remote/Defs.lean`):
  - one-shot: the frame of a request carrying the client's ghost token, answered by its outcome's frame;
  - **sessions**, which have no precedent: `Begin(w)`, then `reqOp` frames whose operations the client chooses as it goes,
    each answered by its result in the session's transaction; then `reqEnd(commit)`, answered by the end's code. `Q` is
    tied to what the client sent (`sentLb`) and to the token's slot in the abstract log.
- A request dialed to a dead incarnation may be accepted by the next one (net D16). Its token's slot is global, so a later
  generation can still serve it.
- Frames above `maxFrame` end the connection, giving an unknown outcome.

## 3. What exists and what is missing

**Reusable, closed:**

Porcupine:
- `CheckOperations.spec` (`Spec/github_com/anishathalye/porcupine/`; v1.3.1; returns true iff linearizable; premises
  `isModel`, `opsIoOk`, `HistOk`: fewer than `2^60` operations, `Call ≤ Return`);
- `Theory.IsLinearization`.

The net extension:
- `Listen`, `Accept`, `DialTimeout`, `Read`, `Write`, `Close`, the deadlines;
- `Proto.lean`'s `addrProto`, `sendTok`, `recvTok`, `sentLb`;
- crash semantics: listeners dropped, connections cut, re-listening free.

The standard library:
- `time.Now`, `Time.Add`, `rand.Intn`, `sync.Mutex`, `sync.tokJoin`;
- the fork-token lemmas;
- `scw.AddrOk`.

bbolt (3 axioms, all outside this path; 0 `sorry`):
- `Open.spec`/`Open.specC`, `DB.Begin`, `Tx.Commit`, `Tx.Rollback`, `Tx.Bucket`;
- `Bucket.{Get,Put,Delete,Cursor,ForEach}`, `Cursor.{Seek,Next,Last}`, `Cursor.Prev` (readers only);
- `Tx.{CreateBucket,CreateBucketIfNotExists,DeleteBucket}`;
- the crash record (`boltCrashRec_*`, `boltCrashRec_crash`).

Templates:
- kvsimple/kvraft (crash generations over net+fs, closed);
- lib/remote (framing, retries, one slot per connection);
- kvwitness (porcupine model closures, closed);
- lintest's `LinTheory` (the log-to-linearization argument);
- etcd/dist's `crash/BackendKeep.lean` (a crash-aware invariant over `boltCrashRec`).

**Missing in bbolt** (`notes/bbolt-specplan-convergence.md`'s stages S1, S3, S4, S5; each is a ledger entry
`notes/specs-only/ledger.md` when made):

| # | gap | stage | kind |
|---|---|---|---|
| B1 | **nested buckets**: `Data` is depth 1, `fileHolds` forbids nesting. netscw reaches depth 3 (`randomPath` up to 2, then `CreateBucket` inside) through `Bucket.Bucket/CreateBucket/CreateBucketIfNotExists/DeleteBucket` | S3 | new model, every shape invariant |
| B2 | `DB.Update`, `DB.View` (the `managed` flag in `boltTx`'s invariant, `defer`'s rollback) | S1 | new specs |
| B3 | `Tx.ForEach`, `Tx.Cursor` (the root) | S1 | new specs |
| B4 | read-only arms: `ErrTxNotWritable` from `Put`/`Delete`/`Create*`/`DeleteBucket`/`Commit` in a reader; named errors `ErrKeyRequired`/`ErrBucketNameRequired` (now only `err ≠ nil`); `Rollback` of a closed tx (after a failed `Commit`) | S1 | spec strengthening |
| B5 | `Cursor.Prev` (and `Last`'s termination) in a **writer**. Go has a real bug there (`issues/bbolt-cursor-prev-empty-leaf.md`, not fixed in the fork), unreachable in netscw: three names per bucket, so every bucket is one leaf (`splitTwo` splits only above 4 entries). Needs a writer spec with a shape premise, proved in bbolt's writer-cursor invariants | new | spec + internal proof |
| B6 | `Open` with `nil` options (`DefaultOptions`) | S4 | spec extension |
| B7 | **crash-aware first `Open`** of an absent, empty or partly initialized file (pure part done: `openOK_initPartial`); etcd's open `memberFirstCrash.law` needs the same | new (S5) | spec + crash proof |
| B8 | **`Commit`'s synced mark**: `Tx.Commit.spec`'s success post gives no sync evidence; the record learns it only at the next `Begin(true)` (`boltCrashRec_new`). An acknowledged commit must be `Dn` after a crash: a persistent `boltSynced γ ν` in the post (crash mode) and a law `boltCrashRec_synced : boltCrashRec γ i Dl Dn ∗ boltSynced γ ν ⊢ boltCrashRec γ i Dn Dn` at the record's version | S5 | changes a frozen post (callers ignore the new conjunct) |
| B9 | F1's barrier: `DB.Sync` in crash mode (syncs every version published before it), or a public law that `Begin(true)` gives the synced mark of its base | S5 | new spec or law |
| B10 | **bounds**: `Open.spec` needs `ThreadBoundLe GF (2^29)` and `ReceiptBoundLe GF (2^62)`; the statement has `2^30` threads (`rwmutexMaxReaders`) and `2^63` steps | bounds | raise bbolt's to the code's limits, or restate (Q4) |

**Missing in netscw:** everything: about 57 Go functions (`Code/.../examples/bbolt/netscw.lean`), all new proofs, with the
templates above.

**Bounds inside netscw.**
- `HistOk`'s `2^60` operations per round, from the `2^63`-step bound: the history's adds cost at least 8 steps each, and
  receipts (`⧖`) count them. lib/remote takes a premise here; we may not.
- The `int64` clock below `2^63`: one receipt per `now()`.
- The wait group with an unbounded number of `Add(1)` from one adder: `tokJoin` covers it.

## 4. The riskiest pieces, and the spikes to run first

Spike in this order. Each spike is timeboxed and ends in a written result in this file.

1. **F1 in Go**: done (2026-12-04), reproduced (§1); F2 measured, not a bug on the stock-ext4 configuration (§1).
2. **The pure linearization theorem** (§2.3; one session). The flat history with infinite returns, durable-length bounds,
   read tie-breaking, rounds with pending carry-over, and a crash truncation, in pure Lean with no Iris. If it does not go
   through, the invariant is wrong. Cheap, and everything rests on it.
3. **bbolt's durability laws** (B8, B9; one to two sessions). State `boltSynced`, the post of `Commit` and the
   barrier/`Sync` law, and prove them from the internals: `syncedE`, `regX`, the crash invariant's phases
   (`Proof/go_etcd_io/bbolt/Crash/`). Risk: the second sync's phase may not be visible where `Commit` returns.
4. **The crash-aware first `Open`** (B7; two sessions to a verdict). The init branch in crash mode over
   `openOK_initPartial`, with F2's fix (a). This is the largest unknown on the bbolt side, and etcd needs it too.
5. **The session protocol** (§2.4; one session). Write `P`/`Q` with the token slots and prove `serveSession`'s and
   `session`'s skeletons against `sorry`'d bbolt specs. Nothing in the repository has several dependent round trips under
   one open transaction.
6. **The writer's `Prev`** (B5; one session). Find the shape fact (every bucket one leaf while it has at most 4 entries)
   and whether bbolt's writer invariant can expose it as a law.

## 5. Phases after the spikes

1. **Interface**, building with `sorry`:
   - the abstract log and its laws;
   - `P`/`Q`;
   - the per-generation `srvGen` and its crash law;
   - netscw's cross-package specs (`Server`, `Check`, `serve`, `checkRound`);
   - the bbolt additions B2 to B10 (ledger entries first);
   - the top-level proof written against them.
2. **Review**: one fresh `spec-reviewer` round, the repairs checked once.
3. **Freeze**: tag `bbolt-netscw-frozen`, Upamanyu's approval of the bbolt spec changes.
4. **Prove**, in parallel:
   - (i) bbolt additions;
   - (ii) server;
   - (iii) checker and model;
   - (iv) wire;
   - (v) top level.

   Track with `etc/tcb-collections/netscw.txt`, driven to empty.

## 6. Estimate

Line counts are new or changed Lean. A session is one agent working day.

| work | lines | sessions |
|---|---|---|
| spikes (§4) | 2–4k (kept as the start of the real proofs) | 6–8 |
| bbolt S1-type additions (B2–B4, B6) | 5–9k | 3–5 |
| bbolt writer `Prev`/`Last` (B5) | 1.5–4k | 1–3 |
| bbolt durability and first boot (B7–B9) | 4–9k | 3–6 |
| bbolt bounds (B10) | 0.5–2k | 0.5–1.5 |
| netscw wire, codec, protocol | 4–6k | 2–3 |
| netscw server (`runOp` refinement over `Data`, sessions, generations) | 6–9k | 3–5 |
| abstract log, witness theorem, history invariant | 3–5k | 2–3 |
| netscw checker (model closures, client, rounds, receipts) | 7–10k | 4–6 |
| top level (instances, bridge, start, crash) | 1.5–2.5k | 1–2 |
| **total, top-level buckets only (route B)** | **35–60k** | **26–42** |
| bbolt S3, nested buckets (B1): `Ent` model through `Inv/Shape*`, spill/rebalance of inline nested buckets, recursive `DeleteBucket`, nested `Bucket.*` specs | +25–50k (touches 79 of bbolt's files) | +15–30 |
| **total with nested buckets (route A)** | **60–110k** | **40–70** |

The ranges are wide because the bbolt-side items (B5, B7, B8) depend on what the spikes find in bbolt's internals.

## 7. Spec changes to existing specs (each a ledger entry before the edit)

- `Tx.Commit.spec`: the success post gains `boltSynced γ (ν + 1)` in crash mode (B8). Callers: the etcd backend and
  etcd/dist (unchanged proofs, the conjunct dropped).
- `Open.spec`/`Open.specC`:
  - `nil` options (B6);
  - the thread bound `2^29` raised to bbolt's real limit, below `2^30` minus `Commit`'s spare reader slot;
  - the receipt bound `2^62` raised to `2^63` (B10);
  - a new crash-aware first-boot form (B7).
- `Bucket.Put`, `Tx.CreateBucket`, `Tx.CreateBucketIfNotExists`: the named error values; the read-only arms (B4).
- `Cursor.Prev`/`Cursor.Last`: a writer case under a shape premise (B5).
- New (no frozen text changes): `DB.Update`, `DB.View`, `Tx.ForEach`, `Tx.Cursor`, `Tx.Rollback` of a closed tx,
  `DB.Sync` (crash mode), and with route A the nested `Bucket.*` specs and the `Ent` model (`SpecPlan`'s `Model.lean`,
  converging).
- If F2 is fixed by (a), netscw's `Server` calls `os.OpenFile` and a directory `Sync`: their `fsExt` specs exist (the WAL's).

## 8. Questions for Upamanyu

1. **F1** (§1): may the server make a read-only transaction's view durable before answering it? With `db.Sync()`
   (recommended for readability; a new crash-mode `DB.Sync` spec) or a `Begin(true)`/`Rollback` barrier (cheaper to prove
   from existing internals)? The statement's text would not change; the header would say the server syncs before
   answering a read.
2. **F2** (§1; measured: ext4 keeps the name, 100/100): the program fix (the server creates `db` and syncs `d.dir` before
   `Open`; no added trust) or a trusted `fsExt` change matching the stock-ext4 configuration (a file's `fsync` commits its creation)?
3. **Nested buckets**: route B first (restrict `randomOp` to key operations in top-level buckets and bucket operations at
   the root, prove netscw over bbolt's current model, then widen the workload once bbolt's S3 lands), or route A (S3 first,
   the approved workload unchanged)? Route B changes the approved program and statement header; route A roughly doubles
   the cost and puts bbolt's largest refactor on the critical path.
4. **Bounds**: raise bbolt's `Open` bounds to the code's limits (`2^30` threads less the spare slot, `2^63` receipts;
   preferred, per "bounds at code limits"), or land an interim statement at `2^29` threads and `2^62` steps?
5. **B8**: approve changing the frozen `Tx.Commit.spec`'s post (a new conjunct, no caller breaks)?
