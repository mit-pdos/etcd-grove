# Defragmentation and hash checks: phase 2 (specs) and phase 3 (proof plan)

Branch `defrag-proof/2026-12-17` (off `defrag-hash/2026-12-15` @ `625b71faf4e`, `lean` merged at
`ec7e1eb0627`). Lead: defrag-proof lead for coordinator-E; target #92 (Frans, 7751370105, 7754198853,
7789920400). The phase-0/1 plan is `coord03-notes/2026-12-07:defrag-hash-plan.md`. Status: **draft, not
reviewed**. Nothing here changes a trusted statement yet; the deployment mirror's Lean text is proposed
outside the repository (it is trusted text) and listed below.

**Status (2026-12-19, landing 2b-3 stage 3b):** `Defrag` is proved in both modes (`Defrag`, `defrag`,
`defragBlocking`, `defragNonBlocking`, `finishDefrag` mode-generic and linked; "Stage 3b as built"). Row 6, the
server's `Defragment` over these specs, remains.

## 0. Findings first

1. **The approved statement is false at the fork's pin** (`issues/etcd-hashkv-stored-compaction-hash-differs.md`,
   test fails on etcd-io/etcd main `83327da60` and on the fork's `319645612` and `8b012706e`): the hash
   a compaction stores at `(rev, prev)` differs from the hash a member that has not applied that
   compaction computes at the same `(rev, prev)` when no key is live at `rev` and one was at `prev`.
   The maint workload compares exactly these (any two answers at the same revision and compaction
   revision), and `PeriodicCheck`/`CompactHashCheck` alarm on them. Reachable in `etcd_robust`'s
   deployments (kv's transactions may delete every key; the compact workload or an auto-compactor; a
   lagging member). PR #22515 (in the fork) does not fix it. **Needs a fork fix, approved, before the
   agreement can be proved** (two candidates in the issue). Specs below are written for the fixed code
   (`storedFresh.law`); nothing else in this milestone depends on the choice.
2. **The phase-2 open point is answered yes**: `etcd_safe`'s invariant already ties each member's mvcc
   state to the full history (`MvccState.log`, every revision with tombstones, sub-revisions, lease ids)
   and the compaction revision (`crev`), both pure functions of the applied prefix (`kvModel γk A`,
   `crevOf γk A`, `InvRequest.lean:441, 1942`; `kvApplied`, `:2021`), the bbolt `Key` bucket to that
   history up to what a compaction at `crev` may delete (`bucketLog`, `InvStore.lean:3588`; on disk
   `mvccImage`/`entsCutAt`, `CutDefs.lean:66`), and `treeIndex.Keep` to a pure function of it
   (`keepOfIs`). A crash restores the same `(log, crev)` (`srvCrashImageK`, `memberRestartK`). What is
   not fixed by the log: the compaction's progress (`entsCutAt`'s cut, the `u` flag) and the index's
   per-key cut levels, which is exactly what `hashCut.law` must show the hash does not see.
3. **No new trusted CSL spec for `hash/crc32`**: `hash/crc32` is translated with its bodies in this
   repository (crc32-hooks2, 2026-11-22) and `digest.Write`/`Sum32`/`New`/`MakeTable` are proved over the
   pure `crc32c` (`Spec/hash/crc32/`, `Proof/hash/crc32/`); the only trust is the existing Go reference
   implementation `models/hash/crc32/model.go` (`archUpdateCastagnoli` computes `crc32c`). The hash's
   determinism also rests on the existing trusted `proto.Marshal` spec returning `mvcc.kvEncode kv` (an
   opaque function, already in `etc/tcb-baseline.txt`): it becomes load-bearing for a new property
   (members encode the same `KeyValue` to the same bytes; true of protobuf-go for a message without
   maps or unknown fields, in one binary), with no change to its text. Section 5 gives the axiom text the
   plan asked for, for review, with the recommendation not to add it.
4. **The feature gate's spec must change shape** (untrusted): `NewDefaultServerFeatureGate.spec` hands
   out persistent `featureIs fg f b` facts (`features/Defs.lean:136`), which `SetFromMap` falsifies;
   the server's `featureGate(c, lg)` now calls it. And `SetFromMap` logs
   `fmt.Sprintf("feature gates: %v", f.enabled)` of an `*atomic.Value`: a `%v` of a pointer to a struct
   holding an `any`, whose Perennial `fmt` model is the riskiest unknown of (b).
5. `k8s_robust` carries the mirror change automatically (its `deploymentLit` embeds `etcd_dist.deploymentLit`
   and its members run `etcd_dist.serverProg`), and `examples/k8s/dist`'s `WellFormed` accepts any
   corruption-check configuration and `BlockingDefrag`: its proof needs (b) too, or its Go `WellFormed`
   rejects the new fields (a statement change, which would shrink it; not proposed).

## 1. The vocabulary (committed: `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/HashModel.lean`, defs tier)

Pure: `hashWrites`, `hashInput`, `kvHashOf` (the hasher over a walk of `KvEnt`s, `crc32c` of `"key"` and
each written entry's key and value), `keepOf`, `hashKeep`, `hashFilt` (`store.hashByRev`'s keep set and
filter, #22515 included), `hashOfLog L c r` (a member's answer as a function of its history and
compaction revision), `cutEntsAt`, `compactHashOf` (the stored hash), and three laws stated as
`abbrev … .law : Prop` (no proof, no `sorry`): `hashCut.law` (the hash does not see the compaction's
progress), `hashPrefix.law` (the hash at `r` depends on the history up to `r`), `storedFresh.law` (stored =
fresh; **false at the pin**, finding 1). Not built yet: the build VM was unreachable all session
(`/shared/tmp/vm/unreachable`, 2026-12-17T00:09Z) and local full builds are off (disk at 99%); its
imports are `mvcc.CutDefs`, `mvcc.InvCompact` and `Spec.hash.crc32.Model`.

**Member agreement** then needs no new invariant: an answer `(r, c, hv)` of any member satisfies
`hashAnswerOk γk r c hv := ∃ A, srvRLogLb-style committed prefix A ∗ ⌜r < (kvModel γk A).length ∧ hv =
hashOfLog (kvModel γk A) c r⌝` (persistent); two such answers at the same `(r, c)` have comparable `A`s
(prefixes of one committed log), `kvModel` is monotone in `A` (a law to state: `kvModel_prefix`), and
`hashPrefix.law` makes the two hashes equal. The compaction revision `c` need not be the member's: the
hash is a function of it.

## 2. The specs (drafts; ledger entries in `notes/specs-only/ledger.md`, 2026-12-17)

Each: where it goes, its statement, what trusted text it changes and the polarity. "Untrusted" = a proved
spec (a theorem today) or a new spec to be proved; no axiom.

### (c) client

**`clientv3.maintenance.{Defragment, HashKV, AlarmList}`** (new; `Spec/go_etcd_io/etcd/client/v3/`). Not
translated today (`Code/go_etcd_io/etcd/client/v3.toml`'s list has `NewMaintenance`,
`RetryMaintenanceClient` only): add `maintenance.{Defragment,HashKV,AlarmList}`,
`retryMaintenanceClient.{Defragment,HashKV,Alarm}`, `Client.{Defragment,HashKV,AlarmList}` (promoted:
`MethodUnfold` only) and `Client.Dial` (`HashKV`/`Defragment` dial a fresh `*grpc.ClientConn` to the one
endpoint, `resolver.New(ep)`, and close it). Statements, over the existing client vocabulary
(`clientOk`-style handle `cl`, the context `ctx`, an endpoint `ep` of member `i`):

```lean
-- Spec/go_etcd_io/etcd/client/v3/maintenance__HashKV.lean
abbrev maintenance.HashKV.spec : Prop :=
  ∀ (m : Loc) (cl : ClientH) (ctx : GoInterfaceOk) (ep : GoString) (rev : w64),
  {{ isPkgInit pkg_id.go_etcd_io.etcd.client.v3 ∗ maintenanceOk m cl ∗ context.libCtxOk ctx ∗
      clientEndpointOk cl ep }}
    m.HashKV(ctx, ep, rev)
  {{ (resp : Loc) (err : GoInterface), RET (resp, err);
      ⌜err ≠ nil⌝ ∨ (⌜err = nil⌝ ∗ ∃ r c hv, hashKVRespIs resp r c hv ∗ hashAnswerOk cl.γk r c hv) }}
```

`Defragment`: returns (no data claim: the response is empty; `err` any). `AlarmList`: `err ≠ nil`, or the
response's alarms `as` with `⌜∀ a ∈ as, a.Alarm ≠ CORRUPT⌝`. The last two facts are the cluster's (below),
carried by the server's answers through the gRPC model as for `Get`.

**The `Maint` client's proof** (`client.RunMaint`, `maintRound`, `defragOne`, `hashCheck`,
`alarmCheck`, `pickInt`): no new spec beyond the three; `hashCheck`'s panic is unreachable by
`hashAnswerOk`'s agreement lemma, `alarmCheck`'s by `AlarmList`'s post.

### (c) server

**`v3rpc.maintenanceServer.HashKV`** (new; today names-only, reached through
`authMaintenanceServer.HashKV.spec`'s `guardedOk2` contract): `ms.hasher.HashByRev(r.Revision)`, then the
response `{Header{Revision: cur}, Hash, CompactRevision, HashRevision}`; post: `err` is
`ErrCompacted`/`ErrFutureRev`'s gRPC error, or the response with `hashAnswerOk γk h.Revision
h.CompactRevision h.Hash`. **`maintenanceServer.Defragment`**: `EtcdServer.Defragment` (`bemu.RLock`,
`be.Defrag()`), any error; frame: the backend's images unchanged (below). **`maintenanceServer.Alarm`**:
`EtcdServer.Alarm` (spec exists, `authRaftOk` contract: #89 step 3 must cover alarm requests in
`reqPropOk`), post: a `GET`'s alarms hold no `CORRUPT`.

**`EtcdServer.Defragment`** (new, `server.go`): `s.bemu.RLock(); s.be.Defrag(); RUnlock`; concurrent with
apply (the backend's batch lock inside `Defrag`), with snapshot restores excluded by `bemu`.

### (d) mvcc: the hash stated

| function | today | draft post |
|---|---|---|
| `kvHasher.WriteKeyValue` (proved) | the digest changes | the hasher's digested bytes grow by `k ++ v` iff `hashWrites` (abstract state `kvHasherAt h c r K filt bs`: digest `= crc32c 0 ("key" ++ bs)`) |
| `newKVHasher` (proved) | `kvHasherOk` | `kvHasherAt h c r K false []` |
| `kvHasher.Hash` (proved) | fields only | `{Hash := crc32c 0 ("key" ++ bs), CompactRevision := c, Revision := r}` |
| `unsafeHashByRev` (proved) | some hash | `es = ents.map KvEnt.pair → r.Hash = kvHashOf prev rev K (exactKeep ∨ K ≠ ∅) ents` |
| `store.hashByRev` (proved) | some hash | `err = nil → ∃ L, mvccLogLb γ L ∗ ⌜h = ⟨hashOfLog L c r, c, r⟩ ∧ r < L.length⌝` (new API predicate `mvccLogLb`, persistent, sealed in `mvcc/Api.lean`; `hashCut.law` discharges the walk's cut) |
| `hashStorage.HashByRev` (proved) | some hash | the same post (stored hashes by the new `hashesR` invariant + `storedFresh.law`) |
| `hashStorage.Store` (proved) | stores | premise: the hash is `compactHashOf L prev r` for some `mvccLogLb γ L` |

`hashesR` (`HashDefs.lean:51`) gains, per stored hash `h`, `∃ L, mvccLogLb γ L ∗ ⌜h.Hash = compactHashOf L
h.CompactRevision h.Revision⌝`; `scheduleCompaction`'s proof supplies it when `prevCompactionCompleted`
(it needs the store invariant "finished = scheduled ⇒ the cut at `crev` is complete", a new conjunct of
`InvStore`'s `compactRes`: the riskiest internal invariant change, `InvStore` has ~60 importers).

### (d) backend: defragmentation

**`backend.Defrag`** (new in `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Defrag.lean`,
SpecPlan's statement in the main tree's vocabulary):

```lean
abbrev backend.backend.Defrag.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (b : Loc) (qo : Qp),
  {{ isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗
      bOpen γ qo ∗ wbTok γ ∗ defragOk γ b }}
    b.Defrag()
  {{ (err : GoInterface), RET #err; bOpen γ qo ∗ wbTok γ }}
```

Every view (batch, readers', committed, durable) unchanged by `Defrag`: the frame says it (the views are
the invariant's, not handed in). `defragOk γ b` (new, persistent): the registry `safeRangeBucketNames`
holds only buckets whose puts append above every key (`key` only, `schema/bucket.go:64`). Two invariant
changes: `safeRangeDeleteMu`'s resource (today `fun _ => True`, `backend__LockForSafeRangeDelete.lean`:
"defragmentation, its writer, is out of scope") becomes a read-side token "a safe-range delete may run";
and `batchTxBuffered.UnsafePut`/`UnsafeSeqPut` on a safe-range bucket take the premise "the key is above
every key of the bucket" (mvcc's put rows meet it: the revision is above `currentRev`). Crash: the file
extension's `rename` (`fsExt`) closes SpecPlan's one gap; a crash leaves the old or the new `db`, each the
last commit's image, and a leftover `db.tmp.*` that `cleanupTmpDB`/the next start ignores (phase 0's
`TestDefragCrash`).

### (b) the server boot

* **`featuregate.featureGate.SetFromMap`** (new; `Spec/go_etcd_io/etcd/pkg/v3/featuregate/`): over an
  exclusive gate `ownFeatureGate fg K E` (known `K`, enabled `E`), a map `m` of registered, unlocked
  features: `E ∪ m`, returns `nil`. **`NewDefaultServerFeatureGate`** (proved): returns
  `ownFeatureGate fg serverSpecs ∅` (exclusive) instead of the persistent facts; a law
  `ownFeatureGate_freeze : ownFeatureGate fg K E ⊢ |==> isFeatureGate fg ∗ □ ∀ f, featureIs fg f (E f ‖
  default f)`. **`server.featureGate(c, lg)`** (new, examples' `server` package): `featureIs fg
  "InitialCorruptCheck" c.InitialCorruptCheck ∗ featureIs fg "CompactHashCheck" (0 < c.CompactHashCheckTime) ∗
  featureIs fg "NonBlockingDefrag" (¬ c.BlockingDefrag) ∗ featureIs fg "LeaseCheckpoint" false`.
* **`EtcdServer.monitorKVHash`/`monitorCompactHash`** (proved, premise "check off"): drop the premise;
  post: the goroutine never proposes `Alarm{ACTIVATE, CORRUPT}` (`noCorruptProp` on the server's proposal
  contract), for any period.
* **`corruptionChecker.{InitialCheck, PeriodicCheck, CompactHashCheck}`** (new): `InitialCheck` returns
  `nil` or an error naming the peer's request failure, never a mismatch (agreement); `PeriodicCheck` and
  `CompactHashCheck` call `TriggerCorruptAlarm` never (agreement, and `rev2`/`crev2` monotonicity through
  `LinearizableReadNotify`: a member's revision and compaction revision after a read index cover every
  answer received before it). **`newCorruptionChecker`** (proved): post gains `isCorruptionChecker cc s hs`
  (SpecPlan's).
* **`getPeerHashKVs`** (`corrupt.go`, the client side of the peer route, names-only): POST
  `/members/hashkv` to each peer over `net/http`; its answers `hashAnswerOk` (the route's handler is
  proved, #85).
* The boot's `wal.Exist(cfg.WALDir())` (proved in the WAL tree) and `s.CorruptionChecker()` (an accessor).

## 3. Trusted text each change touches

| change | kind | trusted text | polarity |
|---|---|---|---|
| `Member.blockingDefrag`, `ServerCfg.{corruptCheckTime, compactHashCheckTime, initialCorruptCheck}`, `deploymentLit`'s fields, `Workload` kind 11 | statement (deployment mirror) | `etcd_dist.TopLevelDefs` (and `k8s_dist`'s through it) | **stronger result**: the theorems quantify over strictly more deployments (the old ones are the new ones with the fields zero); no new assumption. Closure: the new fields reach the programs only as Frans's approved Go reads them |
| maint workload, server's gates and `InitialCheck` panic | statement (programs) | the Go of `examples/etcd/dist/{client,server,deployment}` (approved #92 7754198853) | stronger: more checks that must not panic |
| `proto.Marshal` → `kvEncode` determinism | trusted CSL spec (existing) | none changed; newly load-bearing | none: same text, a new use |
| `hash/crc32` | none | none (translated, proved) | — |
| everything in §2 | untrusted specs | none | — |
| fork fix for finding 1 | code under test | the fork's pin (`etc/goose.py`), needs Frans's or Upamanyu's approval | changes the verified Go (a demonstrated bug, test first) |

No existing axiom of `etcd_safe` is weakened or strengthened by the drafts. The monitors' and the feature
gate's specs are proved today, so their changes are untrusted.

## 4. Phase 3: proof obligations, riskiest first

Sizes are Lean lines of proof (± 50%), from the Go lines and this repository's ratios for comparable
proofs (the backend's commit path, `store.hashByRev`, the WAL).

| # | obligation | size | depends on | riskiest unknown |
|---|---|---|---|---|
| 0 | **fork fix for finding 1**, its test, the pin bump, `storedFresh.law` true | Go ~30, Lean 0 | approval | which fix (a)/(b); upstream's view of #22515 |
| 1 | `hashCut.law`, `hashPrefix.law`, `storedFresh.law` (pure, over `Model.lean`'s `kiKeep`/`keepAt`/`KeyDel`) | 600-1200 | 0 | `kiKeep` vs `kiAvail` on tombstones and generation boundaries; a counterexample is a Go bug (test it in Go first, as finding 1 was) |
| 2 | **non-blocking defrag's catch-up** (`defragNonBlocking`, `defragdbAndTrackLastKeys`, `catchUpDefrag`): the bulk copy from a read tx while commits run, the stop-the-world catch-up appends above `lastKeys` | 2500-4000 | the backend's `safeRangeDeleteMu` and append-premise changes; bbolt's cursor/`Put`/`CreateBucketIfNotExists` laws (4c) | the append premise for every `key`-bucket put (restore paths, `UnsafeSeqPut`), and the bulk copy reading a bbolt read tx over a db the writer is committing to (bbolt's MVCC laws as the proofs have them) |
| 3 | the swap and crash recovery (`finishDefrag`, `createDefragTmpDB`, `cleanupTmpDB`, restart with a leftover tmp file) | 1500-2500 | `fsExt`'s `rename`/`RemoveAll`, bbolt open/close laws, the crash image (`memberDisk`, #92's crash line) | the crash proof's shape (`crashImageR` owner) for a file replaced by rename; `lg.Fatal` paths |
| 4 | blocking defrag (`defragBlocking`, `defragdb`) | 800-1200 | 2's copy lemmas | none beyond 2 |
| 5 | hashing: `kvHasher.*`, `unsafeHashByRev`, `store.hashByRev`, `hashStorage.{HashByRev,Store}`, `scheduleCompaction`'s stored hash (new `hashesR`/`compactRes` conjuncts) | 800-1500 | 1 | `InvStore`'s complete-cut conjunct (60 importers: run `etc/importers.py --count` first) |
| 6 | server side: `maintenanceServer.{HashKV,Defragment,Alarm,Status,Hash}`, `EtcdServer.Defragment`, the gRPC dispatch of Maintenance RPCs (find how the serving proof treats them today: `v3rpc.maintRegs`) | 600-1000 | 5, 2/4 | `Alarm` through raft: #89 step 3's `reqPropOk` must cover alarm requests |
| 7 | the corruption checker: `InitialCheck`, `PeriodicCheck`, `CompactHashCheck`, `checkPeerHashes`, `getPeerHashKVs` (HTTP client to peers), monitors, `noCorruptProp`, the apply invariant "no CORRUPT ever committed" | 2000-3500 | 5, LinearizableReadNotify's spec, the net/http client model | `getPeerHashKVs` is a names-only HTTP client today (the peer route's client side); `checkPeerHashes`' map of hashes and quorum arithmetic |
| 8 | boot: `featureGate`, `SetFromMap` (and its `fmt.Sprintf("%v", *atomic.Value)` log line), `NewDefaultServerFeatureGate`'s reshaped spec, `wal.Exist`, the `InitialCheck` call | 500-900 | 7 for `InitialCheck` | Perennial's `fmt` on `%v` of a pointer to a struct holding `any` (may need a Perennial model change: record it in `notes/perennial-changes.md` first) |
| 9 | client: translate and prove `maintenance.{Defragment,HashKV,AlarmList}` with `Client.Dial` per call, the `Maint` workload's proof | 1200-2000 | 6, the client dial/close specs | dialing a fresh `ClientConn` with `resolver.New(ep)` per call (the client's dial path is proved only for the shared conn) |
| 10 | Link, mirror (after approval), `etcd_robust`'s and `k8s_robust`'s closures | 300-600 | all | `k8s_robust` inherits 7-8 |

Total ≈ 11k-18k lines. Order: 0 (blocked on approval), then 1 (pure, cheap, decides whether the Go is
right), 2 (the reason for the target), 5, 7, 3, 4, 6, 8, 9, 10.

## 5. The `hash/crc32` axiom, as asked (recommendation: do not add)

Were `hash/crc32` names-only, the one claim needed is the digest's determinism, as a trusted CSL spec of
`(*digest).Write` and `Sum32` over a pure function. Today both are **theorems** with exactly this
statement (`Spec/hash/crc32/digest__Write.lean`, `digest__Sum32.lean`, proved in `Proof/hash/crc32/`), so
the axiom would add trust for nothing:

```lean
/-- TRUSTED CSL SPEC (proposed only if `hash/crc32` were names-only; NOT NEEDED: proved today).
`d.Write(p)` of a digest over a Castagnoli table: the checksum becomes `crc32c c bs`, a pure function of
the previous checksum and the bytes; `p` is only read; returns `len(p)`, `nil`. -/
axiom hash.crc32.digest.Write.wp_proof :
  ∀ (d : Loc) (c : w32) (tab : Loc) (s : GoSlice) (bs : List w8) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.hash.crc32 ∗
      (d ↦ _root_.Perennial.hash.crc32.digest.mk c tab : IProp GF) ∗
      tab ↦□ hash.crc32.castagnoliTableArr ∗ s ↦*{dq} bs }}
    (App (Val (d @!! go.GoType.PointerType _root_.Perennial.hash.crc32.digest.ty @!! go!"Write")) (Val #s))
  {{ RET (PairV #s.len #GoInterface.nil);
      d ↦ _root_.Perennial.hash.crc32.digest.mk (hash.crc32.crc32c c bs) tab ∗ s ↦*{dq} bs }}
```

## Step 0's Lean follow-up (2026-12-17, after the pin bump to `3677461a6`)

The fix adds two `s.kvindex.Keep` calls to `scheduleCompaction` before `Compact`. Its proof
(`Proof/.../mvcc/store__scheduleCompaction.lean`) cannot make them today: `treeIndex.Keep.spec` takes an index
reader slot (`idxReader ti γ`, a slot of the index's `RWMutex`), the reader's knowledge (`idxKnows`) and a part
of the compaction revision's authority (`crevUB γ q c`), and the job (`compactJobPre`, `compactTok`) holds the
knowledge (`idxCert`, `idxNevLb`) but neither of the other two. Design (untrusted; ledger entry before the edit):

1. **`treeIndex.Keep.spec`'s level premise**: `crevUB γ q c` becomes `idxLevelUB γ q c := crevUB γ q c ∨
   idxCompactor γ c`, given back. The proof uses it only for `cmax ≤ c` (`crevUB_lb` against the lock's
   `crevLb γ cmax`); with the compactor's half of `γ.cmp`, the lock's `idxCmpOwn` part agrees on `cc = c` and
   gives `cmax ≤ cc`. `store.hashByRev`'s two calls take the left disjunct.
2. **An index reader slot for the job**: `compactTok γ c` gains `∃ ti, phys-ti agreement ∗ idxReader ti γ.idx`.
   `NewStore` issues it from the new index's slots; `Restore` (which replaces `s.kvindex`) issues a new one for
   the new index and drops the old with the old index; `Close` gives it back with the job's budget. Files:
   `InvStore` (`compactTok`, ~60 importers: `etc/importers.py --count` first), `NewStoreR`, `Api/NewStoreTimer`,
   `store__Restore`, `RestoreHandoff`, `Api/RestoreApi`, `store__Close`, `Api/CloseApi`, `store__compact`,
   `store__scheduleCompaction`. About 300-600 lines.

Until this lands, `mvcc.store.scheduleCompaction.wp_proof` does not build on this branch (a known break,
untrusted; no `sorry` was added).

## The pin bump's and the job slot's fingerprint changes (approved by coordinator-E, #92, 2026-12-17)

`etc/tcb-report.py --check` on `defrag-land/2026-12-17` (lean `9fa4edade04` as the previous run) names, for 20
axioms whose text is unchanged, two causes: the translated `store.scheduleCompaction.impl` (the fork's
`3677461a6`, 19 of them) and the ghost additions (`mvcc.StoreNames`/`PhysNames` with `jslot`, `physOk` with
`idxJobSlot`, `compactTok` with `jobSlotKey`). Where each axiom has the changed definitions (pre: it claims
less; post: it claims more, which needs a producer):

| axiom | reaches | `physOk`/`compactTok` in | verdict |
|---|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | `physOk`, `compactTok`, `StoreNames`, `sc.impl` | pre (`isServerReqM`, `isServerReadM`, `srvLessorRd`); the post's only server fact, `leaseTTLRow s γl`, is a wand's premise | consumes |
| `EtcdServer.rangeStream.implOk` | same | pre (`isServerReqM`, `isServerReadM`); post gives back `mvccReaders E.γ 1`, `srvLgReader s` as taken | consumes |
| `etcd_dist.Serve_dist.wp_proof` | same | pre (`memberUpAt`/`memberUpL` of a server `NewServer` built); post `True` | consumes |
| `etcd_dist.Watch_dist.wp_proof`, `RequestProgress_dist`, `authd.WatchOn_dist`, `authd.Lease_{GrantOn,LeasesOn,RevokeOn,TimeToLiveOn}_dist` | `physOk`, `StoreNames`, `sc.impl` | pre (the cluster table's member facts); posts: the response, the channel and its cursor, `levelTok`, client errors | consume |
| `EtcdServer.monitor{ClusterVersions,StorageVersion}.implOk`, `bootstrap.{wp_proofOne,wp_proofRestart,wp_proofUnserved,wp_proof_dist}`, `etcd_noRefusal` | `StoreNames` (as a type of ghost values: the countable instance), `sc.impl` (all but `etcd_noRefusal`) | neither: no resource at `jslot` | names only |
| `txn.WarnOf{Expensive,Failed}Request.implOk`, `v3rpc.logUnaryRequestStats.implOk` | `sc.impl` only | neither | code only |

No axiom produces `physOk` or `compactTok` in a post. The only producers are `mvcc.NewStore` (`NewStoreR`,
`Api/NewStoreTimer`) and `store.Restore` (both branches), which are proved and allocate `jslot` and the slot from
a real spare reader slot of the new index (`rep_nReaders_job`).

## The catch-up's proof (step 2, proved 2026-12-17: `backend/catchUpDefrag.lean`, linked)

Spec: `Spec/go_etcd_io/etcd/server/v3/storage/backend/catchUpDefrag.lean` (landed with `defrag-catchup-proof`);
vocabulary `backend/DefragDefs.lean` (`catchUpOk`, `bktUpTo`). The proof follows the etcdapi example's proved
`defragdb` (`Proof/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/defragdb.lean`): the live read
transaction split in halves (cursors, `Tx.Bucket`, `ForEach` on one; the other the lending pool `dfgPool` for
`Put`'s values, given back at each commit by `putLoan_done`), the temporary writer at its whole right.

- **Outer loop** (the root cursor over `rootCurEnts D`, index `j`): the writer's view `T` with `T.cur` equal to
  `D` on the first `j` names and to `Dt` elsewhere; its base committed (`boltStateV γt 1 T.base ν`).
  At the end every name of `D` is done and `Dt`'s names are `D`'s (`catchUpOk`), so `T.cur = D`; the final
  `Commit` gives `boltStateV γt 1 D (ν + 1)`.
- **A recorded safe-range bucket** (`lastKeys[n] = k`, `isRegisteredSafeRangeBucket` true): `tmptx.Bucket(n)`
  exists (`catchUpOk`'s second clause); `Seek(k)` and the `Next` loop over `bktEnts md` from `seekIdx es k`,
  the entry equal to `k` skipped; invariant: the bucket holds `md`'s entries at or below `k` (`bktUpTo`) plus the
  visited ones; at the end it is `md`.
- **Any other bucket**: `CreateBucketIfNotExists` (it holds `Dt n ⊆ md`, or nothing), `ForEach` putting every entry
  of `md`; at the end it is `md` (insertion over a subset with equal values).
- **Every `limit` entries** (both inner loops): `Commit` (its post: the whole right with the mapping flag set,
  `txClosed`), `Begin(true)` with the flag and the closer token (no error: `DB.Begin.spec`), `tmptx.Bucket(n)`.
- **Errors**: a `Put` error or a `Commit` error returns it; the deferred `tmptx.Rollback()` runs on a live writer
  (`Tx.Rollback.spec` at `c = false`: the whole right back) or on the writer its `Commit` closed (`c = true`); then
  the live transaction's deferred `Rollback` (its level token back). The post on an error: some committed data, the
  whole right.
- Keys and bucket names read off the live transaction (`txBytes`) are lent for each call (`txBytes_lend`) and given
  back at once; values stay lent until the temporary writer is done (`putLoan`).

## The bulk copy's proof (step 2, proved 2026-12-17: `backend/defragdbAndTrackLastKeys.lean`, linked)

The catch-up's structure (the live read transaction's two halves, the lending pool, the commit and reopen every
`limit` entries, here inside `ForEach`'s visitor). Outer invariant: `bulkOk D T.cur lk` and the recorded names among
the names done; the registered bucket's copy as the catch-up's (`bkCov`), `lastKey` the last visited entry's key
(`txBytes` of the live transaction), cloned after `ForEach` (the last entry of the sorted `bktEnts` is the largest).
Spec fixes (ledger 2026-12-17): `R` back in the post when the temporary `Begin(true)` fails; the premise `bulkFits`
(a `Put` error would leave the temporary writer holding loans of the live transaction, whose deferred `Rollback` runs
first, `backend.go`'s defer order).

## `finishDefrag`: the generation-indexed backend (design for approval, 2026-12-17; coordinator-E's decision (A), #92)

**Why.** `finishDefrag` (`backend.go:568`) closes bbolt's database, renames the temporary file onto `db` and
opens it again: a new `*bolt.DB` with new bbolt names. Today the backend's names fix one database for its whole
life:
- `BNames.db : DBNames` (= `bbolt.BoltName`, fields `gs ns lvl`);
- the persistent `isDB db γ.db` and `bDBAt γ db path` in `isBackend`;
- `b.mu`'s guard over a fixed `b.db ↦ db`.

**Shape: the database's names become virtual; the generation lives behind them.**
- `BNames.db`'s type becomes `VName := { g : GName, ns : Namespace, lvl : Nat }`.
- Every generation's real names have the same `ns` (`dbNs path`: the path does not change) and the same `lvl`
  (0; bbolt's `Open.spec` lets the caller pick both). So the 216 uses of `γ.db.ns` and the 5 uses of
  `γ.db.lvl` stay as they are.
- The wrappers of `InvBbolt.lean` keep their names and signatures and look the generation up: `dbHalf`,
  `dbHalfV`, `ownDB`, `isDB`, `txLive`, `txBytes`, `ownWTxG`, `wBkt`, `ownCur`, `txDB`, `curAt`, `wrTok`,
  `wTxWr`, `rdRest`, `dbRestF`, `bPath`, `bClosed`, `dbFile`, and in `InvBackend`, `rdB`/`rdSlices`/`kvsOutRd`.
- So the text of the ~1250 occurrences of `γ.db` outside bbolt stays as it is. What changes is:
  - the wrappers' bodies;
  - the ~70 places that pass `γ.db` to a raw `bbolt.*` predicate (`CommitK` 33, `batchTx__commit` 15,
    `BeginGlue` 15, `backend__Close`, `CmtSyncOpen`, `InvStop`);
  - the places that unfold a wrapper to call bbolt;
  - `isBackend`'s pinned pointer.

**Ghost state** (under `γ.db.g`):
- `Gen := { k : Nat, db : Loc, names : BoltName, ino : Option Ino }`: generation `k`'s pointer, its bbolt names
  (`names.ns = γ.db.ns ∧ names.lvl = γ.db.lvl`) and, in crash mode, its file's inode.
- `genAt γv k gd` (persistent): a discarded element of a ghost map `k ↦ gd`, the history. The transaction-level
  wrappers use it, because a transaction can outlive the time its generation is current: a reader's `txLive`, or
  the old interval's rollback after the swap.
- `txGen γv tx k` (persistent): the generation a transaction was begun on. The begin glue allocates it
  (`unsafeBegin`, `BeginGlue`; both proved).
  - The transaction-level wrappers become `∃ k gd, txGen γv tx k ∗ genAt γv k gd ∗ bbolt.X tx gd.names …`.
  - Two wrappers of one transaction agree on `gd` through `txGen`, so laws such as `txLive_agree` keep their
    statements.
- `genCur γv q og` (`og : Option Gen`): the current generation. A ghost variable whose whole is 1, held in four
  quarters:
  1. **The commit invariant's**, inside the virtual `dbHalf`: `∃ gd, genCur γv ¼ (some gd) ∗ boltState gd.names ½ D`.
     In crash mode it is inside the virtual `dbCrashKeep`.
  2. **The batch lock's**, inside `ownDB`, in `batchPhys`.
  3. **`b.mu`'s guard.** `isBackend`'s `isRWMutexGuard (bF "mu" b) (fun q => bF "db" b ↦{q} db)` becomes
     `fun q => ∃ db gd, bF "db" b ↦{q} db ∗ genCur γv (q/4) (some gd) ∗ ⌜gd.db = db⌝`. `batchPhys`' and `bmSlot`'s
     `ownRWMutex` take the same function.
  4. **The path claim's**: `bPath γv path := ∃ gd i, genCur γv ¼ (some gd) ∗ ⌜gd.ino = some i ∨ …⌝ ∗
     boltIno gd.names i ∗ nameAtF path i`. `New` gives it to the caller, as today.
- `isBackend` loses `isDB db γ.db` and `bDBAt γ db path`. Their place is taken by the persistent `bFile γ path`:
  the path, with `dbFile`'s `γ.db.ns = dbNs path`.
- `bDB γ db` (in `bmSlot` and `bDBOutGX`) becomes "`db` is generation `k`'s pointer":
  `∃ k gd, genAt γv k gd ∗ ⌜gd.db = db⌝`.

**How readers, the batch and the commit invariant read the current generation.**
- **Readers.** Every `Begin` runs under `b.mu.RLock`: `unsafeBegin` from the batch lock's slot, `Snapshot`, and
  `defragNonBlocking`'s `odb` read.
  - The reader's guard share names `gd`, with `gd.db = b.db`. `isBolt` comes from `genAt`.
  - `BeginGlue`'s hook opens the commit invariant. Its quarter agrees with the reader's share (`ghostVar`
    agreement), so bbolt's `Begin` atomic update is at `gd.names`, as it is today at `γ.db`.
- **The batch.** A commit holds the batch lock. Its quarter agrees with the commit invariant's, as `dbHalf`'s two
  halves agree today.
- **The readers' shared transaction** (`rtRes`, `rtPhB`, `wgBody`, `rdShare`, `baseRd`) holds only
  transaction-level wrappers and needs no current share. A reader that keeps an old interval's transaction across
  a swap keeps its `genAt` and its `txGen`.

**The swap state.** The commit invariant's body gets a third case, beside "open at `Dc`" and `bStopped`.
- `swapping` is `genCur γv ¼ none ∗ fkRd γ P (Dc, ⟨∅, 0⟩) ∗ cmtRegs γ P W Pk Dc`, without the bbolt half.
- In crash mode it holds, in place of the record, the durability facts that the file at `path` holds `Dc`
  durably, whichever inode the durable directory names. This is `RenStep`'s shape: the same reasoning that
  `OpenSnapshotBackend`'s rename onto `db` already uses.
- Anyone else who opens the invariant holds one of the other three quarters, at `some gd`. Agreement with `none`
  refutes the case, so only the stop-the-world `finishDefrag` ever sees it.

**How `finishDefrag` advances it.** The swap is stop-the-world: it holds the batch lock, `b.mu.Lock` and
`readTx.Lock`, and it takes the path claim from `Defrag`'s caller.
1. **The swap stop.** `unsafeCommit(true)` runs in a new commit mode, not `CommitAndStop`'s.
   - It commits. Then, holding all four quarters (the batch's, the `b.mu` writer's, the path claim's and the
     invariant's own), it sets `genCur` to `none`.
   - It takes the invariant's bbolt half at `Dc` out and leaves `swapping` at `Dc`. The registrations and `fkRd`
     are untouched (they are data only). The batch lock's `ownDB` gives up its half too.
   - `bStopped` is not touched: the backend stays open (`bOpen`), and the caller keeps its share.
2. **`catchUpDefrag`** (proved). The temporary database's committed data is `D` with `Pd D`, and
   `Pd D := D = Dc`: `Dc` is the stopped commit's data, which the catch-up's read transaction sees through
   `BeginGlue`. **The data are equal by the catch-up's post.**
3. **`b.db.Close()`** (`DB.Close.spec`).
   - Plain mode: `.caller false`, with `boltState gd.names 1 Dc` (both halves).
   - Crash mode: `.inv`, with the record's atomic update.
   - Old readers that still hold transactions do not block the proof: `Close`'s spec waits for them inside bbolt.
4. **`tmpdb.Sync()`, `tmpdb.Close()`.** The temporary database is plain, with its own names `γt`. This gives
   `bClosed γt Dc`, durable after the sync.
5. **`os.Rename(tdbp, dbp)`** (`Spec/os/Rename*`): the path claim's `nameAtF path i` moves to the temporary
   file's inode `it`. `syncParentDir` makes the rename durable (`renamedDur`). It is fileutil's `OpenDir`,
   `Fsync` and `Close`, which needs the fileutil split.
6. **`bolt.Open(dbp, …)`**, with `N := γ.db.ns` and `l := γ.db.lvl`.
   - It gives `γn`, `isBolt db' γn`, `boltState γn 1 Dc` (the file holds `Dc`), `boltWr` and the closer; in crash
     mode, also the new record of `it`.
   - `gd' := {k+1, db', γn, it}`, and `genAt γv (k+1) gd'` is allocated.
7. **Set `genCur` to `some gd'`**, again with all four quarters.
   - `dbHalf` (the ¼ and bbolt's ½ at `Dc`) goes back into the invariant's open case, at the same `Dc`, with the
     same registrations and `fkRd`.
   - The batch gets `ownDB` at `gd'`, and the path claim goes back to the caller at `gd'`.
   - `b.db := db'` under the write lock re-establishes the guard.
8. **`b.batchTx.tx = unsafeBegin(true)`, `readTx.reset()`, `readTx.tx = unsafeBegin(false)`**, as `New` does,
   at the new generation. The interval's invariant starts afresh at `Dc`.

The views (the batch's, the readers', the committed and the durable) never change, because the data is `Dc`
throughout. This is the frame `Defrag`'s spec states.

**The mark is carried over.** Two pieces of the defrag's ghost state are data-level backend state, not bbolt
names:
- the defrag mark `dmark` (`BeginGlue`'s hook: "a defrag reader holds a snapshot at `Dm`", which makes the
  catch-up's `catchUpOk` hold);
- `srdRight`, `safeRangeDeleteMu`'s token.

The swap leaves both as they are, and `defragNonBlocking`'s deferred unlocks release them.

**Error paths.**
- `catchUpDefrag`'s error restores the transactions at the same generation. So the swap stop also allows "back to
  open at the old `gd`": `genCur` goes back to `some gd` and the half goes back in.
- `lg.Fatal` after the close is an exit (`AngelicExit`).

**The backend specs that change.**
- *Same text, changed meaning.* Every spec stated over `isBackend`, `isBackendS`, `batchLocked`, `rdTok`,
  `rtHeldBL`, `newPostK*`, `bPath` or `bFile`: `New` and the storage openers (`OpenBackend*Plain`,
  `RecoverSnapshotBackendPlain`), `Close`, and the batch and read APIs. The polarity walk below lists the
  axioms among them.
- *Changed text:*
  - `backend.Defrag` (new; plan §2(d)): its pre and post gain the path claim `bPath γ.db path`.
  - `defragNonBlocking`, `finishDefrag`, `createDefragTmpDB`, `cleanupTmpDB` and `syncParentDir` (new).
  - The spec of the swap stop's `unsafeCommit(true)` (internal: a third `payIn` case).
  - Crash mode's tag: `tagIno`'s inode moves into the generation. `bModeTag γ t` keeps only crash-or-plain and
    the names `gk gic gout`.
- *Server side.*
  - `recoverSnapshot`, `applySnapshot` and `bootstrapBackendRestartAt` (`bPathQ γo.db …`, `renStep … γo.db`) keep
    their text, now over the virtual name.
  - `EtcdServer.Defragment` gets the whole path claim from the server's rows (the `srvRowShare` halves) under
    `bemu.RLock`. Defrag holds `bemu.RLock` for the whole call (server.go:988), so `applySnapshot`'s `bemu.Lock`
    excludes it. This lending protocol is row 6's design, not the backend port's.

**Size** (Lean lines touched, ± 40%):

| part | lines |
|---|---|
| virtual names, `Gen`, `genAt`/`txGen`/`genCur`, the wrappers and their laws (`InvBbolt`: 742 lines today) | 700-1000 |
| `isBackend*`, `b.mu`'s guard, `batchPhys`, `bmSlot`, `bDB`, `bDBOutGX`, `cmtBody*`'s swap case, the agreement steps at the commit invariant's openers | 600-900 |
| raw-bbolt call sites (`CommitK`, `batchTx__commit`, `BeginGlue`, `unsafeBegin`, `Snapshot`, `Close`, `CmtSyncOpen`, `NewAlloc`, `newBackend`, the storage openers) | 900-1400 |
| crash mode: the generation's inode, the swap case's crash image, m1's extraction lemmas (`DataUBackendFx`, `RecPreK`, `BootRestartG`, `DataRestartOpen`, `Restart*Linked`) | 700-1200 |
| re-keying subtotal (existing lines touched) | **2900-4500** |
| new proofs: the swap stop, `finishDefrag`, `defragNonBlocking`, `Defrag`, `createDefragTmpDB`, `cleanupTmpDB`, `syncParentDir` | 1800-2800 |
| **total** | **4700-7300** |

Every step rebuilds most of the tree: `InvBbolt`'s cone is 8459 modules, 1.57M lines (`etc/importers.py
--count`). The server's path lending (row 6, 300-600 lines) is not counted here.

**The polarity walk, done early.**
- *Seeds:* the design's `BNames.db`, `BNames.dbf` and `bModeTag`. Every definition whose body reaches them changes
  meaning.
- *Method:* the scratch walker of the defrag-reg walks, run over the 173 axioms of `etcd-dist.txt` ∪
  `etcd-robust.txt` and the four bootstrap/`NewBackendQuota` axioms.
- *Result:* 14 axioms reach the seeds. The table gives the outermost changed predicates at each polarity:

| axiom | POS (the axiom gives it) | neg (the axiom takes it) |
|---|---|---|
| `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` | `newPostK`, `newPostKM`, `bFile`, `BNames.db` (in `bPath γB.db path`), `rdTok`, `rtHeldBL`, `mvccWReg`, `bNames_countable` | `isBackend`, `rdTok`, `rtHeldBL`, `bNames_countable` |
| `bootstrap.wp_proofRestart` | `isBackendS`, `isStopChansM`, `rdPool`, `rdAuth`, `rdStock`, `bFile`, `BNames.db`, `rdTok`, `rtHeldBL`, `mvccWReg` | `isBackend`, `rdTok`, `rtHeldBL` |
| `etcd_dist.Serve_dist` | `isBackend`, `batchLocked`, `rdPool`, `rdTok`, `rtHeldBL`, `isMvcc`, `mvccOpen`, `mvccBackend`, `mvccDeleter`, `storageBL` | the same |
| `EtcdServer.leaseTimeToLive.implOk` | `isBackend` (through `isApplyLessor`'s `grantBackend`), `batchLocked`, `rdTok`, `rtHeldBL`, `isMvcc`, … | the same |
| `EtcdServer.monitorStorageVersion.implOk` | `rdTok` (`bkRT`), `bNames_countable` (`bemuP`) | `isBackend`, `rdPool`, `rdTok` |
| `Watch_dist`, `RequestProgress_dist`, `authd.WatchOn_dist`, `authd.Lease_{Grant,Leases,Revoke,TimeToLive}On_dist` | `isMvcc` | `isMvcc` |

`NewBackendQuota.wp_proof` does not reach the seeds. `bNames_countable` is a hit only because the type of a
`BNames` field changes (it derives countability from the fields), not because of a claim.

**The producer argument** (for every POS `isBackend`, `isBackendS`, `newPostK*`, `bPath` and `bFile`).
- **Where the authority is allocated.** The generation authority is `genCur` whole and the history's first
  element `genAt γv 0 gd0`.
  - `NewAlloc.lean` allocates it, in the proved `backend.New`, at the place `γ.dbf` is allocated today
    (`dghostVar_alloc ((db, path))`, line 1012), right after bbolt's `Open` gives `gd0`'s names.
  - `New` hands it out as the four quarters: into the commit invariant, the batch lock, `b.mu`'s guard and the
    caller's `bPath`.
  - No other code allocates it, and only `finishDefrag` (proved) advances it.
- **The four bootstrap axioms** produce `newPostK*`/`isBackendS` and `bPath`. In Go they get them by calling
  `storage.OpenBackend`/`RecoverSnapshotBackend`, which call `backend.New` (`OpenBackendPlain`, proved), and
  `New`'s post is exactly `newPostKM`. So their claim is what the proved opener gives, at generation 0.
- **`Serve_dist`'s POS `isBackend`** is inside `memberUpL`'s `srvRunPool` invariant: it is the backend the
  bootstrap gave, passed through.
- **`leaseTimeToLive.implOk`'s POS** is inside `isServerReadM` (`grantBackend`): the same backend, read from the
  server's state, which bootstrap produced.

None of them can produce a generation that `New` did not allocate: `genCur` and `genAt` are reachable only
through predicates whose sole producer is the proved `New`. The neg occurrences are consumers, and they get
stronger guarantees: a caller now holds or receives the generation's shares.

**Risks.**
1. The crash-mode swap case. The file that `path` names must hold `Dc` durably across the close/rename/open window,
   whichever inode the durable directory names. `RenStep`'s machinery covers `OpenSnapshotBackend`'s rename onto
   `db`, but m1's extraction lemmas read `dbCrashKeep` at a fixed inode today.
2. The server lending the whole path claim to `Defragment` under `bemu.RLock` (row 6).
3. Build time: every iteration is a near-full rebuild.

**Amendment (approved, coordinator-E, #92, 2026-12-17): `inoCur`, and two landings.**
- **The path claim's quarter is replaced by `inoCur γv q i`**, a ghost variable naming the current generation's
  file. One half is in the path claim (`bPathQ γv path q J := ∃ i, inoCur γv (q/2) i ∗ nameAtFQJ path q i J`).
  The other half is in `dbRestF` (in `ownDB`, the batch lock's), and `Close` hands it to `bClosed`.
  - Why: the path claim is split among the server's rows, and `OpenSnapshotBackend` consumes the old backend's
    claim when it renames a snapshot onto `db`. So a `genCur` share inside it could be fractioned and dropped,
    and the generation could never be advanced again.
  - `inoCur` is enough for what the claim is for: `bPath_join` at `Close`, and the swap, which holds both halves
    (the batch lock's and the caller's claim).
  - `genCur` keeps three holders: the commit invariant ½, the batch lock ¼, `b.mu`'s guard ¼.
  - `New` allocates both, so the producer argument is unchanged.
- **Two landings.**
  1. The re-keying, with no change in behaviour: the virtual names, `genCur`/`genAt`/`txGen`/`inoCur`, and every
     wrapper and call site, crash code included (the type change reaches it). `New` allocates generation 0, and
     nothing advances it.
  2. The swap: the `swapping` case in `cmtBody` and `cmtBodyK`, the swap stop, `finishDefrag`,
     `defragNonBlocking` and `Defrag`, in plain and crash modes together. The `m1` owners were warned on #92.

**Amendment 2 (approved, coordinator-E, #92, 2026-12-17): no `txGen`; each holder records its generation's names.
The generation is allocated in the open glues.**
- **`txGen` is dropped.** It needed every `Begin` to insert `tx ↦ k` into a persistent map, which needs a proof that
  `tx` is not already registered at an older generation. bbolt cannot give that: its transaction registry is per
  names (`txsInv` over `B.txs`), it has no law between two names (D19), and every generation shares one namespace.
- **The transaction-level wrappers take bbolt's real names**: `txLive`, `txBytes`, `ownWTx`/`ownWTxG`, `wBkt`,
  `ownCur`, `txDB`, `curAt`, `wTxWr`, `rdB`, `rdSlices`, `kvsOutRd`, `rdRest`.
  - Each backend holder of a transaction records its generation's real names in its own state record: the batch
    session (`BSess`), the readers' state (`RView`/`RdSt`), the snapshot and the concurrent read transaction.
  - So agreement is local to the holder (one variable), and there is no freshness obligation.
  - The begin glue records the names at which bbolt's `Begin` ran. That is the generation current under the
    reader's `b.mu` share, the one `genAt` names.
- **The current-state wrappers stay on the virtual name**: `dbHalf`, `ownDB`, `isDB`, `wrTok`, `dbRestF`,
  `bPath`/`bPathQ`, `bClosed`, `dbFile`.
- **Text change:** the proved client-facing read outputs (for example `kvsOutRd γ.db rtx …` in the range specs) name
  the reader's recorded names. Before landing 1: list every axiom whose statement *text* changes, with the old and
  new conjunct and its polarity. For a POS read output, give the producer argument: the recorded names are the
  ones the proved begin glue records for that reader.
- **Allocation in the open glues** (`bbolt.kvGlue_Open` and the crash-mode one), not at `NewAlloc.lean:1012`. The
  wrappers are needed from `Open`'s post onward, before `BNames` exists. This is still inside the proved `New`, and
  `wp_core`'s `hOpen` gains the guard's `genCur` quarter.

**Amendment 3 (coordinator-E, #92, 2026-12-18): landing 2 is split; the crash swap's design.**

Landing 2's first attempt stopped on the crash-mode swap, for three reasons:
- **The commit invariant fixes the file's inode for the backend's whole life.**
  - `BMode.crash i0 …` passes the inode into `cmtBodyK`/`cmtBodyLast`, and every case of them is at `i0` (`dbCrashKeep γ.db i0 …`, `dbFileDurC i0 …`).
  - `bModeTag γ (some i0)` is discarded ghost state.
  - After the rename, the new generation's record is on the temporary file's inode.
- **m1's extraction is pinned to `i0` from m1's own state.** `dataBk_crash` and `dataRec_crash` (`robust/DataCrash.lean`) read it from the open's pin `dataPinK … (γt, i0, o)` and from m1's half of the name `db`, `dataDbName J i0` (`DataRep.lean`); `CrashImageK`, `MemberBackendF0I` and `DataLeftCrash` do the same.
- **The swap's crash content needs the name `db`.** That name is the caller's, and m1 keeps its crash promise on it. `OpenSnapshotBackend` takes a caller `renStep` for exactly this reason.

**The split (approved).**
- **2a**, plain mode:
  - the safe-range delete right, the mark and the append premise;
  - `syncParentDir`, over the existing fileutil specs;
  - the plain `swapping` case and the swap stop;
  - `finishDefrag`, `defragNonBlocking`, `defrag` and `Defrag`.

  `Defrag`'s spec takes the plain tag `bModeTag γ none` as a premise. This is **interim** (ledger), and 2b removes it: the robust deployment's servers run in crash mode, so the target needs crash-mode `Defrag`. Crash code is untouched in 2a.
- **2b**, the crash swap, follows the design below. It starts only after the m1 owners agree on #92, or raise no objection.

**The crash swap's design (approved in principle).**
- **(a) The inode moves into the generation.**
  - `BMode.crash` and `cmtBodyK`/`cmtBodyLast` lose `i0`.
  - `bModeTag γ t` keeps only the crash flag and its names `gk gic gout`.
  - Each crash case is `∃ i, inoCur γ.db ¼ i ∗ dbCrashKeep γ.db i …`, and likewise `dbFileDurC i …`.
  - `dbRestF` keeps `inoCur ¼` instead of ½.
  - This reaches the 94 `tagIno` uses and about 60 crash-mode files.
- **(b) `swapping` keeps the old record until `Close`.**
  - bbolt's `Close` at its `.inv` holder turns the record into `dbFileDurC i Dc` inside the invariant.
  - The temporary file, synced, holds `Dc` durably before the rename.
  - From the rename's commit point on, the durable directory names either file, and both hold `Dc`. This is `RenStep`'s shape.
- **(c) `Defrag`'s crash-mode spec takes a caller `renStep`-style hook for the rename onto `db`,** as `OpenSnapshotBackend` does. The caller's crash promise on the name `db` (m1's) is updated at the rename's commit point. This is a text change of `Defrag`'s spec (proved; its only planned caller is the server's `Defragment`, row 6).
- **(d) m1's body keeps an `inoCur γ.db` share beside `dataDbName`.**
  - `dataBk_crash`/`dataRec_crash` and the other extraction lemmas take the share and agree it with the invariant's quarter, so the record they open is at the inode m1's name promises.
  - m1's row definitions (`DataRep.lean`) and their upkeep across the open, restart and install lemmas change.
  - **Open (fractions):** with `dbRestF` ¼, the invariant ¼ and the path ½, m1's share comes out of the path's half. Handing `Defrag` the whole path claim then needs row 6 to lend m1's share too.
  - Posted to the m1 owners on #92.

## Landing 2a (plain mode; branch `defrag-swap/2026-12-18`, 2026-12-18)

The split of Amendment 3: plain mode only; the crash swap (design (a)–(d)) is landing 2b. Ledger: the 2026-12-18
entries of `notes/specs-only/ledger.md`.

**Proved and linked** (backend `Link`, bbolt `Link`):
- `syncParentDir` (newly translated, over fileutil's `OpenDir`/`Fsync`/`File.Close`);
- `defragdb` (premise `defragFits`), `cleanupTmpDB` (open or closed temporary database), `finishDefrag` (plain);
- the plain commit invariant's swap case (`cmtBody`: `dbHalf ∨ (genCur ½ none ∗ swpTok ½ Dc)`), the keep-open stop
  (`unsafeCommit(true)`, `kpOut`), the swap laws (`SwapLaws.lean`: `swap_enter_inv`, `swap_back`, `swap_back_own`,
  `swap_advance`);
- the safe-range delete right `srdRight` as `safeRangeDeleteMu`'s resource, through `LockForSafeRangeDelete`,
  `UnlockForSafeRangeDelete`, `UnsafeDelete` and mvcc's compaction job (`srSlot γ b`); `b.mu`'s guard at ¾ of `b.db`;
- the mark (`dmark`) and the commit's delete variable (`dpd`) in the plain commit invariant, `DefragMark.lean`
  (`dmark_gen`, `dmark_arm`, `dmark_armObs` (armed inside `ForceCommit` through its `specObs`), `dmark_begin` (the
  bulk read's Begin triple), `dmark_facts`, `dmark_clear`), `markFacts`, `catchUpOk_of_mark`, `bulkFits_of`;
  `defragdbAndTrackLastKeys.spec` returns the bulk read's ghost output `Q`;
- bbolt: `DB.Close` on a closed database (`CloseHold.closed`, `dbClosed`), `DB.Path` (`BoltName.path`).

**Proved, not linked:** `defrag`, `Defrag` (over the specs below). **Specs only:** `createDefragTmpDB` (waits for
`os.CreateTemp`, its own landing `os-createtemp/2026-12-18`: Go's code translated, `runtime_rand` modelled; the caller
gives every `db.tmp.<digits>` name, `tmpNames j [] 1 h`), `defragBlocking`, `defragNonBlocking`. `Defrag`'s spec is
§2(d) with the path claim `bPath γ.db path`, the fresh-name claim (`dfgDir`) and the INTERIM premise `bModeTag γ none`
(plain mode; landing 2b removes it).

**Deviations from the design.** The swap stop is a keep-open commit (`unsafeCommit(true)`, paid with `wbTok`) plus a
ghost step (`swap_enter_inv`), so `payIn`'s signature (stated directly by m1's `RestartCommitWireLinked`) is unchanged;
the swapped data is pinned by a new ghost variable `swpTok` (`VDB.swp`). `srSlot` takes `γ` (the lock's resource is
fixed at `init_RWMutex`, before `BNames` exists): six text-only edits in `dist/crash/m1/`, approved. `isBackend`
unchanged (B1, B4 below). `os.CreateTemp` was names-only: a trust decision, now its own landing.

**Landing 2a-bis** (ledger entry "what 2a leaves open"): B1 `b.db`'s quarter and the generation tie into `defragMu`'s
resource (`defragMu` in `isBackend`, a named sub-predicate of the `bFile`/`dbFile` conjunct); B2 the mark back to
`Option Data`; B3 `kpOut` gives the `readTx` fields; B4 a producer of `defragOk` (and its `bulkFits` facts); B5
`createDefragTmpDB`'s call-permission share and `PathFits`; B6 `defragFits` from the commit invariant; then the proofs
of `defragBlocking` and `defragNonBlocking`, and `Defrag` linked once `createDefragTmpDB` is proved. B4–B6's new
conjuncts go to coordinator-E before they are built.

## Landing 2a-bis (branch `defrag-2abis/2026-12-18`, 2026-12-18)

**Built** (ledger 2026-12-18, "B1 … B2 …"): `defragMu`'s resource `defragRes γ P b := ∃ db, b.db ↦{¼} db ∗ genCurAt
γ.db ⅛ db` (`InvBackend.lean`); `b.mu`'s guard at the other eighth of `genCur` (`bmGuard`); `defragMuOk γ P b` (the
mutex) a named sub-predicate of `isBackend*`'s file conjunct, initialized by `New` beside `safeRangeDeleteMu`; `srdRight
γ b q := ghostVar γ.dmark (q/2) none`; the mark `Option Data`, `dmarkOk` without a generation, the swap case without a
mark half; the swap laws, `finishDefrag` (post `bmGuard γ.db b 1 ∗ defragRes γ P b`), `defrag` (the mutex from
`isBackend`), `Defrag` rebuilt; `DefragMark.lean` restated (`defragRes_gen`, `dmark_swapFacts`). `srSlot γ b` and 2a's six
m1 edits stay (`srdRight` still names `γ`). No crash or m1 file touched.

**Not built:** B3 (finding: `RBuf.reset` is not idempotent, so `kpOut`'s resume cannot take the fields back after
`finishDefrag`'s second `readTx.reset()` without generalizing the read side's closing lemmas; ledger, "B3 … NOT built");
`createDefragTmpDB`'s proof (needs bbolt's `Open` with a caller's `OpenFile`, and B5; ledger, "`createDefragTmpDB` …
NOT proved").

## 2a-bis proposals B4–B6 (for coordinator-E; not built)

Each changes what `isBackend`, the commit invariant, `backendInit` or a spec's pre means; none is trusted text (all
are `Proof/` definitions or proved specs), but B4's `isBackend` conjunct and B6's commit-invariant conjunct change what
the bootstrap axioms' posts and `Serve_dist`'s `isBackend` claim (POS), so they come here first.

### B4. A producer of `defragOk` (and of the bulk copy's key facts)

Today `defragOk` (`DefragOk.lean`, after B1) is a premise of `defragBlocking`/`defragNonBlocking`/`defrag`/`Defrag` that
nothing produces. It splits three ways, by who knows each fact.

**(a) The metrics, in `backendInit`** (`Base.lean`'s `abbrev backendInit`, generated by `etc/gen-init.py`'s backend
`SPECIAL`): three new conjuncts after `srRegOk`:
```lean
    -- (#92 2a-bis B4) the defragmentation's metrics (`metrics.go`)
    (∃ h : GoInterfaceOk, globalAddr defragSec ↦□ GoInterface.ok h ∗ histSpec h) ∗
    (∃ h : GoInterfaceOk, globalAddr defragBlockingSec ↦□ GoInterface.ok h ∗ histSpec h) ∗
    (∃ g : GoInterfaceOk, globalAddr isDefragActive ↦□ GoInterface.ok g ∗ gaugeSetSpec g)
```
with, in `Base.lean`,
```lean
/-- A prometheus `Gauge`'s `Set(x)` returns. -/
def gaugeSetSpec (g : GoInterfaceOk) : IProp GF :=
  iprop(□ (∀ x : w64, {{ True }} (App (Val #(methods g.ty go!"Set" g.v)) (Val #x)) {{ RET #(); True }}))
```
- *Producer:* the backend's proved initializer (`InitLinked.lean`'s `wp_initialize'`), which already allocates and
  initializes the three (`metrics.go`: `defragSec = prometheus.NewHistogram(…)`, `defragBlockingSec = …`,
  `isDefragActive = prometheus.NewGauge(…)`, registered in `init()`); `gen-init.py`'s `metric_steps_to(x, 'hist', …)` as
  for `rebalanceSec`, and a `'gauge'` variant for `isDefragActive`.
- *Consumers:* `finishDefrag` (`defragSec.Observe`, `backend.go:618`), `defragBlocking`/`defragNonBlocking`
  (`isDefragActive.Set(1)`, deferred `Set(0)`, `backend.go:638-639,713-714`; `defragBlockingSec.Observe`,
  `backend.go:794`). `defragHist` leaves `finishDefrag.spec`'s pre and `defragOk`.
- *Polarity:* `isPkgInit pkg_id…backend` occurs only on premise sides (axioms' pres, `Assumptions`): it claims less.

**(b) The backend's own fields, in `isBackend`**: a second named sub-predicate of the file conjunct (beside B1's
`defragMuOk`): `(∃ path, bFile γ path ∗ dbFile db γ.db path ∗ defragMuOk γ P b ∗ defragFldOk γ b)`, in `isBackendX`,
`isBackendXH`, `isBackendS`, `isBackendSG`, `isBackendNH`, with (`InvBackend.lean`)
```lean
/-- (#92 2a-bis B4) **The fields the defragmentation reads** (persistent): `b.nonBlockingDefrag`, `safeRangeDeleteMu`'s
guard (the delete right), `b.bopts` and the options `newBackend` opened bbolt with (no one writes them after). -/
def defragFldOk (γ : BNames) (b : Loc) : IProp GF :=
  iprop(∃ (nb : Bool) (bo : Loc) (o : bbolt.OptsM),
    bF go!"nonBlockingDefrag" b ↦□ nb ∗ sync.isRWMutexGuard (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗
    bF go!"bopts" b ↦□ bo ∗ onFs (bbolt.optsAtNoErr bo DFrac.discard o) ∗ ⌜o.ok⌝ ∗
    (⌜o.logger = GoInterface.nil⌝ ∨ onFs (bbolt.boltLogger o.logger)))
```
(`o.ok → defragOptsOk o`: a lemma, `OptsM.ok`'s fields.)
- *Producer:* the proved `newBackend` (`backend.go:219-236,243-271`): `bopts` allocated and set, passed to `bolt.Open`,
  never written after (the options' ownership comes back from `Open`'s post, today dropped at `newBackend.lean`'s
  `wp_apply (hOpen …) … as %db %err ⟨-, Hres⟩`; discarded there); `nonBlockingDefrag: bcfg.NonBlockingDefrag` in the
  struct literal, never written after (`ipersist` of the field); `safeRangeDeleteMu`'s guard from its `init_RWMutex`
  in `backend_initGuardedInH` (`rep_guard`, as `b.mu`'s).
- *Consumers:* `defrag` (`b.nonBlockingDefrag`), `defragNonBlocking` (`safeRangeDeleteMu.Lock`), `createDefragTmpDB`
  (`*b.bopts`), `finishDefrag` (`bolt.Open(dbp, 0o600, b.bopts)`); `defragOk` is then `isBackend`'s (the premise
  leaves the four specs).
- *Polarity:* POS in the bootstrap axioms' posts and `Serve_dist`; its producer is the proved `New`, as for every
  conjunct of `isBackend` (the axioms' backends come from `storage.OpenBackend`/`RecoverSnapshotBackend` → `New`).

**(c) The bulk copy's key facts** (`bulkFits_of`'s premises: the mark sub-task's item 2), a premise of
`defragNonBlocking.spec`, `defrag.spec` and `Defrag.spec` (not `New`'s: they are facts of mvcc's parameters and of the
data the store restored):
```lean
/-- (#92 2a-bis B4) **The safe-range keys' facts the bulk copy needs** (persistent): the backend's compaction keys'
value records well-formed safe-range keys at the open (`fkVR`'s bit), `key` is safe-range, and a well-formed key fits
bbolt's `MaxKeySize`. -/
def defragKeysOk (γ : BNames) (P : BParams) : IProp GF :=
  iprop(∃ g : FkG, fkVR γ g ∗ ⌜g.1.1 = true ∧ P.SB go!"key" = true ∧ ∀ k, P.KV k → k.length ≤ bbolt.maxKeySize⌝)
```
- *Producer:* the pure parts are facts of mvcc's `KBReal.P` (`InvStore.lean`: `SB n = decide (n = keyName)`, `KV =
  mvcc.bucketKeyOk`, 17 or 18 bytes ≤ 32768: a lemma `KBReal.P_defragKeys`); `fkVR γ g` with `g.1.1 = fkWInit P D =
  true` is what mvcc's restore establishes (`RestoreStoragePre.lean`, `RestoreImageOpen.lean`: `fkWInit_of_wf hwfD`,
  kept in the store as `fkVM`/`fkVD`); the server's `Defragment` (row 6) takes it from `isMvcc`.
- *Consumer:* `defragNonBlocking` (`bulkFits_of`, through `dmark_begin`'s `entWfD (fkEnt P) D`).

### B5. `createDefragTmpDB`'s call permission and `PathFits`

- **The share.** `createDefragTmpDB.spec`'s pre and post: `osCallPerm (callKey R d) 1` becomes `osCallPerm (callKey R d)
  qc` (a new binder `qc : Qp`), given back at `qc`. Every call it makes in `d` takes any share: `os.CreateTemp.spec`
  (`osCallPerm (callKey R dir) qc`), and on the error path `os.Remove(temp.Name())` (`os.RemoveN` specs, any `qc`);
  bbolt's `Open` with the custom `OpenFile` works on the file (`Stat`, `flock`). `dfgDir path j h` already holds a share
  (`osCallPerm (callKey R d) qr`), and a `bPath` holder has `nameAtFQJ`'s share: no caller needs the whole.
  - *Who produces:* the caller (`defragBlocking`/`defragNonBlocking`) from `dfgDir`. *Consumer:* `os.CreateTemp`,
    `os.Remove`.
- **`PathFits`.** `createDefragTmpDB.spec`'s success post gains `PathFits (child d bn)` in its pure conjunct:
  ```lean
          ⌜tdbp = child d bn ∧ defragTmpName bn ∧ NameOk bn ∧ PathFits (child d bn) ∧ hb.cur !! bn = some (.file i) ∧
            γt.ns = Nt ∧ γt.lvl = lt⌝ ∗
  ```
  - *Source:* the file system's semantics has no successful open of a path that does not fit
    (`GooseLang/Ext/Fs/Impl.lean`, the open step: success only under `PathFits p`). Two proved `os` specs carry it out
    (post-side strengthening, untrusted): `os.OpenFile.specCreateExclS`/`specCreateExclSnc`'s success arm
    (`Spec/os/OpenFileExclS.lean`) `⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧ o = some (x, s, i) ∧ PathFits (child d b)⌝`,
    and `os.CreateTemp.spec`'s success disjunct the same of `child dir (os.tmpName pattern k)`.
  - *Consumer:* the defragmentation, for `finishDefrag.spec`'s `nameAtFQ tdbp 1 it` (its `PathFits path`).

### B6. `defragFits` of the committed data

`defragdb.spec`'s premise `defragFits Dc` (`DefragDefs.lean`: every bucket name and key non-empty and within
`MaxKeySize`, every entry within `bboltEntryMax`); bbolt's `boltTx_fit` gives only `0 < |k|` and `|k| + |v| ≤
bboltEntryMax` (a file bbolt opens may hold longer keys, `Spec/go_etcd_io/bbolt/Data.lean`).

- **The conjunct**, in the plain commit invariant's open-or-swap case (`InvBackend.lean`, `cmtBody`):
  ```lean
  def cmtBody (γ : BNames) (P : BParams) (W Pk : IProp GF) : IProp GF :=
    iprop((∃ (Dc : Data) (gd : Gen), (dbHalfAt γ.db gd Dc ∨
        (genCur γ.db (1 : Qp).half none ∗ swpTok γ.db (1 : Qp).half Dc)) ∗
      fkRd γ P (Dc, ⟨∅, W64 0⟩) ∗ cmtRegs γ P W Pk Dc ∗ dmarkOk γ P Dc ∗ ⌜defragFits Dc⌝) ∨
      (bStopped γ ∗ dmarkStop γ))
  ```
  and the batch session's (`sessWf`/`safeSt`, `InvBatch.lean`) `defragFits st.S` (the writer's contents).
- **Preserved by every commit** (sketch): the commit point (`batchTx.commit`'s `kvGlue_Tx__Commit_kv`) moves `Dc` to the
  session's `st.S`, whose `defragFits` the session keeps: `UnsafePut`/`UnsafeSeqPut` (both `batchTx` and
  `batchTxBuffered` specs) have the premises `0 < kb.length → kb.length ≤ maxKeySize` and return only with
  `kb.length + vb.length ≤ bboltEntryMax` (bbolt's `Put` refuses a larger entry; `lg.Fatal`); `UnsafeCreateBucket` the
  premises `0 < bi.name.length → bi.name.length ≤ maxKeySize`; deletes (`UnsafeDelete`, `UnsafeDeleteBucket`) only
  remove. The other openers (`BeginGlue`, `RegSnap`, the swap laws, the mark's laws) keep `Dc`.
- **Producer at the open:** `New.spec` (and `newBackend.spec`, the plain storage openers `OpenBackendPlain`,
  `OpenSnapshotBackendPlain`, `RecoverSnapshotBackendPlain`) gain the premise `⌜defragFits D⌝` of the opened data `D`
  (`newFileM … D …`); `NewAlloc` puts it in the invariant and the first session. Above the proved openers: a fresh data
  directory has no file (`D = ∅`); a restart's file holds what earlier commits made durable, each `defragFits`
  (in crash mode the durable image's record would carry it: landing 2b, m1's invariants, not now). For the bootstrap
  axioms, whose posts then claim it (POS), the producer argument is the proved opener's premise, met by the
  deployment's initial state (no data file, or one etcd wrote through bbolt's checked `Put`/`CreateBucket`:
  `ErrKeyTooLarge`, `ErrBucketNameRequired`).
- **Consumer:** `defragBlocking` (`defragdb(b.db, tmpdb, …)` at the swap's `Dc`, read from the commit invariant's swap
  case beside `swpTok`).
- *Alternative* (no new conjunct): prove `defragdb`'s `Put`-error path (the temporary writer's loans of the live read
  transaction released before the deferred `Rollback`), and drop the premise; the defragmentation then returns the
  error on oversized keys, as Go does.

## Landing 2a-bis, continued (branch `defrag-2abis/2026-12-18`, 2026-12-18, second session)

**Built** (ledger 2026-12-18: "B3 built", "bbolt `Open.spec`: a third holder", "B5 built", "B4 (a) built"):
- **B3.** `kpOut` gives out `ownRB … R0 ∗ rbktOf ↦ cm ∗ cm ↦$ ∅ ∗ rwgOf ↦ wg ∗ wg ↦ zero`; the resume takes `R2 = R0 ∨ R2 =
  R0.reset` with fresh fields. The generalization is a defaulted argument: `commitSt st C' tx' cnt' (Rx := st.R)` sets
  `R := Rx.reset`; `rtRes_cm_close(V,X)` and `commit_ghost` take `(Rx := R) (hRx : Rx = R ∨ Rx = R.reset)`;
  `commit_final`/`commit_bgOk` an implicit `Rx` and an auto-param `hRx`; the leaf facts (`fkOkG_commit`, …) an implicit
  `Rx` (`rvBkt_reset_eq` new). Every existing use is unchanged.
- **bbolt `Open` with a caller's `OpenFile`.** A third holder `OpenHold.file sy tf fd i` (the caller's open file `i`;
  the options hold the model `o`'s fields but `OpenFile`, which returns `(tf, nil)`: `ofRet`). `Open.spec`'s text and the
  `caller`/`inv` arms are unchanged; `OptsM.ok` unchanged. No axiom states `Open.spec`, `OpenHold`, `OptsM`.
- **B5.** `PathFits (child d b)` in `specCreateExclS(nc)`'s and `CreateTemp.spec`'s success arms (from
  `openCreateStep_cases`, threaded through `wp_osOpenCreateSQX`'s `W`); `createDefragTmpDB.spec`: `qc`, `[FsNoErrAll]`,
  `PathFits`, `∃ h2` for the other names. `createDefragTmpDB` **proved** (`backend__createDefragTmpDB.lean`), not linked.
- **B4 (a).** The three metrics in `backendInit`; `finishDefrag.spec` without `defragHist`.

**Not built:** B4 (b) (`defragFldOk` in `isBackend*`'s file conjunct, produced by `New`/`newBackend`), B4 (c)
(`defragKeysOk` premise), B6 (the alternative: `defragdb`'s `Put`-error path), `defragBlocking`/`defragNonBlocking`,
linking `defrag`/`Defrag`/`createDefragTmpDB`. See `HANDOFF-2abis.md` (the job's scripts directory).

## Landing 2a-bis, third session (branch `defrag-2abis/2026-12-18`, 2026-12-18)

**Built** (ledger 2026-12-18, "B4 (b) and (c)"):
- **B4 (b).** `defragFldOk γ b` (`InvBackend.lean`): `b.nonBlockingDefrag ↦□ nb`, `safeRangeDeleteMu`'s guard at
  `srdRight γ b`, `b.bopts ↦□ bo`, `bbolt.optsAtNoErr bo DFrac.discard o`, `⌜o.ok⌝`, the logger nil or the backend's
  `boltLogger` (no `onFs`: `New` is generic in the file extension's instances), beside `defragMuOk` in the file conjunct
  of `isBackendX`, `isBackendXH`, `isBackendS` and `HooksLaws`/`HooksLoeb`'s copies; `isBackend(S)_defragFldOk`.
  Produced by `backend_initGuardedInH` (and its four wrappers) from `defragFldPre b` (the γ-free part) and the guard
  `rep_guard` gives at `safeRangeDeleteMu`'s init. `newBackend` keeps `Open`'s returned options: `optsAt_bolt`,
  `optsAtS_bolt`, `optsAtS_boltS` and the internal `hOpen` posts now return `InitialMmapSize`'s bound, and
  `optsAt_keep` persists the options as bbolt's.
- **B4 (c).** `defragKeysOk γ P` (`DefragOk.lean`) a premise of `defragNonBlocking`, `defrag`, `Defrag`; `defragOk`
  gone from the four specs and deleted (`defragOptsOk_of_ok` in its place).
- **Linked:** `createDefragTmpDB` (`os.CreateTemp`'s linked proof passed as a term).

**Not built, blocked** (ledger 2026-12-18, "finding, B6's alternative fails"): B6's alternative cannot be proved:
`defragdb`'s deferred `tx.Rollback()` of the live read transaction runs before the temporary writer's, which still
holds `putLoan`s of shares of `boltTx tx` that only `txDone tmptx` returns (`putLoan_done`). And `defragNonBlocking`'s
`catchUpDefrag` call needs `catchUpOk`'s bucket-name bound of the swapped data, which nothing produces. Options for
coordinator-E: (a) B6's conjunct `⌜defragFits Dc⌝` in the plain commit invariant (serves both proofs); (b) keep
`defragBlocking` blocked and drop `catchUpOk`'s name clause by proving `catchUpDefrag`'s `CreateBucketIfNotExists`
error path (its defers run the writer's rollback first). `defragBlocking`, `defragNonBlocking` unproved; `defrag`,
`Defrag` unlinked.

## Gap 6: `b.db.Path()` outside the batch lock (2026-12-18, #92 2a-bis; coordinator-E's approval, placement (a))

**The server's obligation (row 6).** The non-blocking defragmentation reads `b.db.Path()` (`backend.go:516`, inside
`createDefragTmpDB`, and `:720`) holding neither `b.mu` nor the batch lock, and `backend.Close` (`backend.go:484-490`)
does not take `defragMu`; bbolt's `close()` writes `db.path`. So the server must not run `backend.Close` concurrently
with a `Defragment`: otherwise it is a data race on `db.path` (and on `b.db`, which `Close` reads under `b.mu` while a
non-blocking defragmentation's `finishDefrag` writes it under `b.mu` too, so that one is ordered). **Checked (coordinator-E, 2026-12-18,
fork `3677461`): no race.** `EtcdServer.Defragment` holds `bemu.RLock()` for its whole call (`server.go:997-999`).
The server's stop: `run`'s shutdown calls `Cleanup()` (`server.go:851`), which closes the backend under `bemu.Lock()`
(`server.go:979-981`); `embed/etcd.go:277` calls `Cleanup` only before serving. `applySnapshot` swaps under
`bemu.Lock()` (`server.go:1090-1143`) and closes `oldbe` only afterwards (`:1183`), when `s.be` is `newbe`.
`RecoverSnapshotBackend`'s `oldbe.Close()` (`storage/backend.go:123`) and `bootstrap.go`'s closes run during bootstrap,
before serving, and the bootstrap defragmentation (`bootstrap.go:399`) runs sequentially in the same function.
`etcdutl defrag` and `verify` are offline single-process tools. So no `issues/` entry. In the proof the exclusion is the
open token: a defragmentation holds `bOpen γ qo` and `Close` takes `bOpen γ 1`; at row 6 the server's `bemu` resource
carries the open flag's shares (`Defragment`, a reader, takes one; the writer, `Cleanup` and `applySnapshot`'s swap, the
whole).

**Step 1 (built, ledger "bbolt's fractional closer token").** `bbolt.boltCloserQ γ q` (`boltCloser = boltCloserQ γ 1`,
shares split and join) and `DB.Path.spec` at any share.

**Step 2 (built 2026-12-18 as revised below, approved by coordinator-E; ledger "the closer token's lent half,
`dfInv`"; laws in `backend/DefragClo.lean`).** The approved
step put the backend's share of the closer token in an invariant (inside `defragMuOk`) and read it through an
atomic-accessor `DB.Path` spec. The read is not atomic: Goose's load of `db.path` is Perennial's non-atomic read
(`StartRead`, then `FinishRead`), so the share is held, in its reading state, across two steps, and no invariant can be
open around the call. A reader must take the share out of the invariant and leave a marker, and every other opener must
refute the marker:
- the invariant `dfInv γ b γL` (in `defragMuOk`, for `Close`, and in `defragRes`, for the readers): **A**, the current
  generation's sixteenth of `genCur` with its history entry, half of its closer (`boltCloserQ gd.names ½`; the batch
  lock's `dbRestF`/`dbRestS` keep the other half) and half of a lend token `γL` at `none`; **L** (lent), half of `γL`
  at `some f` and the lender's share `f` of the open flag (`dghostVar γ.opn (own f) false`); **C** (closed), `bStopped`,
  the swap's data whole and `γL`'s half at `none`;
- `defragRes` holds the other half of `γL` (at `none`), so one lender at a time: a lender at the start refutes L by
  `γL`, C by the share of the open flag it deposits; at the return, A and C by `γL`;
- `Close` refutes L by `bStopped` (it derives it from the commit invariant, plain or crash, holding the half the stop
  took out), C by its swap data, and takes A's half of the closer (the `genCur` sixteenth names its generation);
- the swap lends too, instead of moving the invariant through `none`: `swap_enter_inv` takes `b.mu`'s eighth and
  `defragRes`'s parts, lends (the invariant's sixteenth and closer half come out, making the quarter the swap needs),
  `finishDefrag` closes the old database with both closer halves, splits the new one's and returns the lend at the new
  generation, `swap_back_own` returns it at the old one. The swap laws' `genCur` moves stay as they are;
- the non-blocking `Path` law, for `createDefragTmpDB.spec`'s parameter triple: `{{ bOpen γ q ∗ dfGen γ b db }}
  db.Path() {{ RET #path; bOpen γ q ∗ dfGen γ b db }}` at `bFile γ path`, `dfGen` being `defragRes` but its `b.db`
  points-to (the callee takes that apart).
As built: the lend's mark is a share `f` of the open flag (`dghostVar γ.opn (own f) false`); `swap_enter_inv` takes
`b.mu`'s `genCurAt ⅛ db'`, `dfGen γ db'` and that share and gives `dfLentTok γ ql ∗ boltCloserQ gd.names ½`;
`swap_back_own` and `finishDefrag.spec` take those and give back `dfGen` (in `defragRes`) and the share. `Close`
derives `bStopped` from the commit invariant (`cmtInv_stopped`; in crash mode in `kvGlue_DB__CloseK`, under the crash
token, from `cmtInvLastR`'s stopped case, with no crash definition changed).

## Landing 2a-bis, fourth session: the defragmentation proved and linked (2026-12-18)

**Proved and linked** (backend `Link`): `defragBlocking`, `defragNonBlocking`, `defrag`, `Defrag` (and `createDefragTmpDB`,
third session). The interim premise `bModeTag γ none` stays (landing 2b). Coordinator-E's rulings (#92): no `defragFits`
conjunct in the commit invariant; option (b) through bbolt's `boltTx_names`; the bbolt loan law; gaps 1–10. Each change
has a ledger entry of 2026-12-18 (untrusted):
- bbolt: the rollback-only writer `boltTxRb` (`boltTx_rb`, `putLoan_rb`, `Tx.Rollback.spec`'s `rb` arm,
  `Inv/LoanRb.lean`); `boltTx_names` (a read transaction's bucket names within `MaxKeySize`: the model's D12 at `Open`);
  the fractional closer `boltCloserQ` and `DB.Path.spec` at any share.
- `defragdb.spec` without `defragFits` (deleted; `Put`'s error by the loan law, names by `boltTx_names`); `catchUpOk`
  without its name clause; both Begin triples return `Q`.
- gap 1 `genAt` records `ns = dbNs path` (`genAt_path_eq`); gap 2 `wbTok` spent (2 blocking, 3 non-blocking/`defrag`/
  `Defrag`, a budget counted against `wbInit`); gap 3 the swap laws and `finishDefrag` at any share of the open flag;
  gap 4 `Q`; gap 5 `cleanupTmpDB` at any share of the call permission (`os.RemoveAll.specFileS`); `bFile γ path` in the four
  pres; `defragLimit` in `backendInit`; `dfgDir` gives `NameOk`; gap 6 the closer's lent half (`dfInv`: open, lent,
  closed; `dfGen_path` for the non-blocking `Path` reads; the swap lends; crash `Close` re-framed in its proof only);
  gap 7 `levelTok 0`; gap 8 the mark keeps present safe-range buckets (`UnsafeDeleteBucket`'s premise `P.SB n = false`,
  already met); gap 9 `LockOutsideApply`'s post keeps `p0 = pend`; gap 10 `rdTok` in the non-blocking specs (the
  `b.mu.RLock()` around `odb := b.db`).
- Findings: `issues/bbolt-long-bucket-name-unreadable` (upstream bbolt v1.5.0 panics reading a bucket whose name is
  ~2 GiB; fixed on upstream main, etcd-io/bbolt#1400); `nonissues/etcd-backend-defrag-nonblocking-deleted-safe-range-bucket`.
  Row 6: `backend.Close` cannot race a `Defragment` (`bemu`; "Gap 6" above).
- Row 6's `EtcdServer.Defragment` must supply: `isBackendS`, `bOpen`, three `wbTok`, `levelTok 0`, `rdTok`, `defragKeysOk`,
  `bPath`, `bFile`, `bModeTag γ none`, `dfgDir`.

## Landing 2b-1 (branch `defrag-crash/2026-12-18`, 2026-12-18): the inode into the generation, m1's share

**Approved split** (coordinator-E, #92): 2b-1 = Amendment 3 (a) + (d), no swap change; 2b-2 = (b) + (c), on a fresh
branch once 2b-1 is queued. Estimate (2b as a whole): 2900–4900 lines, about 3900; 2b-1 about 2000–2600 before the
window fix below, 2500–3300 with it.

**Shim (a).** `BModeF.at md i0` keeps its signature, the inode vestigial (docstring); `BMode.tagOf` returns the crash
flag; `bModeTag γ (t : Bool)`. **Cleanup task (later):** remove `BModeF.at` and the vestigial `i0` arguments it carries
(about 266 `.at i0` sites in 64 files), making `BModeF` the mode.

**Fractions of `inoCur`** (whole 1): path claim ½ (`bPathQ q` holds `q/2`: code's `bPathQ ½` ¼, the body's ¼ in
`dataBkOpen`), `dbRestF` ¼ (was ½), the commit invariant ¼ (crash: inside each `cmtBodyK` case; plain: a second
invariant `inv inoN (∃ i, inoCur ¼ i)` in `cmtInv`, opened only by plain `finishDefrag`'s update). `bClosed` ¼ (from
`dbRestF`; `bPath_join` needs agreement only). Row 6 lends the body's `osNames ½` and its `inoCur ¼` together.

**Where m1's share sits.** In `dataBkOpen g o i0` (held in `moved`, `run true`, `live _ false`: exactly the phases with
an open backend), with the pin `g.γpk` naming the share's ghost name (`γb.db.ino`) in place of the inode; so no
`inoCur`-free variant of `dataDbName` is needed. A deviation in placement from the approval's "beside `dataDbName`",
not in the layout.

**Design gap (ledger 2026-12-18, "landing 2b-1 … the open window"; pending coordinator-E).** Between bbolt's commit
inside a crash-mode `New` and its return, the record is in `recInv`'s moved case (`cmtInvKcH`), all of `inoCur` is
code's, and the body (`ropen`/`opened`) reaches the record through `bkRecAt_crash` with no share to agree the inode.
Proposed: a flag `gq` from the commit point, and m1's quarter deposited in `recInv`'s moved case until the body's
`ropen → run true` (`opened → moved`) step takes it. Nothing is built until it is decided.

**As built (2026-12-18, ledger "landing 2b-1: the parked quarter in the tag, no flag").** The flag design above was
replaced while building: the closed file's takers (`cmtKc_take` at the stale open's rename, `robust/DataRestartOpen`,
and the server rows' `.recover` rename, `KBStep`) need the closed file's inode agreed with the name's, which the flag in
the record's handoff could not give (its moved generation is existential and `New`'s post cannot name it). Instead:
- `tagIno γv (some i0) := inv inoMN (inoCur γv ¼ i0)` (`InvBackend.lean`): the opener's quarter (Amendment 3 (d)),
  parked at the opened file for the backend's life in 2b-1, in an invariant of its own, back in `bModeTag` (so the
  restart laws, `isStopChansM` and the rows keep their text). `tagIno_agree`: any other share agrees with `i0`.
  `New` allocates it after `vdb_alloc` (after bbolt's commit; nothing inside the commit), from the path side's half.
- `recInv`'s moved side carries `tagIno γ.db (some i0)`: `bkRecAt_crash` agrees the moved record's file with `i0`.
- `cmtKc_take`/`cmtKc_takeAt` take `tagIno γ.db (some i0)` (and the parked quarter's namespace in the mask) and also
  give the commit invariant's quarter, which `cmtKc_untake` takes back.
- `inoCur`'s quarters: crash mode: path claim ½ (code's `bPathQ` ¼ from `newOutM`, the opener's ¼ parked in
  `tagIno`), `dbRestF` ¼, the commit invariant's crash cases ¼; plain mode: path ½, `dbRestS` ¼, `inoInvP` ¼
  (`finishDefrag` moves all three; its spec's pre gains `inoInvP`).
- No flag `gq`, no `recFlag`, no m1 record-pin change: nothing takes the quarter in 2b-1. **2b-2** must make it
  takeable (the swap moves `inoCur` whole): the take at `ropen → run true` / `opened → moved` with a flag in the
  record's handoff, as in the ledger's "the open window's fix as built" entry, and the takers' agreement then from m1's
  taken quarter.
- **Deviation** from the approved "the tag's `some i0` vestigial": the mode's `i0` is vestigial, the tag's names the
  opened file (where the quarter is parked). Cleanup task: remove `BMode.crash`'s `i0` once 2b-2's take replaces the
  parked quarter.

## Landing 2b-2 (branch `defrag-crash2/2026-12-18`, 2026-12-18): the crash swap

**Phase 1 (coordinator-E's order, #92): the takeable quarter. Design settled; the exchange proved standalone**
(`backend/InoHold.lean`, defs tier, imported by nothing yet; ledger 2026-12-18 "landing 2b-2: the takeable quarter").

2b-1 parks the opener's quarter of `inoCur` for the backend's life (`tagIno γv (some i0) := inv inoMN (inoCur γv ¼ i0)`
in `bModeTag`). The crash swap must move `inoCur` whole, so the quarter must become takeable. The two takers of 2b-1
must still learn that the closed or crashed file is the one the name `db` names:
- `bkRecAt_crash`, through the record's handoff;
- `cmtKc_take(At)`, at the stale open's rename in `robust/DataRestartOpen` and at the server rows' `.recover` rename
  in `KBStep`.

**The form.** The quarter is parked against an exchange token. The **opener chooses its name** (as it chooses `γt`,
K-10) and keeps the token:
- `inoPark γv i0 gq := inv inoMN (inoCur γv ¼ i0 ∨ token gq)` (persistent);
- `inoHold γv i0 gq i := inoPark γv i0 gq ∗ ((token gq ∗ ⌜i = i0⌝) ∨ inoCur γv ¼ i)`: the opener's exclusive share
  of the current file `i`. It is either the token (the quarter still parked, so `i` is the opened file) or the quarter
  itself.

**Laws (proved, `InoHold.lean`).**
- `inoPark_alloc`: `New`, after `vdb_alloc`, parks the path side's quarter at the mode's token name. `New` needs only
  the name, not the token.
- `inoHold_init`: the opener's share from the parked invariant and the token.
- `inoPark_agree`: the token alone agrees any share with `i0`. This is the record's crash law before `New` returns,
  when the opener holds only the token.
- `inoHold_agree`: the holder agrees any share with its `i`.
- `inoHold_take` / `inoHold_of_cur`: the quarter out, and back at any file.
- **`inoHold_swap`**: the swap's exchange. The holder's lent share and the other three quarters (code's `bPathQ` ¼,
  `dbRestF`'s ¼ under the batch lock, the commit invariant's crash case ¼) agree on the old file. They move to the
  renamed file `i1`, and each goes back at `i1`, the holder's share included.

After a first swap the token stays in the parked invariant. No token holder exists any more, and every share is a
plain fraction of `inoCur`, so they agree by `ghostVar`.

**Why this form, against the alternatives tried on paper.**
- *No take at `ropen → run true` / `opened → moved` (2b-1's plan).* With the opener's token there is no separate take.
  The opener holds `inoHold` from the open on, and only the swap exchanges the token for the quarter. The token is
  allocated before the open, so the window between bbolt's commit and `New`'s return (2b-1's first entry) does not
  arise: the opener's crash law there uses `inoPark_agree` through `recInv`'s moved case.
- *The opener chooses the name.* A name allocated by `New` (at the commit, or with the tag) reaches the opener only
  through the update's post (`bkRecAt`) or `New`'s post. Those share no binder (the defect of 2b-1's flag design), so
  the opener cannot tie the two. A name in the mode is known to the opener, to `recInv` (it takes the mode's names) and
  to `New`'s post (`newOutM` matches on the mode). So nothing needs a "moved" witness.
- *Not `γt`.* The crashed side consumes `token γt` (`crashed ∗ token γt`), and the closed file's take deposits it.
  After a swap the holder has the quarter at `i1` and could not get `token γt` back from an invariant that holds the
  quarter at `i0`.
- *Not a view variable* (`∃ i, inoCur ¼ i ∗ ghostVar gv ½ i` parked, the opener holding `gv ½`). It is equivalent, but
  the opener cannot allocate `gv ½ i0` before the open knows `i0`.

**What phase 2 changes for it (not built).**
- `BModeF.crash`/`BMode.crash` gain the opener's token name `gq` (15 constructions, ~86 matches). Every crash-mode
  opener allocates `token gq` beside `token γt`: m1's restart and first start, `DataBorn*`, the server's crash-image
  slot, `DataLeftCrash`, and the rows of `KBStep` (`SrvRowsB` gains the name).
- `tagIno` leaves `bModeTag`: the tag goes back to the crash flag and its names, as Amendment 3 (a) intended.
  `recInv`'s moved side holds `inoPark γ.db i0 gq` (its `gq` the mode's). `newOutM`'s crash arm gives
  `inoPark γ.db i0 gq`, from which the opener forms `inoHold γ.db i0 gq i0` with its token.
- `bkRecAt_crash`/`bkRecTok_crash` take `token gq` (kept) and agree by `inoPark_agree`.
- m1's open phases after `New` returns (`dataBkOpen`) hold `inoHold γb.db i0 gq i`. They reach the record by the
  handle (`bkHandle`, `New`'s `γ`, as `dataBk_crash` does today) and agree by `inoHold_agree`.
- `cmtKc_take(At)` takes `inoHold` in place of the tag.
- The swap (design (b)+(c)). `Defrag`'s crash spec takes the caller's `renStep`-style hook, through which row 6 lends
  m1's `osNames ½` of `db` and its `inoHold`. At the rename's commit point `finishDefrag` opens the commit invariant and
  applies `inoHold_swap`. The crash swapping case keeps the old record until `Close`, then `dbFileDurC i Dc`; the
  synced temporary file holds `Dc`.

**Polarity (for coordinator-E).** Everything is untrusted (proof definitions, proved specs).
- The bootstrap axioms reach `recInv` through `newFileM`'s update post, a positive position.
  - Relative to 2b-1 (`e325483a892`), the moved side's `inv (inoCur ¼ i0)` becomes `inv (inoCur ¼ i0 ∨ token gq)`, a
    weaker claim.
  - Relative to `origin/lean`, it is a conjunct 2b-1 added (2b-1's approval pending).
- `bModeTag` loses `tagIno` (weaker).
- `BModeF` gains a name field; the axioms quantify over the mode.

Phase 2 re-checks all of this on the built text before landing: `axdiff`, the fingerprints, and the post-side
reachability check.

**Phase 2 estimate (before building, as ordered).**

| Part | Lines |
|---|---|
| The quarter's rewiring: the mode's field, ~170 `tagIno` uses, the openers' tokens, the takers, m1's `dataBkOpen` | 700–1100 |
| The crash swapping case and the crash path of `finishDefrag` (plain `finishDefrag` is 521 lines; the crash path adds the hook's commit, the swapping case and the crash-mode `Close`/`Open`) | 700–1200 |
| (c): the crash specs of `finishDefrag`/`defrag`/`defragNonBlocking`/`Defrag`, and the hook's threading | 300–500 |
| Notes | 100 |
| **Total** | **1800–2900, about 2400–2800** |

This is at or above the 2,500-line bound, so it is reported before building.

**Phase 2 re-estimate (2026-12-18, after coordinator-E's go-ahead with a 3,200-line stop; nothing built).** The
estimate above priced only `finishDefrag`'s crash path. Dropping `bModeTag γ none` from `Defrag` needs the whole chain
in crash mode, and none of it exists:
- `defragBlocking`/`defragNonBlocking` (647 + 788 lines) take the plain tag and open `cmtInv` (`cmtInvMH_plain`).
- The swap laws (`SwapLaws.lean`, 374 lines: `swap_enter_inv`, `swap_back_own`, `swap_advance`) are over the plain
  `cmtInv`. `cmtBodyK` has no swap case.
- The mark and the delete variable (`dmark`, `dpd`; `DefragMark.lean`, 567 lines) live only in the plain commit
  invariant.
- The keep-open stop `unsafeCommit(true)` has no crash-mode swap entry. In crash mode the database is bbolt's crash
  record (`dbCrashKeep`), not `boltState`, so entering the swap takes it out of a different form.
- `finishDefrag`'s crash path reopens through bbolt's crash-mode `Open`, with its record handoff (`recInv`'s pattern),
  besides the caller's rename hook.

Revised estimate:

| Part | Lines |
|---|---|
| The quarter's rewiring | 700–1100 |
| The crash swap case and its laws, with the mark and `dpd` in `cmtBodyK` | 800–1500 |
| The crash-mode keep-open stop | 200–400 |
| `finishDefrag`'s crash path, with crash `Close`/`Open` and the hook | 900–1500 |
| `defragBlocking`/`defragNonBlocking`/`defrag`/`Defrag` generalized over the mode, and (c) | 500–900 |
| Notes | 100 |
| **Total** | **3200–5500, about 4000** |

This is above the 3,200 stop, so phase 2 was not started. Options for coordinator-E:
- (i) Land 2b-1 with phase 1's module and do the crash chain as its own landing 2b-3: first the quarter rewiring
  (700–1100, which removes 2b-1's parked quarter and its deviation), then the swap laws and stop, then
  `finishDefrag`/`Defrag`.
- (ii) Authorize the full size.

**Decision (coordinator-E, #92, 2026-12-18): option (i).** The first landing is 2b-1 together with **stage 1**, the
quarter rewired onto `inoPark`/`inoHold`, on this branch. `Defrag` stays plain-only (`bModeTag γ none`) in it.
**Landing 2b-3** follows on a fresh branch once this one lands, in two stages:
- stage 2: the crash swap case and its laws, the mark and `dpd` in `cmtBodyK`, and the crash-mode keep-open stop;
- stage 3: `finishDefrag`'s crash path (crash `Close`/`Open` and the caller's rename hook), and
  `defragBlocking`/`defragNonBlocking`/`defrag`/`Defrag` generalized over the mode, dropping `bModeTag γ none`
  (design (b)+(c)).

Estimate for 2b-3: 2500–4400 lines (the 3200–5500 above, less stage 1).

**Stage 1's design (proof choices; ledger 2026-12-18 "landing 2b-2 stage 1").**
1. **The mode.** `BModeF.crash KB IC Out gic gout γt gq h hK` and `BMode.crash i0 … γt gq …`. `gq` is the opener's
   exchange token name, which the opener allocates (`token gq`) and keeps, beside `token γt`.
2. **The tag.** `tagIno` is deleted, and `bModeTag γ t` is the dghostVars only (the crash flag and its names).
   `isStopChansM_tag` and its copies (`isStopChansM_tagIno*`, `sel_*`, `selGH_*`) are deleted. `bClosedM γ (some i0) D`
   becomes `recClosedAt γ D`.
3. **The open.**
   - `recInv γd i0 D KB gh P W Pk IC Out gic gout γt gq`: its moved side holds `inoPark γ.db i0 gq`.
   - `bkRecAt … γt gq`, `bkRecTok i0 D KB γt gq` (with `token gq` beside `token γt`).
   - `bkRecAt_crash`/`bkRecTok_crash` agree by `inoPark_agree` (the token in, consumed with `token γt`).
   - `newOutM`/`newOutMH`/`openOutM`/`openOutMH` (crash arm): `+ inoPark γ.db i0 gq`. `New` parks the path side's
     quarter with `inoPark_alloc`.
4. **The holder.** A crash-mode backend's opener holds `inoHold γ.db i0 gq i` (`i` the current file: `i0` until 2b-3's
   swap), built by `inoHold_init` from `newOutM`'s `inoPark` and its token.
   - m1's `dataBkOpen` holds it.
   - The server's rows hold it beside `token B.γt` (`SrvRowsB` records `gq`).
   - The restart spec's recovery laws (`bootstrapBackendRestartAt.lean`) drop their `tagIno γo.db … -∗` premise: the
     caller's `Kp` carries the token and `openOutM` the parked invariant.
5. **The takers.**
   - `cmtKc_take(At)` takes `inoHold γ.db i0 gq i` in place of the tag and gives it back with the file at `i`.
   - Every former `tagIno_agree` site (`BackendKeep`, `MemberBackendF0I`, `DataUCrash`, `DataURestDCrash`,
     `DataCrash`, `FirstContractK`, `CrashContractK`, `DataBornRestartBackend`) agrees by `inoHold_agree` (or by
     `inoPark_agree` with the token).

**Stage 1 as built (2026-12-18; ledger "landing 2b-2 stage 1", its "As built" bullets).** Items 1–3 and 5 as designed,
with these differences:
- The takes are one generic lemma (`cmtKc_takeAtA`/`cmtKc_takeA`, any resource that agrees the file) with two forms:
  `inoHold` (`cmtKc_takeAt`/`cmtKc_take`) and `inoPark ∗ token gq` (`cmtKc_takeTok`/`cmtKc_takeAtTok`), the latter for
  holders that keep the token inside an invariant and need it back on an abort. The record's crash laws give the token
  back.
- Item 4's holders, as built: the keep `KeepB` holds `inoHold`; the server's rows (`SrvRowsB.γgq`, `γgq1`), the first
  start's row (`SrvKN.γoq`, `dbOpenF`) and m1's body (`DataO.γq`, in `dataLive`) hold the token, the park sitting in the
  open's output, the handles (`bkHandle`, `recHandle`) or the record. m1's `dataBkOpen` itself is unchanged.
- The m1 crash directory's own opens (the server's own backend, which 2b-3 swaps; deviation withdrawn): DataU's `mfU`
  has its own name (`DataGU.γcq`). DataBorn's opens (`openSeedMd`, the `*PendingMd`, `dataOpenUpdC`'s born callers)
  still use `gq := γt` (`bkRecAt_crash_self`): their per-open names need the `γK`/`γO`/`BornPh` tuples threaded
  (estimate 400-700 lines), stopped at the size bound.
- `bootstrapContractK` (an open law of the per-machine crash-safety theorem) gains `token gq` and `gq = kp.γoq`.

- **Ruling (coordinator-E, #92, 2026-12-18): DataBorn's opens stay on `gq := γt` in this landing.** DataBorn's opens get
  their own name at **2b-3 step 0** (estimate 400–700 lines, with the bound raised for that step). The step threads
  their per-open name through `γK`'s `(γt, i, p, γc)`, `γO`'s 6-tuple and `BornPh`'s `ropen`/`running` views.
  A per-generation name was considered and rejected: a snapshot install runs the old and the new backend's crash laws
  together (`applySnapshot` holds both), so one token per generation is likely unsound. Until step 0, a born backend
  parked at `γt` cannot be swapped, so 2b-3's swap must not be stated over one.

**Stage 1 landed with 2b-1: checks (2026-12-18).**
- **Build.** The full VM build is green (79085 jobs).
- **Gates.** All gates pass except two kinds of expected failure:
  - the tcb fingerprint checks, because `--update` is not run;
  - the four VM-only gates (ufwrite, iris-premise, models, premisefix), which pass when run locally.
- **Other checks.**
  - tier and api: pass.
  - The goose, gen-init and copy-part checks: pass inside the gates.
  - The diff adds no `sorry` and no `axiom`.
- **`axdiff`** (`70f82a52d63` → HEAD): no axiom's text changed, and no `.spec` an axiom names changed (590 axioms).
  - No axiom text, nor any `.spec` an axiom names, mentions `srvMemberDir`, `srvKeyF`, `SrvKN`, `BMode`/`BModeF`,
    `bkRecAt`/`newFileM`, `newOutM(H)`/`openOutM(H)`, `isStopChansM(G)`, `bClosedM`, `bModeTag`, `inoPark`/`inoHold` or
    `bootstrapContractK`.
  - The only text hit is the false positive `bridge.New.wp_proof`, which states `bridge.New.spec`.
- **Fingerprints.** Against `70f82a52d63` and against `origin/lean`, the lists are identical: 15 axioms CHANGED, no NEW,
  no GONE.
  - `EtcdServer.leaseTimeToLive.implOk`, `EtcdServer.monitorStorageVersion.implOk`, `EtcdServer.rangeStream.implOk`;
  - `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`;
  - `etcd_dist.RequestProgress_dist.wp_proof`, `Serve_dist.wp_proof`, `Watch_dist.wp_proof`;
  - `etcd_dist.authd.Lease_GrantOn_dist.wp_proof`, `Lease_LeasesOn_dist.wp_proof`, `Lease_RevokeOn_dist.wp_proof`,
    `Lease_TimeToLiveOn_dist.wp_proof`, `WatchOn_dist.wp_proof`.

  Not re-recorded: coordinator-E runs the polarity walk and re-records.

## Landing 2b-3 (branch `defrag-crash3/2026-12-19`, off lean `19ec78b4f3d`): the crash-mode defragmentation chain

### Step 0: DataBorn's opens get their own exchange-token name (built; ledger 2026-12-19 "landing 2b-3 step 0")

**Estimate before building.** The ruling's mechanism (a sixth component threaded through `γK`'s `(γt, i, p, γc)`,
`γO`'s 6-tuple and `BornPh`'s `ropen`/`running` views) was priced at 400–700 lines. A name derived from the open's own
`γt` is per open just the same and needs none of the tuple changes; estimated 150–350 lines. As built: +252/−202 in 26
files (plus the notes).

**As built (proof choice; untrusted).**
- `gqOf γt` (`m1/DataURunBCrash.lean`, beside `runCrashB`): `c` when `γt = gnEnc c k`. `token_alloc_q` allocates
  `token gq` and then `token γt` at some `gnEnc gq k` (`token_alloc_strong` over the infinite set `gnEnc_infinite`), so
  `gqOf γt = gq` (`gqOf_gnEnc`). `tokQ γt := token γt ∗ token (gqOf γt)`, `tokQ_alloc`.
- Every born open's mode is `.crash … γt (gqOf γt)`: `openSeedMd`, `pendingMd`, `restartPendingMd`, `freshPendingKB`'s
  mode (`WriterFreshInitLinked`), `bornInstall_openCommit`'s `bm`, and the 30 call sites (`dataOpenUpdC`, the bootstrap
  spec's instances, `bkRecAt`).
- The handles park at `gqOf x.1`: `runHB`, `runHBAt`, `runCrashB`, the born store's `backendB` (`DataBornFreshUI`);
  `recHB`/`recSlotB`'s records at `(γt, gqOf γt)`.
- The holders hold `tokQ`: the representation's `ropen` arm (`tokQ γo`), `running` arm (`tokQ γt`), `bornROpenF`; the
  open laws' and glue's pre (`bornOpenGlue.law`, `bornOpenAt`, the selected and restart-selected opens, the install's
  `Kp`, `selectedStore_open`, `bornInstall_openCommit`'s `S`). The allocations of `γo`/`γo'`/`γt` at born opens are
  `tokQ_alloc`.
- The crash laws are the two-token ones: `runCrashB_file`, `bkRec_crashF` and the born crash laws take `tokQ`;
  `bkKc_crash` and `cmtKc_takeAt_hk` take a separate `gq` (the exchange token agrees the file, the crashed-side token is
  deposited); the writer accesses that need `token γt` alone split `tokQ` around the access. `bkRecAt_crash_self`
  (`InvNew.lean`) has no user left and is deleted.
- So no crash-mode backend of the m1 crash directory parks against its crashed-side token any more: 2b-3's swap may be
  stated over any of them.

### Stage 2 estimate (before building; not started)

| Part | Lines |
|---|---|
| A `swapping` case in `cmtBodyK`/`cmtBodyLast` (the old crash record kept until `Close`, `genCur ½ none`, `swpTok ½ Dc`, the registrations) and the mark `dmarkOk`/`dmarkStop` in the crash cases; `cmtBodyLast_forget` | 60–120 |
| The 58 destructurings of `cmtBodyK`/`cmtBodyLast` (20 files: `CommitK` 10, `InvNew` 6, `backend__Close` 5, `DataBornRestartBackend` 5, `SrvLentPending`/`SrvLentInstall`/`DataBornSel` 4 each, …): a new arm each, refuted or carried | 200–450 |
| The crash-case builders gain the mark (`newBackend`'s crash arm, `CommitK`'s re-closes, the stop, `Close`) | 150–300 |
| Crash forms of `swap_enter_inv`/`swap_back_own`/`swap_advance` (`SwapLaws.lean` is 374 lines in plain mode), with `dmark`/`dpd` in crash mode (`DefragMark.lean`'s crash share) | 350–700 |
| The quarter's exchange (`inoHold_swap`) lent through `dfInv` | 100–200 |
| `unsafeCommit(true)`'s crash-mode swap entry (`KeepOpen.lean`; the database is bbolt's crash record, not `boltState`) | 200–400 |
| Notes | 50–100 |
| **Total** | **1100–2300, about 1700** |

The upper end is above the 2,000-line stage bound, so stage 2 is reported before building. Stage 3 (`finishDefrag`'s
crash path 900–1500, the mode-generic `defrag*`/`Defrag` 500–900) is unchanged from the plan. Whole 2b-3, with step 0 as
built: about 250 + 1700 + 1900 ≈ 3850 lines (range 2750–4950).

**Step 0's checks (2026-12-19).** Full VM build green (79085 jobs). Gates: all pass except the four VM-only ones
(ufwrite, iris-premise, models-stuck, premisefix), which pass locally. tier, api, gen-init, copy-part, goose `--check`:
pass. No `sorry` or `axiom` added. `axdiff` (`19ec78b4f3d` → HEAD): no axiom text and no axiom-named `.spec` changed
(590 axioms); none mentions a changed definition (`openSeedMd`, `pendingMd`, `restartPendingMd`, `freshPendingMd`,
`runHB(At)`, `runCrashB`, `recHB`, `recSlotB`, `dataBodyB`, `bornROpenF`, `backendB`, `runPinB`, `ropenPinB`) or the new
`gqOf`/`tokQ`. **Fingerprints: none changed** (tcb: matches `etc/tcb-baseline.txt`, 310 axioms; no CHANGED/NEW/GONE),
so nothing to re-record.

### Stage 2's design point: what the crash swap entry holds for `Close` (2026-12-19; RECORD, before building)

Approved by coordinator-E (#92, 2026-12-19) at 1,100–2,300 lines (stop and report past ~2,500), the design first.

**The point.** Plain `swap_enter_inv` takes `ownDBN db γ.db nm D` (bbolt's `boltState` and `dbRestS`) and moves the
plain commit invariant from `dbHalfAt` to its swap case. In crash mode the database's durable state is bbolt's crash
record `dbCrashKeep γ.db i Dl Dc` inside the commit invariant's live case. `finishDefrag` must close that database
with bbolt's crash-mode `Close` at `.inv`.

**The design (as crash `backend.Close` does today, `bbolt.kvGlue_DB__CloseK`).** Crash `Close` already takes
`ownDBN db γ.db nm C` from the batch lock's side (bbolt's live state and `dbRestF`). It reaches the record through the
commit invariant (`cmtInvKcH`'s stopped case, `recTok γ`) by the `.inv` atomic update on
`bbolt.boltCrashRec gd.names i Dl Dn`. The update turns the record into the closed file `fileHoldsMDurC i C` and
`recClosedAt γ C`.
- **Entering the swap** (crash `swap_enter_inv`, inside `unsafeCommit(true)`'s keep-open stop): the swapper takes, as
  in plain mode, `ownDBN`, `b.mu`'s writer quarter of `genCur`, `dfGen` and the batch lock's open flag. The commit
  invariant's crash body moves from its live case to a new **`swapping` case**:
  - the record kept: `inoCur γ.db ¼ i ∗ dbCrashKeep γ.db i Dl Dc ∗ KB Dl Dc`;
  - the swap's pins: `genCur γ.db ½ none ∗ swpTok γ.db ½ Dc`;
  - the registrations and the readers' bound as in the live case: `fkRd γ P (Dc, ∅)`, `cmtRegs γ P W Pk Dc`;
  - the mark `dmarkOk γ P Dc`;
  - `recTok γ` (the stop's token: `recTokF` is traded as the stop does), so no commit sees a live record.
- **Closing the old database during the swap**: a swap-case variant of `kvGlue_DB__CloseK`. It is the same bbolt
  `DB.Close.spec` at `.inv` (no spec changed). Its atomic update reads `boltCrashRec gd.names i Dl Dc` from the swapping
  case and leaves `inoCur ¼ i ∗ dbFileDurC i Dc ∗ KB Dl Dc` in its place (Amendment 3 (b): the old file closed and
  durable at `Dc`, the swap's pins and the registrations kept).
- **Leaving the swap** (crash `swap_back_own`, an aborted defragmentation, and `swap_advance`, the rename's commit and
  the reopen; stage 3 uses them):
  - `swap_back_own`: before `Close`, back to the live case.
  - `swap_advance`: at the rename's commit point, with the caller's hook (stage 3), the four quarters exchanged by
    `inoHold_swap` from the closed `i` to the renamed temporary file `i1`, which the synced temporary database holds at
    `Dc`.
  - After the reopen, bbolt's crash-mode `Open` gives the new record at `i1`, and the case returns to live.
- **A crash during the swap**: the crashed side's handler (`token γt`) takes the swapping case's content. That is the
  record at `i` (before `Close`) or the durable file at `i` (after it), both with `KB Dl Dc`, as the stopped cases give
  today. So `bkKc_crash`/`cmtKc_take*` gain one arm each, read like the stopped arms.

**Spec impact.** No proved spec is weakened. `cmtBodyK`/`cmtBodyLast` gain a disjunct (proof definitions inside
`isBackend`'s commit invariant, so fingerprints move: reported to coordinator-E before the landing, no `--update`).
`bbolt.DB.Close.spec`'s `.inv` mode is used as is. A finding that contradicts this stops the stage and is reported.

### Stage 2 as built (2026-12-19; amendments 1 and 2 in the ledger)

Built on `defrag-crash3/2026-12-19` in three commits (`86d345a88eb` steps 1–2, `eee6935e115` (A), `60ef7cb9dcb` (B),
(C)); +1233/−376 lines of proof against `96fc307023d` (under the 2,500 bound; estimate 1100–2300).

- **Steps 1–2 (amendment 1).** The swapping case `cmtSwapL`/`cmtSwapK` in `cmtBodyK`/`cmtBodyLast` (live ∨ swapping ∨
  stopped); the record kept without its share of `genCur` (`dbSwapRec`); the generation pinned by the swap's data,
  retyped (`swpGen`, `ghostVar_retype`); every destructuring handles the case.
- **(A) The mark in crash mode.** The live case holds `dmarkOk γ P Dc` (after `recTokF γ`), the stopped case
  `dmarkStop γ ∨ crashed` (after `bStopped γ`: `cmtKc_untake` puts a crashed-side take back without the halves).
  `dpdHalf` has no mode disjunct (`dpdPlain`/`dpdCrash` deleted); the commit glue's `md.tagOf.isNone` branches are gone;
  crash `cmtK_commitAU`/`cmtK_stopAU` step the mark as the plain commit point does. A safe-range delete opens the crash
  invariant, so `dpdHalf_del`/`fkHalf_dl`/`batchGhost_step_dl` are crash-token updates and `UnsafeDelete` takes the token
  (`wp_ncfupd`). The fresh halves are in `cmtFresh` (both modes).
- **(B) The crash swap laws** (`SwapLawsK.lean`, new, defs tier): `swap_enter_invK` (the record's committed data agreed
  with the batch lock's by bbolt's halves; `genCur_set3` to `none`; `swpGen (D, gd, false)`; `recTokF` halved),
  `swap_back_ownK` (before `Close`), `swap_closeK` (the swapping-case variant of `kvGlue_DB__CloseK`: bbolt's
  `DB.Close.spec` at `.inv true`, unchanged; the update takes the record from the case and leaves the old file durable
  at `D`, `swpGen` to `(D, gd, true)`), `swap_renameK` (the rename's step of `swap_advance`: `inoHold_swap`'s four
  quarters to the renamed file `i1`, the case's file `i` swapped for `dbFileDurC i1 D`). Amendment 2: `swpGen` carries
  the closed bit, which tells `swap_back_ownK` (record) from `swap_renameK` (file).
- **(C) The keep-open stop's crash entry.** `kpOut` needed no change (in crash mode the keep-open stop is an ordinary
  commit and leaves `ownDBN`); `swap_enter_invM` enters the swap in either mode (`swpHeld` the mode's part).
- **Not built (stage 3).** The reopen's step of `swap_advance` (the case back to live with crash `Open`'s new record at
  `i1`): it needs `Open`'s record handoff at its commit point (`recInv`'s pattern), part of `finishDefrag`'s crash path.
  No stage 3 caller exists yet for `swap_back_ownK`, `swap_closeK`, `swap_renameK`, `swap_enter_invM`.

### Stage 3 estimate (2026-12-19, before building; not started; branch `defrag-crash4/2026-12-19`, off `94b18981d9a`)

Read before building: `backend__finishDefrag.lean` (521), `backend__defragBlocking.lean` (647),
`backend__defragNonBlocking.lean` (788), `SwapLawsK.lean`, `DefragMark.lean`, `RenStep.lean`, bbolt's `Open.spec` at
`.inv` (`ApiOpen.lean`), `newFileM`/`newOutM` (`InvNew.lean`), `BeginGlue.lean`.

**Findings that the plan's stage 3 estimate (1400–2400) did not price.**
1. **The mark's laws are plain only.** `defragBlocking`/`defragNonBlocking` call `dmark_armObs`, `dmark_begin`,
   `dmark_clear` (3 sites), `dmark_swapFacts`, all over the plain `cmtInv` (`DefragMark.lean`; `dmark_armObs` also
   takes `bModeTag γ none`). Stage 2 (A) put the mark into the crash commit invariant but did not give these laws crash
   forms. `dmark_begin`'s crash form is a read `Begin` through bbolt's crash record (the `_putSame` trick of
   `beginGlue_DBBeginK`, ~170 lines there). Mode-generic forms: 400–600 lines.
2. **The reopen needs the caller's share of the claim on `db`.** In crash mode the opener's claim on the name lives in
   the caller's crash invariant (`newFileM`: the update puts it back at `Open`'s commit; `newOutM` gives code only
   `nameDirF` and `inoCur ¼`), so the backend holds the path claim at `½` (`bPathQ γ.db path ½ J`, `inoCur ¼`). Crash
   `Open` (`OpenHold.inv Nb (some ½) ½ Q`) needs the other `½` inside its update. So the crash spec's hook has two
   parts: the rename's `renStep` (at `s2 = some ½`) and an open step, an `osAUnc` over the caller's `½` of `db`'s claim
   that gives it back as `Open`'s outcome left it (`crOut`). Packaged as one hook predicate; no spec weakened.
3. **The old file stays crash-reachable until the directory sync.** After the rename's commit and before
   `syncParentDir`, a crash may find `db` naming either file (both durable at `Dc`). `swap_renameK` gives the swapper
   the old file (`dbFileDurC i Dc`); it goes to the caller through the rename hook's moved-file predicate (`F`), which
   also carries code's half of the exchange (`swap_renameK` at the hook's mask: the caller supplies `inoHold`, gets it
   back at the renamed file).
4. **The reopened record exists before the new generation.** `Open`'s commit point is inside `Open`, before the new
   `*DB` is returned, so the new generation (a `Gen` names its pointer) cannot be the live case's yet. The record goes
   into `cmtSwapL`'s first disjunct at a generation carrying the new bbolt names (`dbSwapRec` reads only `gd.names`;
   `swpGen` back to `false`); after `Open` returns, `swap_liveK` allocates the generation and moves the case to live
   (`dbCrashKeep_join`, `recTok_join`, `swpGen` retyped to `swpTok`, `KB` synced by `kbSyncI`). No definition changes.

**Estimate.**

| Part | Lines |
|---|---|
| The hook (rename + open step) and its laws: the moved file with code's exchange, the old file to the caller, the open step composed with the commit invariant into `Open`'s `osAUnc` | 250–400 |
| Swap laws: `swap_renameK` at a mask, `swap_reopenK` (`Open`'s commit: the record into the case), `swap_liveK` (after `Open`: the new generation, back to live, `ownDBN` rebuilt), `swap_back_ownM` (either mode) | 430–670 |
| `finishDefrag`: the mode-generic spec, and the proof with per-step mode lemmas (Close, rename, Open, advance) and the shared tail | 510–850 |
| The mark's laws in either mode (finding 1) | 400–600 |
| `defragBlocking`/`defragNonBlocking`/`defrag`/`Defrag`: specs (the plain tag dropped, the hook in crash mode) and proofs over `cmtInvMH` | 250–450 |
| Notes | 100–150 |
| **Total** | **1940–3120, about 2500** |

About 2,500 in the middle and above it at the upper end, so stage 3 is reported before building (the order's rule).
Option: split it, (3a) `finishDefrag`'s crash path and its spec (hook, swap laws: 1200–1900), then (3b) the mark's laws
and the mode-generic `defrag*`/`Defrag` (750–1200).

**Decision (coordinator-E, 2026-12-19): split; 3a first** (stop past ~2,200), the four refinements accepted.

### Stage 3a: STOPPED before building (2026-12-19): the reopen's abort returns the file in a weaker form

Nothing edited. Finding 4's "no definition changes" fails:
- bbolt's crash `Open` (`OpenHold.inv`) takes the file through `osAUnc (osNames j Nb r h ∗ openFileC h b D) …`, and
  `openFileC h b D` at a file `i` is `fileHoldsMDurCI i D = fileHoldsMDurC i D ∨ (⌜D = ∅⌝ ∗ fileInitC i)`
  (`ApiCrash.lean:436`).
- `Open` opens the update at each `os.OpenFile` attempt and aborts it (`osAUncPre`'s abort takes `α` back), so the
  update must restore its source from `fileHoldsMDurCI i1 Dc`.
- The source is the swapping case's closed arm, `swpGen … true ∗ dbFileDurC i Dc` (`cmtSwapL`), which needs
  `fileHoldsMDurC`. At `Dc = ∅` the abort may hand back `fileInitC i1`, from which `dbFileDurC i1 ∅` does not follow.
  Nothing in the case or the swap state excludes `Dc = ∅` (an empty database is a valid backend).
- The established pattern elsewhere (`KBStep`, `srvOpenAU`): the caller's slot keeps the CI form.

Options (none built):
1. `cmtSwapL`'s closed arm holds `dbFileDurCI i Dc` (`onFs (fileHoldsMDurCI i Dc)`). `cmtSwapK_crash`'s right arm
   becomes CI, and its seven consumers (`BackendKeep` ×2, `MemberBackendF0I`, `robust/DataCrash`, `m1/DataUCrash`,
   `m1/DataURestDCrash`, `InvNew.bkRecAt_crash`) either merge it into a CI-typed arm (the stopped arm's C weakens to
   it) and carry CI through `fileHoldsMDurCI_crash` into their post-crash forms, or keep a separate arm. Untrusted;
   more fingerprints move (the crash rows' post-crash forms); estimate +250–600 lines on top of 3a.
2. A pure premise `Dc ≠ ∅` on `finishDefrag`'s crash mode (then the abort's CI gives C). Untrusted, but 3b's callers
   must discharge it, and the backend layer has no fact that the committed data is non-empty: likely moves the
   problem to row 6.
3. A change to bbolt's `Open.spec` (trusted CSL spec): the `inv` holder's file predicate chosen by the caller
   (`fileHoldsMDurC` or the CI form), so that an abort returns what was lent. Needs approval; excluded by the order
   ("if `Open.spec` needs any change, stop").

Recommendation: option 1 (no trusted change; the CI form is what every other crash-mode opener's slot holds).

**Decision (coordinator-E, 2026-12-19): option 1** (the closed arm in the crash-left form; option 2 rejected: a premise
false in general pushed onto row 6). Bound for 3a with the ripple: ~2,800 lines.

### Stage 3a as built (2026-12-19; ledger "landing 2b-3 stage 3a")

Built on `defrag-crash4/2026-12-19`: +1298/−367 lines of proof and spec against `bac6b44e564` (under the 2,800 bound;
estimate 1200–1900 plus the ripple 250–600).

- **`finishDefrag.spec`, mode-generic** (`Spec/…/backend__finishDefrag.lean`): over `md` with `cmtInvMH`, `swpHeld γ md
  gd Dc ∗ boltState ½` (the swap state `swap_enter_invM` leaves), the options at the mode's sync index (`optsAtNoErrS …
  md.tagOf.isSome`), and `dfPath γ md dbp J` / `dfPathOut` (plain: `bPathQ … 1 J`, unchanged in content; crash: code's
  `bPathQ … ½ J` and the caller's hook `dfHookK`). Its proof cases on the mode: the plain branch is the 2a proof; the
  crash branch closes the old database through the swapping case (`swap_closeK`), syncs and closes the temporary one at
  `caller true` (durable), renames through the hook (code's moved file `fdMovF` carries its part of `swap_renameK`;
  `dfMoveLaw` proved in the proof), syncs the directory, reopens with bbolt's crash `Open` at `OpenHold.inv {b} (some ¼)
  (¼ + ½)` (bbolt's spec unchanged) through `swap_reopenK`, then `swap_liveK` under the crash token, and the shared tail.
- **`backend/DefragHook.lean`** (new, defs tier): the hook (`dfMoveLaw`, `dfOpenAU`, `dfOpenStep`, `dfHookK`,
  `dfPath`, `dfPathOut`, `dfOpenMask`), `dfOpts_syncs`/`_ofSyncs`, `cmtN_sub_boltAuMaskC`, `renStep_vdb`,
  `dfPlainPre`/`cmtInvMH_of_plain` (the plain callers' conversion), and the laws `reopenQ`, `swap_reopenK` (takes the
  payload's timelessness, the mode's `hKBt`), `swap_liveK`, `swap_back_ownM` (no caller until 3b).
- **The definition changes (ledger)**: `cmtSwapL`'s closed arm `dbFileDurCI` (new, `CrashLaws`, with `dbFileDurC_CI`);
  `dbSwapRec` without `boltIno` (`dbSwapRec_names`; `dbCrashKeep_join` takes the `boltIno`; `dbRestS_ino` in
  `SwapLawsK`); `swpHeld` generic over `hlc`; `swap_renameK` at a mask `E`, its files in the crash-left form;
  `swap_closeK` agrees the record's file by `inoCur` and stores the closed file in the crash-left form.
- **The crash ripple**: `cmtSwapK_crash`, `bkRecAt_crash`, `bkRecTok_crash` give the closed file as `dbFileDurCI` (the
  stopped arm's `dbFileDurC` weakened to it); their consumers carry it through `fileHoldsMDurCI_crash` (`BackendKeep` ×2
  and `MemberBackendF0I` refute or route the `init` leftover as their record arms already did).
- `defragBlocking`/`defragNonBlocking` call `finishDefrag` at `.plain` (`dfPlainPre`); `Defrag`/`defrag*` stay
  plain-only (3b).

### Stage 3b estimate (2026-12-19, before building; STOPPED at a design point; branch `defrag-crash4/2026-12-19`, at `690216f0e87`)

Read before estimating: `DefragMark.lean`, `DefragHook.lean`, `SwapLawsK.lean` (`swap_enter_invM`, `swpHeld`),
`BeginGlue.lean` (`beginGlue_DBBeginK`), `backend__defragBlocking.lean`, `backend__defragNonBlocking.lean`, the four
`defrag*` specs, `isBackendS`/`defragFldOk` (`InvBackend`), `newBackend.lean` (`kvGlue_Open`/`kvGlue_OpenC`, `wp_core*`),
`BboltOptions.lean`. Nothing edited.

**Spec shape (the approved one, as it would be built).** `defrag*`/`Defrag` quantify the mode `md` and take
`cmtInvMH γ P W Pk Pkh Pr md Hk` (persistent, at `isBackendS`'s `Pkh`/`Hk`, as `batchTx.commit.spec` takes it) and
`dfPath γ md path J` in place of `bPath γ.db path ∗ bModeTag γ none`, giving back `dfPathOut γ md path J`. The plain
instance is the old spec (from `isBackendS ∗ bModeTag γ none`, `bModeTag_agree` gives `cmtInvMH … .plain` at the same
`Pkh`/`Hk`; `bPath_bPathQ` gives `J`). The proofs use the given `md` only.

**Finding 1 (design point; not in the approved scope): crash mode has no syncing options to give `finishDefrag`.**
- `finishDefrag.spec` (3a) takes `optsAtNoErrS bo dqo o md.tagOf.isSome`: in crash mode the options of `b.bopts` must
  sync (bbolt's crash `Open`, `optsAtSyncs`).
- `defrag*` get the options only from `isBackendS`'s `defragFldOk`, which records `optsAtNoErr bo DFrac.discard o` (no
  sync bit), mode-free.
- The bit is lost in our glue, not in bbolt: `Open.spec` gives `openOpts hd opts dqo o` back unchanged, but
  `kvGlue_Open`/`kvGlue_OpenC` and `newBackend.wp_core*`'s `hOpen` post (6 sites, `newBackend.lean`) return
  `optsAt opts dq {o with initialMmapSize := x}`, which forgets `NoSync`/`NoGrowSync` (`BboltOptions.lean` ~343), and
  `optsAt_keep` keeps `optsAtNoErr`.
- Options (none built; no trusted text in any):
  - **(C) the backend records it** (recommended): `defragFldOk` holds `optsAtNoErrS bo DFrac.discard o sy ∗
    (⌜sy = true⌝ ∨ bModeTag γ none)`; `kvGlue_Open`/`OpenC` and `hOpen`'s post keep `optsAtS … u u`, `optsAt_keep`
    keeps `optsAtNoErrS … (!u)` (from `optsAtS_boltS`), and `wp_core*` take the mode's sync fact (crash ⇒
    `cfg.UnsafeNoFsync' = false`, which the crash callers have, `hu`). The `defrag*` specs then also take
    `bModeTag γ md.tagOf` (persistent; refutes the plain disjunct in crash mode). Untrusted: `isBackendS`'s content
    changes (no axiom mentions it, to be checked with `axtext`). Estimate +200–400 lines (`newBackend.lean` 4 `wp_core*`
    and their callers, `InvBackend`, `NewAlloc` 2, `BboltOptions`).
  - **(E) a crash-mode premise**: `dfPath`'s crash arm (or a `defrag*`-only predicate) adds
    `∃ bo o, bF "bopts" b ↦□ bo ∗ optsAtNoErrS bo DFrac.discard o true` (true of every crash-mode backend, since crash
    mode needs `UnsafeNoFsync` off). +40 lines now; row 6 must then get it from `newBackend`'s crash post, which needs
    (C)'s glue change anyway.

**Finding 2 (unpriced, no design question): the copy's read `Begin` during the swap in crash mode.** After the swap
entry, `defragdb`'s `Begin` (blocking) and `catchUpDefrag`'s `Begin` (non-blocking) are given bbolt's whole state
(`HBT`/`HBT2`): plain `swpHeld` holds the commit invariant's half. In crash mode bbolt's other half stays in the
swapping case's record (`dbSwapRec`), so the read update must open the commit invariant (under `notCrashed`, `ncAUd
true`) and lend a quarter of the record's half, as `beginGlue_DBBeginK` does in the live case. One mode-generic
triple `swap_readBeginM` (pre `cmtInvMH md ∗ swpHeld γ md gd D ∗ boltState gd.names ½ D ∗ levelTok`; on error the
state back under `|NC={⊤}=>`) serves both. +200–250 (about 80 of the two proofs' `HBT`s go).

**Estimate.**

| Part | Lines |
|---|---|
| The mark's laws in either mode: `dmark_armObs` (crash form under `batchSyncObs`'s `notCrashed`, `dbCrashKeep_take`/`_putSame` for the data), `dmark_begin` (crash `Begin` through the record, error post under `|NC=>`), `dmark_clear` (live, swapping and stopped arms, `crashed` refuted), `dmark_swapFacts` (over `swpHeld`, `swpGen` agreement), mode wrappers | 450–600 |
| `swap_readBeginM` (finding 2) | 200–250 |
| `defragBlocking`/`defragNonBlocking`: `md` from the pre, `swap_enter_invM`/`swap_back_ownM` (NC elimination), `finishDefrag` at `md`, `dfPath` split for `db_name_ne` (generalized to a fraction) and the error paths | 200–300 |
| Specs (4), `defrag`/`Defrag` proofs, `DefragHook` helpers (`dfPath_name`, `dfPath_drop`) | 80–120 |
| Notes, ledger | 120–150 |
| **Subtotal without the options** | **1050–1420** |
| Finding 1, option (C) | 200–400 |
| **Total with (C)** | **1250–1820, about 1500** |

At or above the ~1,500 rule with (C), and (C) widens the scope to `newBackend` and `isBackendS`; so 3b is reported
before building. Awaiting coordinator-E: (C) or (E), and the bound.

### Stage 3b as built (2026-12-19; ledger "landing 2b-3 stage 3b")

Ordered by coordinator-E (option (C) of finding 1; bound ~1,900 lines). Built on `defrag-crash4/2026-12-19` over 3a
(`690216f0e87`), +865/−253 lines of proof and spec (under the 1,900 bound; estimate 1250–1820 with (C), less finding
2's law). **`Defrag` is proved in both modes**: `Defrag`, `defrag`, `defragBlocking`, `defragNonBlocking` are
mode-generic and linked; the plain instance of each is its old spec.

- **The specs** (`Spec/…/backend__{Defrag,defrag,defragBlocking,defragNonBlocking}.lean`): the backend's mode `md`, its
  commit invariant `cmtInvMH γ P W Pk Pkh Pr md Hk` (at `isBackendS`'s `Pkh`/`Hk`) and tag `bModeTag γ md.tagOf`, and the
  path claim by the mode `dfPathC γ md path J` (plain `bPathQ γ.db path 1 J`; crash code's half and the caller's hook
  `dfHookK` under `onFs`: the specs take no file-extension instances; `dfPathC_eq` makes it `dfPath` once they are in
  scope), given back as `dfPathOut γ md path J`. The interim premise `bModeTag γ none` is gone.
- **Finding 1, option (C): the backend records its options' sync bit.** `optsAtSy` (`BboltOptions`): the Open glue
  (`kvGlue_Open`/`OpenC`/`OpenP`) and `newBackend.wp_core*`'s `hOpen` post keep it at `!cfg.UnsafeNoFsync'`;
  `optsAtSy_keep` (in place of `optsAt_keep`) persists it as bbolt's `optsAtNoErrS`; `wp_core`, `wp_coreGH`, `wp_coreG`
  take `hsy : ∀ i0, (md.at i0).tagOf.isSome → cfg.UnsafeNoFsync' = false`. Where each caller gets it: `wp_proofIn` and
  `wp_proofInGH`, plain arm: vacuous (`tagOf = none`, `simp`); crash arm: `hu`, from `newFileM`'s crash arm (the same
  fact both pass to `kvGlue_OpenC`); `wp_coreG` passes its own `hsy` to `wp_coreGH`; `wp_proofInG` goes through
  `wp_proofInGH`. `defragFldPre b sy` / `defragFldOk γ b` (`InvBackend`) hold `optsAtNoErrS … sy` and
  `⌜sy = true⌝ ∨ bModeTag γ none` (`bModeTag` moved above them); `defragFldOk_intro` takes the tag (`NewAlloc`, at
  `md.tagOf.isSome`); `defragFld_opts` (`DefragHook`) gives `finishDefrag`'s `optsAtNoErrS … md.tagOf.isSome`. A new
  positive conjunct of `isBackendS`, produced by the proved `New` only.
- **Finding 2 needed no new law.** During the swap the swapper holds its own half of bbolt's state in either mode
  (`swap_enter_invM`'s `boltState gd.names ½ D`), and bbolt's read `Begin` at `nc = false` takes any fraction: the
  copy's (`defragdb`'s) and the catch-up's `Begin` are lent that half, opening no invariant. `swap_readBeginM` was not
  written (−200–250 lines against the estimate).
- **The mark's laws in either mode** (`backend/DefragMarkK.lean`, new): `dmark_clearM`, `dmark_swapFactsM`,
  `dmark_armObsM` (crash: the live case's data agreed with the batch lock's through the record's half at its version,
  `dbCrashKeep_take`/`_putSame`), `dmark_beginM` (crash: bbolt's crash-aware read update through the live case's record,
  as `beginGlue_DBBeginK`); the error give-backs under `|NC={⊤}=>`.
- **The proofs**: `defragBlocking`/`defragNonBlocking` use the given `md` (no longer `isBackendS`'s), `swap_enter_invM`,
  `swap_back_ownM`, `dmark_*M`, `finishDefrag` at `md`, each crash-token step under `wp_ncfupd`; `db_name_ne` and
  `nb_names_excl` at any fraction of the path claim. `dfPlainPre`/`cmtInvMH_of_plain` deleted (no caller).
- **No crash or m1 file is touched**: the definitions changed are the backend's (`defragFldPre`, `defragFldOk`) and
  new ones; the Link's callee lists are unchanged (`etc/gen-link.py --backend` moves `wp_defragBlocking` into the
  `HasLC.hasLC` section: its proof is now at `HasLC.hasLC`, as `defragNonBlocking`'s was).
- **Remaining: row 6**, the server's `Defragment`, over these specs. It supplies `isBackendS`, the mode's
  `cmtInvMH … md` and `bModeTag γ md.tagOf` (from its opener), `bOpen`, three `wbTok`, `levelTok 0`, `rdTok`,
  `defragKeysOk`, `dfPathC γ md path J` (plain the whole claim; crash code's half and the hook `dfHookK`: the rename's
  update over its crash promise on `db`, and the open step lending its half of the claim to bbolt's crash `Open`),
  `bFile`, `dfgDir` (the list in "Landing 2a-bis, fourth session" with `bPath ∗ bModeTag γ none` replaced).

## Row 6 design (server `Defragment`), for approval (2026-12-19; branch `defrag-row6/2026-12-19`, off `defrag-crash5/2026-12-19`)

Design only: nothing in `Spec/` or `Proof/` is edited. Ledger: 2026-12-19, "row 6: the server's `Defragment`"
(proposed, not built). Scope (coordinator-E, through the job lead, 2026-12-19): codex-1 owns two areas. The first is
sealing the inode/generation detail behind the member-disk interface. The second is the corruption checker and its
monitors. This design names the member-disk pieces `Defragment` needs (§6.6) and does not design that interface. It
lists the points it shares with the checker under "Interface to agree with codex-1" (§6.9).

### 6.0 Findings that shape the design

1. **Two `Defragment` RPCs can run at once, and only the backend serializes them.**
   - `EtcdServer.Defragment` holds `bemu.RLock` (`server.go:997`), and any number of readers may hold it.
     `maintenanceServer.Defragment` takes no lock.
   - The two calls are serialized only by `b.defragMu.Lock()`, the first statement of `backend.defrag`
     (`backend.go:504`).
   - `Defrag.spec` (3b) asks its caller up front for two pieces only one thread can hold: the path claim `dfPathC`
     (plain mode: the whole claim) and the free temporary names `dfgDir` (`tmpNames j [] 1 h`).
   - So no proof of `EtcdServer.Defragment` can meet `Defrag.spec` as it is. A proof cannot wait on a ghost
     invariant the way Go waits on a lock.
   - **The two pieces must reach the backend after `defragMu.Lock`.** §6.1 changes the spec of `defrag`/`Defrag` so
     the caller lends them through a hook, keyed by a token that `defragMu` guards. The spec is untrusted (proved).
2. **`rdTok` and `levelTok 0` cannot both come from one gRPC thread.**
   - The backend's `rdPool` is a level-0 thread pool (`RdPool.lean:127`): borrowing an `rdTok` uses the thread's
     level-0 token.
   - `defragNonBlocking` also needs `levelTok 0` for the bulk copy's bbolt read `Begin` (gap 7).
   - It needs the `rdTok` only for the `b.mu` read slot around `odb := b.db` (gap 10, `backend.go:720`), and that read
     happens *before* the bulk copy's `Begin`.
   - So `defragNonBlocking`/`defrag`/`Defrag` should take `rdPool` (persistent) in place of `rdTok`. They borrow the
     slot with the level-0 token, read-lock `b.mu`, read `b.db`, unlock, and give the slot back before the `Begin`.
     The level-0 token is then free.
   - Untrusted. About 40–80 lines in `backend__defragNonBlocking.lean` (`rdTok` is unfolded at line 312 and rebuilt at
     415/647/807).
3. **Today the code's share of the path claim belongs to the apply thread alone.**
   - It sits in the snapshot resource `srvSnapResM` (plain: `bPath`; crash: `bPathQ … srvRowShare J`, `InvBoot.lean`'s
     `Hpath`), which `applySnapshot` hands to `OpenSnapshotBackend`.
   - `applyAll`'s live take (`SrvStore.take.law`) also borrows it, *outside* `bemu`: the take runs in `applyAll`, and
     `applySnapshot` only then calls `bemu.Lock()`.
   - A concurrent `Defragment` holds `bemu.RLock`, which delays `applySnapshot`'s `Lock` in Go but not the take.
     Its rename onto `db` can therefore run between the take and the `Lock`.
   - The ticket in flight is `S.Tkn i0 J j D`, and it names the old inode `i0`. That ticket is part of the member-disk
     interface, which codex-1's sealing hides (§6.6, item M5).
4. **Today the cross-machine served theorem does not reach the Maintenance RPCs** (§6.7). `etcdSvc` has no
   Maintenance entry: no client spec can deposit such a call, and `Serve_dist` claims nothing about one.

### 6.1 The backend side: the lend after `defragMu.Lock` (untrusted; proved specs and `isBackend`'s meaning)

- **The key.**
  - `BNames` gains `dfk : GName`, and `dfKey γ := token γ.dfk`.
  - `defragMuOk`'s mutex guards `defragRes γ P b ∗ dfKey γ` (today `defragRes γ P b`).
  - The proved `New` allocates the token (`NewAlloc`, beside `dmark`).
- **The lend.**
  ```lean
  /-- The caller's lend of the defragmentation's exclusive pieces, at the backend's key: given the key and the
  caller's resource `L`, the path claim by the mode and the temporary names, and the way back. -/
  def dfLend (γ : BNames) (md : BMode hlc GF) (path : GoString) (L : IProp GF) : IProp GF :=
    iprop(□ (dfKey γ -∗ L ={⊤}=∗ dfKey γ ∗ ∃ (J j : Ino) (h : NamesH),
      dfPathC γ md path J ∗ dfgDir path j h ∗
      (dfKey γ -∗ dfPathOut γ md path J -∗ (∃ h', dfgDir path j h') ={⊤}=∗ dfKey γ ∗ L)))
  ```
- **`Defrag.spec`, old** (as built in 3b): the text in `Spec/…/backend__Defrag.lean`, with the pre
  `… ∗ levelTok 0 ∗ rdTok γ P b ∗ defragKeysOk γ P ∗ dfPathC γ md path J ∗ bFile γ path ∗ dfgDir path j h` and the
  post `bOpen γ qo ∗ levelTok 0 ∗ rdTok γ P b ∗ dfPathOut γ md path J ∗ ∃ h', dfgDir path j h'`.
- **`Defrag.spec`, new** (`defrag.spec` the same):
  ```lean
  abbrev backend.backend.Defrag.spec : Prop :=
    ∀ [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
      (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF)
      (Hk : Data → IProp GF) (md : BMode hlc GF) (b : Loc) (qo : Qp) (path : GoString) (L : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bModeTag γ md.tagOf ∗
        bOpen γ qo ∗ wbTok γ ∗ wbTok γ ∗ wbTok γ ∗ levelTok 0 ∗ rdPool γ P b ∗ defragKeysOk γ P ∗
        bFile γ path ∗ dfLend γ md path L ∗ L }}
      (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Defrag")) (Val #()))
    {{ (err : GoInterface), RET #err; bOpen γ qo ∗ levelTok 0 ∗ L }}
  ```
  `defrag`'s proof applies the lend after `defragMu.Lock` (key in hand) and returns before the deferred `Unlock`.
  `defragBlocking.spec` is unchanged. `defragNonBlocking.spec` changes only `rdTok` → `rdPool` (finding 2).
- **Plain instance.** A caller that holds the pieces outright (a test, or the bootstrap defragmentation at
  `bootstrap.go:399`, if it is ever proved) takes `L := dfPathC γ md path J ∗ dfgDir path j h` and the trivial lend: it
  gives `L` and takes it back. The key is not needed for that, but stays in the hook's type.
- **Polarity.** `isBackend*` reaches `defragMuOk`. The bootstrap axioms' posts and `Serve_dist`/`leaseTimeToLive.implOk`
  (through `isServerReadM`'s `grantBackend`) hold `isBackend` positively.
  - The new conjunct claims that `defragMu`'s resource also holds `dfKey γ`.
  - **Producer:** the proved `New`, the only allocator of `BNames`. As for B4 (b), the axioms' backends come from
    `storage.OpenBackend`/`RecoverSnapshotBackend` → `New`.
  - `bNames_countable` changes as a type only (a field more). No axiom text changes.

### 6.2 The server's lend cell (untrusted; the server's invariants)

A new persistent fact of the server, kept in `isServerReadM` (or `srvRunPool`'s neighbour `srvVerPool`; the choice is
made where `EtcdServer.Defragment`'s run gets its facts, §6.7):

```lean
/-- The namespace of the server's defragmentation cell. -/
def srvDfN : Namespace := nroot .@ "srvDefrag"

/-- **What the server knows of its current backend for a defragmentation** (persistent): the backend at its held
resources, mode, commit invariant and tag; the safe-range keys' facts; the backend's file. -/
def srvBeDf (d : mvcc.KBReal) (path : GoString) : IProp GF :=
  iprop(∃ (gx : GName) (Pk Pkh Sv : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
      (Hk : backend.Data → IProp GF) (md : backend.BMode HasLC.hasLC GF),
    backend.isBackendS d.γB d.P (mvccW gx) Pk Pkh Sv d.be Pr Hk ∗
    backend.cmtInvMH d.γB d.P (mvccW gx) Pk Pkh Pr md Hk ∗ backend.bModeTag d.γB md.tagOf ∗
    backend.defragKeysOk d.γB d.P ∗ backend.bFile d.γB path ∗ □ srvDfMode d md)

/-- **The server's defragmentation cell** (persistent): for the current backend `d` (a quarter of `γbe`), its
defragmentation facts, and either the pieces a defragmentation borrows (available), or the backend's key with the
lending reader's share of `γbe` (lent), or the server closed (`Cleanup` took the pieces; the live flag at `true`). -/
def srvDfCell (s : Loc) (E : apply.AEnv GF) (path : GoString) : IProp GF :=
  inv srvDfN iprop(∃ d : mvcc.KBReal, dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗ srvBeDf d path ∗
    ((∃ (md : backend.BMode HasLC.hasLC GF) (J j : Fs.Ino) (h : Fs.NamesH), ⌜srvDfModeIs d md⌝ ∗
        backend.dfPathC d.γB md path J ∗ backend.dfgDir path j h) ∨
     (backend.dfKey d.γB ∗ ∃ q : Qp, dghostVar E.γbe (DFrac.own q) (bkKey d)) ∨
     dghostVar E.γlv DFrac.discard true))
```

(`srvDfMode`/`srvDfModeIs` pin the available pieces' mode to `srvBeDf`'s: one mode per backend, what the opener
chose. The exact form is a proof choice.)

- **The quarter of `γbe`.** Today `γbe` is held as: half in `bemuP`, a quarter in `srvBeOwn` (the apply thread), a
  quarter in `srvWTPool`. The cell needs a share to agree on `d`. **Proposed:** `bemuP q` holds `γbe` at `q/4` (today
  `q/2`), and the cell the other quarter. `bemuP 1` then holds ¼, and `applySnapshot`'s swap gathers ¼ + ¼ + ¼ + ¼.
  - *Alternative* (no re-split): a fresh name `E.γdf` for the cell, with halves in `bemuP` and the cell.
  - The alternative adds a field to `apply.AEnv`, a type every server axiom quantifies over, and a ghost variable
    that only mirrors `γbe`. Not recommended.
- **Exclusion.**
  - *Lender against lender.* Lending puts `dfKey d.γB` into the cell. A lender holds the key from `defragMu`, so it
    refutes the lent case: two `token`s.
  - *Lender against the writer.* The lent case holds part `q` of the lender's `bemuP` quarter. The writer
    (`applySnapshot`'s swap, `Cleanup`) holds `bemuP 1`, and with the apply thread's, the pool's and the cell's
    quarters that is already all of `γbe`, so it refutes the lent case by adding the deposit (more than 1).
  - *Closed.* A lender holds a share of the live flag at `false` (`srvVerPool`'s), so it refutes the closed case.
- **The lend `EtcdServer.Defragment` passes to `Defrag`.** `L := dghostVar E.γbe (own (rfrac/4)) (bkKey d)`, the
  reader's quarter of `γbe`, taken out of `bemuP rfrac` after `RLock` and put back before `RUnlock`.
  `dfLend d.γB md path L` is proved once (`srvDfCell_lend`, about 80 lines):
  - open the cell;
  - agree its `d` with the reader's `d` (`dghostVar` agreement), and refute the lent and closed cases;
  - take the pieces out, put the key and `L` in;
  - on the way back, find the lent case (the key refutes the available case; the live flag the closed one), take the
    key and `L` out, and put the returned pieces in.

### 6.3 Where each of `Defrag`'s preconditions comes from

| `Defrag` needs | `EtcdServer.Defragment` gets it from |
|---|---|
| `isBackendS`, `cmtInvMH … md`, `bModeTag γ md.tagOf`, `bFile`, `defragKeysOk` | the cell's `srvBeDf d path` (persistent, read on opening), at the `d` that `bemuP`'s quarter agrees on |
| `bOpen γ qo` | `bemuP rfrac`'s open share `bOpen d.γB (QpMul rfrac rdOpen)`; the closed case refuted by `srvVerPool`'s live-flag share |
| 3 `wbTok` | `srvWTPool E γp` (persistent; `γp` named in the server's facts), three takes (`srvWTPool_take_extra_d`, each `⧗ 1 ∗ £ 1` from a Go step of `Defragment`), agreeing `d` through the reader's share of `γbe`: the storage-version monitor's precedent. Spent (3b, gap 2); bounded by `receiptBound`, as the apply thread's takes are |
| `levelTok 0` | the gRPC run's thread token: level 0 is free (the run pools are at levels 1–3, `srvLevels`) |
| `rdPool` (in place of `rdTok`, finding 2) | `srvBeRO d`'s `rdPool` (persistent, in `bemuP`) |
| `dfPathC γ md path J`, `dfgDir path j h` | the cell, through `dfLend` (§6.2) |
| `L` | the reader's quarter of `γbe` |

The fresh `db.tmp.*` names (`dfgDir`'s `tmpNames j [] 1 h`) come out of the snapshot directory's names claim:
- the `.except [db]` claim in `srvRestartDirs`/`dataHalfK` (`InvBoot.lean`), which boot and `snapDirOwn` hold;
- `bootstrapSnapshot`'s cleaner (`bootstrap.go:261-263`, `RemoveMatchFile` of `db.tmp*` lowercased) removes every leftover `db.tmp.*` at start (`Snapshotter.cleanupSnapdir` does not exist at the pin), so the names are free when serving
  starts;
- in plain mode `NewServer`'s proof carves them out once and puts them in the cell;
- in crash mode the rows hold the other half of the snapshot directory's claim (§6.6, M3).

`defragKeysOk d.γB d.P` comes from:
- the pure part, `KBReal.P_defragKeys` (B4 (c): `SB n = decide (n = keyName)`, `KV = mvcc.bucketKeyOk`, 17–18 bytes);
- `fkVR γ g` with `g.1.1 = true`: mvcc's restore at the open (`fkWInit_of_wf`), kept by the store (`fkVM`/`fkVD`). It
  needs a law of mvcc's API, `isMvcc_defragKeys` (a new law in `mvcc/Api.lean`; the store's facts stay sealed).

It is put in `srvBeDf` where the backend is installed: `NewServer`'s proofs (from bootstrap's backend) and
`applySnapshot` (from `Restore`'s).

### 6.4 The writers: `applySnapshot` and `Cleanup` (untrusted; their proofs, not their specs' text)

- **`applySnapshot`** (plain `SnapApplyWalk`, crash `SnapApplyWalkCrash`), after `bemu.Lock()`:
  - opens the cell, refutes the lent case (by `bemuP 1`) and the closed case (by the apply thread's half of `γlv`), and
    takes the old backend's pieces;
  - passes the path claim to `OpenSnapshotBackend` where it goes today (`srvSnapResM`'s), and gets the new backend's
    back from its post;
  - after the swap of `γbe`, closes the cell at the new backend: `srvBeDf newbe` (`OpenSnapshotBackend`'s post and
    `Restore`'s keys), the new path claim, and the same temporary names;
  - before `Unlock`, so no reader sees the old backend.

  The snapshot resource's text changes: the path claim leaves `srvSnapResM` for the cell. The proved
  `applySnapshot.spec*` is untrusted; its text changes only in that resource.
- **`Cleanup`**, under `bemu.Lock()`: takes the pieces (lent refuted by `bemuP 1`, closed by the flag at `false`) for
  `backend.Close`'s `bPath` join, flips the live flag (as today) and leaves the closed case.
- **`NewServer*`** (plain, crash, lent variants): allocate the cell with the boot backend's pieces (the path claim
  from bootstrap's `Hpath`, today put in `srvSnapResM`) and `srvBeDf` from the bootstrap post. The cell's quarter of
  `γbe` comes from re-splitting `bemuP`'s half at `bemu`'s `init_RWMutex`.

### 6.5 The spec text

**`EtcdServer.Defragment`** (new; `server.go:988`; to translate: add `"EtcdServer.Defragment"` to
`Code/…/etcdserver.toml`):

```lean
/-- `s.Defragment()`: `bemu.RLock()`, `s.be.Defrag()`, `RUnlock`. A reader of `bemu` at the current backend's
names with a share of the live flag at `false`, a level-0 token, the server's defragmentation cell and write budget;
all given back; any error. -/
abbrev EtcdServer.Defragment.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (path : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false ∗ levelTok 0 ∗
      srvDfCell s E path ∗ srvWTPool E γp }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Defragment")) (Val #()))
  {{ (err : GoInterface), RET #err;
      srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false ∗ levelTok 0 }}
```

No post claim: the response is empty, and `Defrag`'s frame (views unchanged) is internal to the backend's invariants.

**`v3rpc.maintenanceServer.Defragment`** (new; `maintenance.go:119`; to translate: `"maintenanceServer.Defragment"`,
`"healthNotifier.defragStarted"`, `"healthNotifier.defragFinished"`, `"healthNotifier.stopServe"`). Its triple is
the shape `authMaintenanceServer.Defragment.spec`'s `guardedOk2` asks for, at the run's resource `E.RD`:

```lean
abbrev v3rpc.maintenanceServer.Defragment.spec : Prop :=
  ∀ (ms s : Loc) (E : apply.AEnv GF) (ctx : GoInterfaceOk) (r : Loc) (γp : WTNames) (path : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.msIs ms s E ∗ srvDfCell s E path ∗ srvWTPool E γp ∗
      srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false ∗ levelTok 0 }}
    (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Defragment"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false ∗ levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ ∃ h, defragRespIs resp h) }}
```

- `v3rpc.msIs ms s E` (new, persistent) holds the inner server's fields from `NewMaintenanceServer`: `ms.defrag` the
  server as `Defragmenter`, `ms.lg`, `ms.hdr` (`newHeader(s)`'s, for `hdr.fill`), and
  `ms.healthNotifier` (`newHealthNotifier`'s: the health server with `grpcHealthSrv`, its `stopGRPCServiceOnDefrag`
  flag).
- `NewMaintenanceServer.spec`'s post gains it (proved; untrusted).
- The health notifier's `stopServe`/`startServe` are `SetServingStatus` on the health server; the `startServe`
  spec exists.
- The pre's run resources (`srvBemuReaderAt … ∗ live share ∗ levelTok 0`) are what the run borrows from `srvVerPool`
  (level 3), plus level 0 of its token. §6.7 bundles them as the `E.RD`-style resource of the Maintenance rows.

**Changed definitions** (old → new; all untrusted proof definitions, reached by axioms as §6.8 lists):
- `bemuP s γbe γlv q`: `dghostVar γbe (DFrac.own q.half) (bkKey d)` → `dghostVar γbe (DFrac.own q.half.half) (bkKey d)`.
- `backend.defragMuOk γ P b`: `sync.isMutex γm (bF go!"defragMu" b) (defragRes γ P b)` →
  `sync.isMutex γm (bF go!"defragMu" b) iprop(defragRes γ P b ∗ dfKey γ)`.
- `backend.BNames`: `+ dfk : GName`.
- `srvSnapResM`/the boot handoff: the path claim leaves the apply thread's snapshot resource for `srvDfCell`.
- `isServerReadM` (or the run's facts): `+ srvDfCell s E path ∗ srvWTPool E γp` (both persistent).

### 6.6 Crash mode: the member-disk pieces (to come through codex-1's sealed interface; not designed here)

`dfPathC`'s crash arm is code's half of the claim (`bPathQ γ.db path ½ J`) and the caller's hook `dfHookK γ i0 gq path
J`. Code's half goes in the cell as in plain mode. The hook, and the rest below, belong to the member's data store
(the m1 rows). Row 6 needs these pieces from the sealed member-disk interface, stated over the server's current
backend:

- **M1. The rename hook.** `dfHookK`'s first part: for any temporary name, the rows' `renStep` at `s2 = some ½`. It
  needs the rows' half `osNames J (.only [db]) ½ h` of the name `db` and their exchange token `token gq` (with the
  parked `inoPark`: the "inode quarter", `inoHold γ.db i0 gq i`). At the rename's commit both go to the renamed file
  `i1` (`dfMoveLaw`). The rows' crash promise then accepts `db` naming either file until the directory sync: both hold
  `Dc` durably, the old one in the crash-left form `dbFileDurCI` (3a).
- **M2. The open step.** `dfHookK`'s second part, `dfOpenStep`: the rows' half of `db`'s claim lent to bbolt's crash
  `Open` and given back unchanged.
- **M3. The temporary names in crash mode.** The rows' half of the snapshot directory's `db.tmp.*` names (code's half
  is in the cell). The rows' crash image must also accept a leftover `db.tmp.*` file: the next start's
  `bootstrapSnapshot`'s cleaner (`bootstrap.go:261-263`) removes it (phase 0's `TestDefragCrash`).
- **M4. Persistence or lending.** M1–M3 must be available to a `bemu` reader that is not the apply thread. Either the
  interface gives them persistently (a `□` law over the rows' invariant, as `SrvStore.install.law` gives
  `applySnapshot`'s `renStep`), or they go into the cell beside code's half. The cell's available case then takes
  them and the writers hand them over as they do the path claim.
- **M5. The live take.** `SrvStore.take.law` must not hold code's path share outside `bemu`'s write side. Today it
  borrows `bPathQ … srvRowShare J` to pin `J`; `J` could be a persistent fact. The ticket in flight (`Tkn i0 J j D`)
  must also stay valid if a concurrent `Defragment` renames `db` before `applySnapshot`'s `Lock`. That follows if the
  sealed ticket does not name the inode, or if the take moves under the write lock. This is the one place where Go's
  `bemu` does not order a defrag against the snapshot path, because the take is a ghost step taken early.

Until M1–M5 exist, row 6 is plain mode only (§6.10, stage 6b), and the crash cell is built at 6d.

### 6.7 The Maintenance dispatch, today and for the `Maint` workload

**Today.**
- In process:
  - `v3rpc.Server` registers the seven Maintenance methods and `Snapshot` on the `*authMaintenanceServer`
    (`v3rpc.maintRegs`/`maintSReg`, `InvGrpcStart.lean:468`, inside `serverRegsOk`).
  - `clientPortTable_ok` (`v3rpc/Results.lean:2172`) proves each row's specs. The Defragment row is
    `authMaintenanceServer.wp_isPermitted` and `wp_Defragment`.
  - `authMaintenanceServer.Defragment.spec` is the admin guard, then the inner `maintenanceServer.Defragment` taken as
    a `guardedOk2` contract. The inner method is names-only (`v3rpc.toml:80`), and no proof supplies the contract.
- Across machines:
  - `etcdSvc Γ mid` (`S2Interim.lean:470`) has no Maintenance entry, so `etcdAddrAt`'s protocol lets no client deposit
    a Maintenance call. `Serve_dist` therefore claims nothing about one.
  - The in-process `etcdstart.Serve` proof's run contracts (`grpcRunOkMd`) are needed only for flagged entries.
- So nothing reaches `Defragment` today.

**What the `Maint` workload (plan phase 3, row 9) needs.**
1. **Run contracts** for the Maintenance handlers in process:
   - `guardedOk2 (adminRes …) Pin E.RD … go!"Defragment"`, from `maintenanceServer.Defragment.wp_proof` (§6.5);
   - the run's resource: a `srvVerPool` slot (level 3: `srvBemuReaderAt` and the live share), level 0 of the token,
     and the persistent `srvDfCell`/`srvWTPool`;
   - the same shape for `HashKV` (row 6's other method: `ms.hasher.HashByRev`, plan §2(c)) and `Alarm` (`GET` only,
     below).
2. **Table entries** in `etcdSvc`, auth off, beside the KV/lease/watch ones:
   - `/etcdserverpb.Maintenance/Defragment`: unary, `defragReqWire`/`defragRespWire`, entry spec "any reply"
     (`etcdDefragSpecV`: no content), `nr = false`;
   - `/etcdserverpb.Maintenance/HashKV`: `hashAnswerOk` on success;
   - `/etcdserverpb.Maintenance/Alarm`: request restricted to `action = GET` (so no client can deposit an
     `ACTIVATE CORRUPT`), success post "no `CORRUPT` alarm".
3. **`Serve_dist`'s justification** (its docstring): the in-process `Serve` proof covers the three entries through 1.
4. **The client side**:
   - translate and prove `maintenance.{Defragment,HashKV,AlarmList}` and `Client.Dial` per call (plan §2(c), row 9);
   - the `Maint` client's proof;
   - the deployment mirror's `Workload` kind 11 (already approved, #92).

### 6.8 Axioms whose statements, or the definitions they reach, change

There are no `axiom` declarations in the changed files, and **no axiom's text changes**, with one exception:
**`etcdSvc`'s new entries (§6.7, item 2) change the meaning of `etcd_dist.Serve_dist.wp_proof`'s statement. That
needs coordinator-E's and Upamanyu's approval.** `etcdSvc` is a definition its statement reaches, so it is trusted CSL
spec text, though not the axiom's own text. A text scan of every axiom and the `.spec` it names
(`scripts/axtext_row6.py`, names `bemuP`, `srvBemuReaderAt`, `srvBeRO`, `defragRes`, `defragMuOk`, `dfgDir`,
`dfPathC`, `SrvStore`, `memOkS`, `srvSnapResM`, `srvWTPool`, `etcdSvc*`, `maintRegs`, `guardedOk2`, `isServerReadM`,
`isServerReqM`, `memberUpL*`, `srvRunPool`) finds them only in `Serve_dist.spec`'s text (`memberUpL`/`memberUpOnL`,
`etcdSvc`).

| axiom | reaches | polarity | producer of positive occurrences / verdict |
|---|---|---|---|
| `etcd_dist.Serve_dist.wp_proof` | `etcdSvc` (via `etcdAddrAtW`) | **positive** (it claims the member serves each entry) | **claims more** (three new entries): the producer is the in-process proof of the three handlers (§6.7, items 1 and 3). **Approval needed.** |
| `etcd_dist.Serve_dist.wp_proof` | `memberUpL` → `srvRunPool`/`srvVerPool` → `srvBemuReaderAt` → `bemuP`; `isBackend` → `defragMuOk` | `memberUpL` is `callerSupplied` (negative); `bemuP` sits inside `ownRWMutex`'s invariant (mixed) | consumes. `bemuP`'s quarter: a reader gets and returns less of `γbe`. `defragMuOk`: the mutex also guards `dfKey`, allocated by `New` |
| `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist` | `isBackend*`/`newPostK*` → `defragMuOk`; `BNames` (`bNames_countable`) | positive (`isBackendS` in the post) | producer: the proved `New` (allocates `γ.dfk`, puts `dfKey` in `defragMu`); the axioms' backends come from `OpenBackend` → `New`. `bNames_countable`: a type change only |
| `EtcdServer.leaseTimeToLive.implOk`, `EtcdServer.rangeStream.implOk` | `isServerReadM` (if the cell's facts go there), `isBackend` → `defragMuOk` | negative (pre), as in the 2b-1 walk | consume |
| `EtcdServer.monitorStorageVersion.implOk` | `srvSVRes` → `srvBemuReaderAt` → `bemuP`; `srvWTPool` | `bemuP` mixed (inside `ownRWMutex`); `srvWTPool` negative | `bemuP` gives the reader a quarter of `γbe` in place of a half and takes the same back: the monitor's Go code only returns what `RLock` gave. Its producer is the monitor's code (unchanged), and the in-process proof's `bemuP` lemmas move by the same fraction. `srvWTPool`'s text is unchanged; `Defragment` is a new consumer |
| `Watch_dist`, `RequestProgress_dist`, `authd.*_dist` | `isMvcc` only | unchanged | — |

Before landing, the walker (`zz_scratch_polarity*`) runs on the built text, with `axdiff` and the fingerprints; nothing
is re-recorded without coordinator-E.

### 6.9 Interface to agree with codex-1 (the corruption checker)

- `HashKV`'s entry and `maintenanceServer.HashKV`'s post use `hashAnswerOk γk r c hv` (plan §1). The checker's
  `PeriodicCheck`/`CompactHashCheck` agreement uses the same predicate, so one definition and its agreement lemma.
- `Alarm`'s entry promises "no `CORRUPT` alarm" on `GET`. That rests on the checker's apply invariant "no `CORRUPT`
  ever committed" (`noCorruptProp`). The entry's request restriction to `GET` keeps clients from proposing one.
- `NewMaintenanceServer`'s `ms.hasher` is `s.KV().HashStorage()`, the handle the checker's `newCorruptionChecker` also
  reads. The two need one `hashStorage` fact from `NewServer`.
- `Defragment` leaves mvcc's in-memory stored hashes (`hashesR`) alone and the backend's views unchanged (`Defrag`'s
  frame), so a `CompactHashCheck` concurrent with a `Defragment` sees nothing move. Stated here; nothing for the checker
  to add.
- Thread levels: `Defragment` uses levels 0 (`rdPool`, bbolt) and 3 (`srvVerPool`). The checker's goroutines' levels
  must leave the gRPC run's levels as they are.

### 6.10 Size and staging

| part | lines |
|---|---|
| backend: `dfk`/`dfKey` in `BNames`/`New`/`defragMuOk`; `dfLend` in `defrag`/`Defrag`; `rdPool` for `rdTok` in `defragNonBlocking`/`defrag`/`Defrag` | 300–500 |
| server: `srvDfCell`, `srvBeDf`, `bemuP`'s quarter and its users (`Backend`, `StorageVersion`, `Cleanup`, `applySnapshot`, the monitor's take, `srvRunPool_init`), `srvDfCell_lend` | 500–900 |
| cell producers: `NewServer*` (the path claim out of `srvSnapResM`, the temporary names carved, `srvBeDf` from bootstrap, `isMvcc_defragKeys`); `applySnapshot` plain and crash; `Cleanup` | 700–1300 |
| `EtcdServer.Defragment`, `maintenanceServer.Defragment`, `msIs`, the health notifier's two methods (translation and proofs) | 300–500 |
| crash-mode cell over codex-1's interface (consumer side) | 150–300 |
| dispatch: run contracts for the three Maintenance rows, `etcdSvc` entries, `Serve_dist`'s justification (Defragment's share; `HashKV`/`Alarm` priced with their rows) | 250–500 |
| notes, ledger | 100–150 |
| **total** | **2300–4150, about 3200** |

Proposed landings:
- **6a, backend** (300–500): the key, the lend, `rdPool`. Fingerprints of the 15 bootstrap/server axioms move
  (`defragMuOk`, `BNames`), and the polarity walk goes to coordinator-E. No trusted text.
- **6b, server cell, plain mode** (1100–1900): `srvDfCell` and its producers in plain mode; `bemuP`'s quarter.
  `monitorStorageVersion.implOk`'s fingerprint moves (mixed, §6.8). Crash-mode `NewServer` builds the cell without the
  crash pieces' available case (closed to defragmentation until 6d), so no crash file waits on codex-1.
- **6c, `Defragment` proved** (300–500): `EtcdServer.Defragment`, `maintenanceServer.Defragment`, linked, in plain
  mode.
- **6d, crash mode** (150–300 plus codex-1's interface): after codex-1's sealing lands (M1–M5).
- **6e, dispatch** (250–500): **after approval of `etcdSvc`'s entries**, with row 9's client and workload.

Risks:
1. **M5.** A concurrent `Defragment` against the live take's ticket in flight. If the sealed ticket names the inode
   and the take cannot move under the lock, the crash-mode cell needs another design.
2. **The lend in `defrag`'s proof.** It must run between `Lock` and the first use of the pieces, and its return before
   the deferred `Unlock`. That is mechanical, but every error path of `defragBlocking`/`defragNonBlocking` returns
   through it.
3. **`bemuP`'s quarter.** It touches every `bemuP` unfolding: about 25 files by `grep`. `etc/importers.py --count`
   must run first.

### Row 6a as built (2026-12-19; ledger "row 6 stage 6a"; branch `defrag-6a/2026-12-19`)

Ordered by coordinator-E (6a of §6.10, with codex-1's crash-window review folded in). +180/−69 lines of proof and spec
over `a960c942448` (estimate 300–500). No crash or m1 file is touched; no trusted text.

- **The key.** `BNames.dfk`, `dfKey γ := token γ.dfk` (`InvBackend`); `defragMuOk`'s mutex guards
  `defragRes γ P b ∗ dfKey γ`; the proved `New` allocates the token (`NewAlloc`); mvcc's `bNames_countable` gets the field.
- **The lend.** `dfLend γ md path L` (`DefragOk`, persistent): at the key, `L` gives the path claim `dfPathC γ md path J`
  and the temporary names `dfgDir path j h`, and takes them back as `dfPathOut ∗ ∃ h', dfgDir path j h'` for `L`.
  `defrag.spec`/`Defrag.spec` take `dfLend γ md path L ∗ L` and give back `L`; `defrag`'s proof opens it right after
  `defragMu.Lock` (`wp_Lock`'s post carries the key) and closes it before the deferred `Unlock`, on both branches.
  `defragBlocking.spec` is unchanged.
- **`rdPool` for `rdTok`.** `defragNonBlocking`/`defrag`/`Defrag` take the persistent `rdPool γ P b` and give back no
  `rdTok`. `defragNonBlocking` borrows the slot with `levelTok 0` (`rdTok_borrowL0`; the later stripped with a credit
  from `ForceCommit`'s return, `wp_apply (lc := 1)`) around `b.mu.RLock(); odb := b.db; b.mu.RUnlock()` and gives it
  back (`rdTok_giveBackL0`) before the bulk copy's `Begin`.
- **The crash hook keeps the evidence** (`DefragHook`): `dfMoveLaw γ i0 gq Dc gd Fm Qm` gives the old file at the swap's
  data (`dbFileDurCI i Dc`) and lends a quarter `swpGen γ.db ¼ Dc gd true`; `dfHookK`'s rename part quantifies `Dc gd`;
  `dfOpenStep` takes `⌜dbp = child d b ∧ NameOk b⌝`, `renameEntF src dbp x`, the sync's `osCommitLb (x + 1)` and code's
  quarter, and gives back code's half with the open AU under `|NC={⊤}=>`. `finishDefrag` splits code's half at the
  rename (`fdMovQ` keeps a quarter), keeps the rename's entry (`fd_renamedE`) and `syncParentDir`'s commit, and runs the
  open step before the reopen. Lean checks: `dfOpen_renamedDur` (the receipts are `renamedDur src dbp`),
  `swpGen_retired` (two halves and any further share of the swap's data are inconsistent: the caller's quarter is back
  before `swap_liveK`).
- **Remaining: 6b** (the server cell `srvDfCell` in plain mode, `bemuP`'s quarter, the writers), 6c, 6d, 6e (§6.10).

### Row 6b-1 as built (2026-12-19; ledger "row 6 stage 6b-1" and its amendment 1; branch `defrag-6b/2026-12-19`)

Ordered by coordinator-E (6b split: 6b-1 the quarter, the cell, `dfLend` keeping the key, the lend law; 6b-2 the
producers, the writers, the carve and `srvSnapRes` losing `bPath`). About +340/−40 lines of proof and spec (bound
1,500). No trusted text; the carve is not applied.

- **`bemuP`'s quarter** (`InvApplier`): `bemuP s γbe γlv q` holds `γbe` at `q.half.half`, and a persistent conjunct
  `srvDfIn s γbe γlv`, the cell as `bemu` holds it. In 6b-1 `srvDfIn` is the closed cell `srvDfOff γbe := inv srvDfN
  (∃ d, dghostVar γbe ¼ (bkKey d))`, allocated by every `NewServer*` at `bemu`'s `init_RWMutex` from `bemu`'s former
  half (`srvDfIn_alloc`). `applySnapshot`'s swap (`srv_be_swapRead`) opens it inside the write budget's invariant
  (`srvDfN_srvWTN`), gathers ¼ + ¼ + ¼ + ¼, and closes it at the new backend. Because the cell's fact is inside
  `bemuP`, a reader after `RLock` and a writer after `Lock` have it with no carrier (6c's `Defragment` reads it there;
  the walks' and `Cleanup`'s spec texts need not carry it in 6b-2).
- **The cell** (`etcdserver/SrvDfCell.lean`, defs): `srvBeDf d path` (plain mode: `isBackendS`, `cmtInvMH … .plain`,
  `bModeTag`, `defragKeysOk`, `bFile`); `srvDfCell s γbe γlv γs path Tn := inv srvDfN (∃ d, γbe¼ (bkKey d) ∗ (free ∨
  lent ∨ writing ∨ closed))`: free `srvBeDf ∗ γs 1 false ∗ (∃ J, bPathQ d.γB.db path 1 J) ∗ Tn`; lent `srvBeDf ∗ γs ½
  true ∗ dfKey d.γB ∗ s.be ↦{rfrac/2}`; writing `γs ½ false ∗ ∃ v, s.be ↦ v`; closed `γlv □ true`. `Tn` is the
  `db.tmp.*` names' slot, a parameter (6b-2 fills it after the carve's audit).
- **`srvDfCell_lend`**: `srvDfCell … ⊢ dfLend d.γB .plain path (s.be ↦{rfrac/2} srvBeIface d.be ∗ γbe{qg} (bkKey d) ∗
  γlv{ql} false)`, given `Tn`'s laws (`Tn ⊢ ∃ j h, dfgDir path j h`, `dfgDir path j h ⊢ Tn`). The first step agrees the
  backend through `γbe`, refutes lent (two keys), writing (`s.be` over 1, `typedPointsto_iface_valid`) and closed (the
  live flag), and leaves lent; the return finds its own lend by `γs` (whole in free, `false` in writing) and the live
  flag, and frees the cell with the returned pieces.
- **`dfLend`** (`DefragOk`): the first step keeps the key, the return gives it back, and each step takes `£ 1`
  (amendment 1: the cell's states are not timeless); `defrag` takes the credits from `Lock`'s step and the
  defragmentation call's step. `Defrag.spec`'s text is unchanged and it is stronger.
- **API**: `etc/api/backend.txt` lists `DefragOk`, `DefragHook` and their in-package public imports (`DefragTmp`,
  `DefragClo`, `RegSnap`, `SwapLaws`, `SwapLawsK`, the `createDefragTmpDB`/`finishDefrag` specs).
- **Crash files** (share arithmetic and the closed cell only): each crash `NewServer*` splits `bemu`'s half of `γbe`
  into ¼ + ¼ and allocates the closed cell with one quarter (`srvDfIn_alloc`); no other crash or m1 edit.
- **codex-1's handoff** (`codex1-disk/2026-12-18` @ `f791be09956`, merged): the persistent `runMoveCellB` the member
  supplies at each install belongs to the crash-mode cell (6d); the plain cell needs no slot for it.
- **Deferred to 6b-2 (approved, coordinator-E via the lead, #92 7856054443):** codex-1's linear member permission
  (`codex1-disk` @ `d42578e6a1a`) joins the free state's pieces beside the path claim; the defragmentation deposits it
  in the member for the rename-to-sync window and returns it with the rest; the writing state takes it for the
  snapshot rename. 6b-1 was done without it; its ledger entry comes first in 6b-2.
- **Remaining: 6b-2** (the plain cell's producers in `NewServer*`, widening `srvDfIn` to `srvDfOff ∨ srvDfCell`, the
  writers `applySnapshot`/`Cleanup` through the writing state, `SrvStore`'s `takePinned`, the carve, `srvSnapRes`
  losing `bPath`), 6c, 6d, 6e.
