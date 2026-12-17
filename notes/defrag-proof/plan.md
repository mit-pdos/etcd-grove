# Defragmentation and hash checks: phase 2 (specs) and phase 3 (proof plan)

Branch `defrag-proof/2026-12-17` (off `defrag-hash/2026-12-15` @ `625b71faf4e`, `lean` merged at
`ec7e1eb0627`). Lead: defrag-proof lead for coordinator-E; target #92 (Frans, 7751370105, 7754198853,
7789920400). The phase-0/1 plan is `coord03-notes/2026-12-07:defrag-hash-plan.md`. Status: **draft, not
reviewed**. Nothing here changes a trusted statement yet; the deployment mirror's Lean text is proposed
outside the repository (it is trusted text) and listed below.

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
