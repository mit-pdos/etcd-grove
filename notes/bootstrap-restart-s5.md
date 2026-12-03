# Bootstrap restart S5: `bootstrap`'s `haveWAL` branch (2026-12-03, #34)

Goal: prove `bootstrapCrashContract` (`InvCrashImage.lean`, both cases) and `bootstrapRestartContract`
(`InvRestart.lean`) from `bootstrap`'s code over the canonical callee specs, retiring the interim law
`bootstrapCrashContract.law` (`CrashInterim.lean`; used by nothing) and the axiom `bootstrap.wp_proofRestart`
(`Proof/.../etcdserver/bootstrapRestart.lean`; used by `examples/etcd/all/Adequacy.lean` and, through
`bootstrap.specRestart`, by `etcdstart`'s `BootRestart`, restart1, restartN).

This file is the plan written before the proof (the brief's "first"): the Go, step by step against the specs,
what each step needs and gives, the gaps, the order of work. The Go is the etcd pin `d60ae0595`
(`server/etcdserver/bootstrap.go:53-160`), checked against the translation (`Code/.../etcdserver/chunk0.lean`,
`bootstrap.impl`, line 645).

## The Go of the restart branch

```
 1  if cfg.MaxRequestBytes > ... { cfg.Logger.Warn(...) }              -- no effect (first start's proof)
 2  TouchDirAll(cfg.Logger, cfg.DataDir)                               -- error: return
 3  TouchDirAll(cfg.Logger, cfg.MemberDir())                           -- error: return
 4  ss := bootstrapSnapshot(cfg)
 5  prt, err := rafthttp.NewRoundTripper(...)                          -- error: return
 6  haveWAL := wal.Exist(cfg.WALDir())                                 -- true on the restart
 7  if haveWAL {
 8    unsaved, uerr := wal.Unsaved(cfg.Logger, cfg.WALDir())
 9    if uerr != nil { Warn }                                          -- keep the WAL: restart
10    else if unsaved { removeBackendDurably; wal.Discard; haveWAL = false }  -- excluded: bootLen <= commit
11  }
12  backend, err := bootstrapBackend(cfg, haveWAL)                     -- error: return
13  if haveWAL {
14    IsDirWriteable(cfg.WALDir())                                     -- error: return (backend NOT closed)
15    Info
16    bwal, err = bootstrapWALFromSnapshot(cfg, backend)               -- error: backend.Close(); return
17  }
18  Info; cluster, err := bootstrapCluster(cfg, bwal, prt)             -- error: backend.Close(); return
19  Info; s := bootstrapStorage(cfg, backend, bwal, cluster)
20  if err = cluster.Finalize(cfg, s); err != nil { backend.Close(); return }
21  if haveWAL {
22    sn := s.wal.snapshot; if sn == nil { sn = &raftpb.Snapshot{} }
23    cs := buildConfStateFromV3store(cfg.Logger, backend.be)
24    sn.Metadata.ConfState = &cs; s.wal.snapshot = sn
25    Info(GetIndex, GetTerm, ConfState.String)                         -- logging only
26  }
27  Info; raft := bootstrapRaft(cfg, cluster, s.wal)
28  return &bootstrappedServer{prt, ss, s, cluster, raft}, nil
```

## Step by step against the specs

| Go | spec | needs (beyond what the previous steps give) | gives |
|---|---|---|---|
| 1 | as the first start | `zapLoggerOk` | -- |
| 2 | `fileutil.TouchDirAll.specExisting` (the data dir exists) | the data directory's spine, call permission and `.touch` claim (`osPathS`, `osCallPerm`, `osNames (.only [".touch"])`), `osInv`, `osSharedInv`, `osAboveInv` | the same back on success |
| 3 | `TouchDirAll.specExisting` on `member` | the same for `DataDir/member` | the same back |
| 4 | `bootstrapSnapshot.spec` | **first start only**: `bootFs.dirFresh member` (the snapshot dir absent). A restart finds `member/snap` with the backend file and the `.snap`/`.snap.db` files | `isSnapshotter` (bootOkR's `#Hss`) |
| 5 | `rafthttp.NewRoundTripper.spec` | -- | `prt` a `*Transport` (`%Hprt`) |
| 6 | `wal.Exist.spec` (or a law over it, as `bootFs.walExist.law` at a first start) | the WAL area's `walAreaOk`, root `osPathS`, `walAreaRes`, the root's **whole** call permission, `walUnlockedTok`, and an AU on `walDirIsI dir i`: the area's resources, and `walFilesC`'s `walDiskAtI`/`walNamed` | `true` (`ExistFalseOk` excludes a named WAL) |
| 8-10 | `wal.Unsaved.spec` | the same as 6 | `true` only on a blank history (`walBlank`), excluded by `bootLen ≤ σ.commit` (needs a pure lemma `walRead Hs = some σ → bootLen ≤ σ.commit → 0 < bootLen → ¬ walBlank`) |
| 12 | `bootstrapBackend.spec`, `haveWAL = true`, `rp = some …` | `srvTermPos cl`; `walFilesR a id cid σ Hs` (the files **with** `d.cut = 0` and not torn); `walAreaHeld a qp`; `storage.snapOpensOk`; `fileHolds backendPath D` with `metaIs D m0` and `m0`'s pair fact (the contract's `⌜i = 0⌝ ∨ srvCIPair`); case 2: `snapHeld … Ds R'`, `metaIs Ds ms`, its pair fact | error (backend closed), or the record, `bootBackendRowsR`, `bootBackendNew`, `walFilesR` and the area back, the snapshot at `ownSnapCC … ⟨none, some ⟨co, base idx, base term, []⟩, []⟩`, skip or recovery |
| 14 | `IsDirWriteable.spec` on the **WAL** directory | `osPathS`/`osCallPerm`/`osNames (.only [".touch"])` of the WAL directory, which the WAL area's ghost state owns (`walAreaRes`/`walDiskAtI`) | the same back. On an error Go returns **without closing the backend** (no `Close` call: a leak in Go, not a bug the proof must exclude; the post is just `err ≠ nil`) |
| 16 | `bootstrapWALFromSnapshot.spec` | `snapOpt bb.snapshot' sdq so` (the `SnapshotM` form: its conf state with **no unknown fields**), `walFilesSnapT … (snapPairOf so)`, `walAreaHeld`, `isMetaBackend` with the view's index ≤ commit, `isCI`, `ciRaftTerm`, `P` monotone in the raft term | the WAL record `bw`, `walReopened`, the hard state, the metadata `id cid`, `ciRaftTerm (rtMax rt σ.hs.Term')`. Never an error under `i ≤ σ.commit` (catch-up returns at once): the spec's post has `err = nil` only |
| 18 | `bootstrapCluster.spec`, `w ≠ null` | `bootFs.memberProbe (DataDir/member)` (the `.touch` claim of the member dir: the same resource step 3 gives back), `cfg.DedicatedWALDir' ≠ []` | `clusterBuiltR bc.cl' cfg id cid`, `nodeID' = id` |
| 19 | `bootstrapStorage.spec`, `wl ≠ null` | -- | `s ↦ mk bkl wl` |
| 20 | `Finalize.spec`, `haveWAL` arm | **`bk.beExist' = true`** and `clusterImageOk bc.cl' (withMemBkts (rbData d.P Dn)) mem'` (from `imageRestAt`, `clusterImageOk_of_bkRestAt`) | `bootClusterDoneR`: `Hmem` etc.; error: Go closes the backend |
| 22-25 | `buildConfStateFromV3store.spec`, `GetIndex`/`GetTerm` (`specCC`), `ConfState.String.spec` (over `csOptCC`), zap | the backend's meta/members reader | a fresh `cs` (no unknown fields) with `v3ConfStateIs Dn cs` (bootOkR's `Hrest`); the snapshot becomes `ownSnapM … (walSnapCS σ cs)` with the old conf state pointer dropped |
| 27 | `bootstrapRaft.spec`, `haveWAL` arm | `ElectionTicks > 1`, `id ∉ {0, 2^64-1, 2^64-2}`, `σ`'s entries consecutive, `σ.last < 2^61`, `σ.b = 0 → base.term = 0` (all `walReadFacts σ` / `idRaftOk`), `snapArg`, `hsOpt`, `entsPtsZ` | `bootRaftBuiltR`: `Hraft`'s configuration part, `Hc`, `Hlok`, `Hmlock`, `Hγsz`, `Hrest`, `Hpeers` |
| 28 | the record | registration: `memStorRegAuth M` to `insert bv.storage' γs M` with **`M !! bv.storage' = none`** (bootOkR's `%HMn`), `Hreg` | bootOkR |

## Gaps

Statement gaps (the contracts' precondition lacks what the callees take). Each would be a separate conjunct of
both contracts' preconditions (a strengthening), produced by `NewServer.specR`'s and `specC`'s callers from the
image (graceful: `StopShutdown`, `srvDiskImageAt`; crash: etcd-grove-03's `srvCrashImageAt`/`srvCrashRows`):

- **G1, the WAL area.** The contracts give only `srvFilesCH` (`walFilesC` + the backend file's claim): no
  `walAreaOk`, root `osPathS`, `walAreaRes`, root call permission, `walUnlockedTok` beyond `walFilesC`'s. Steps
  6, 8, 12, 14, 16 need them **at the same `a`** as `srvFilesCH`'s existential. So either `srvFilesCH` is
  replaced by a form naming the area's share (`∃ a cid qp, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesR a … ∗
  walAreaHeld a qp` ∗ fileHolds), or the contract quantifies `a` (etcd-grove-03's ties 7/7b do the latter for
  the crash contract: "both cases quantify an area `a`, pre gains `srvCrashRows … a`"). A binder change of
  `bootstrapCrashContract`: to be agreed with etcd-grove-03 (the coordinator asked to be told).
- **G2 (brief item 2), `d.cut = 0` and not torn.** Inside `walFilesC`'s existential incarnation `i` and state
  `d`, so not expressible as a conjunct beside `srvFilesCH` without naming `i`/`d`: the WAL premise becomes
  `walFilesR` (as G1's replacement form). Producers: the graceful stop (`StopShutdown`: `walFilesAt` at `Close`;
  `d.cut = 0` from `MaxWALFiles = 0`, not torn from no crash: neither is tracked today) and the crash invariant
  (etcd-grove-03).
- **G3, the data, member and snapshot directories' file-system rights.** Steps 2, 3 (`TouchDirAll.specExisting`),
  4 (a restart arm of `bootstrapSnapshot.spec`, which has none: its pre is the first start's
  `bootFs.dirFresh member`) and 18 (`bootFs.memberProbe`, which `BootRestartParts.lean` already says "S5 must
  add"). The contract holds nothing of these directories (`bootCfgRO` is read-only configuration). Needs a
  restart analogue of `wal.bootRes`/`memberAreasFresh` (`memberAreasR dd`: the spines, call permissions,
  `.touch` claims, and the snapshot directory's state `bootstrapSnapshot` needs), and a restart arm of
  `bootstrapSnapshot.spec` (`TouchDirAll` on the existing `member/snap`, `snap.New`; its proof re-done).
- **G4, `srvTermPos γ.cl`.** `bootstrapBackend.spec` takes it in both arms; the first-start contract carries it
  (keepfix (c)), the restart contracts do not. A persistent conjunct; the callers have it from raft's
  `isCommittedLogLb_term_pos` as the first start's callers do.
- **G5 (brief item 1), `storage.snapOpensOk`** in case 2: and also in **case 1**, because `bootstrapBackend`'s
  restart arm takes it unconditionally (`recoverSnapshot.spec`'s premise covers the recovery branch, which a
  torn or purged WAL could reach). With G2 (not torn, nothing purged) case 1 never takes the recovery
  branch, so `bootstrapBackend.spec` could take `snapOpensOk` only under `m0.1 < base` (a weakening of its
  pre, re-proof of `bootstrapBackend`'s restart arm). Proposed: that weakening, so case 1 needs no new
  premise; else case 1 gains the conjunct too.
- **G6 (brief item 3), the snapshot's conf state's unknown fields.** `bootstrapWALFromSnapshot.spec` and
  `openWALFromSnapshot.spec` take the snapshot as `snapOpt … (so : Option SnapshotM)` (`ownSnapM`, whose
  conf state is `csPts … uf = []`), but `bootstrapBackend` returns it at its content (`ownSnapCC`, conf state
  `co` cloned from the WAL record with its unknown fields). `walReadFacts`/`wal.bootOk` give no `uf = []`.
  But neither function reads the conf state (`openWALFromSnapshot` reads `GetIndex`/`GetTerm`; catch-up's
  read is excluded by `i ≤ commit`), and step 24 replaces it with a fresh one. Proposed: restate both specs
  over the content form (`snapOptCC`, a weakening of their pres; their proofs re-done), so **no premise is
  needed**.
- **G7, the `!beExist` recovery (case 2 with no backend file, `D = ∅`, `i = 0`).** `Finalize.spec`'s restart
  arm requires `bk.beExist' = true`. Go: `databaseFileMissing` is true when the recovered cluster version is
  ≥ 3.0 and `!beExist`, and `Finalize` then `os.RemoveAll`s the backend path and returns an error (an
  allowed post); otherwise it continues. `Finalize.spec` needs an arm for `beExist = false` (error, or the
  version < 3.0 / nil case continues: then the restart succeeds over the snapshot's backend). Or case 2 gains
  `D ≠ ∅` (Go-wise a restriction of the theorem). To decide.
- **G8, registration freshness: a statement defect.** `bootOkR`'s `%HMn : M !! bv.storage' = none` for the
  caller's arbitrary `M`. `memStorRegAuth M` is a bare `ghostMapAuth` (`MemstorageInstance.lean:64`): it says
  nothing about which locations its keys are, so a fresh `MemoryStorage` location may be a key of `M`, and the
  post is unprovable for an arbitrary `M`. Needs a premise on `M` in both contracts: `M = ∅` (what the crash
  contract's docstring says happens in practice: a fresh registry name) or every key of `M` an allocated
  location (`[∗ map] l ↦ _ ∈ M, ∃ v, l ↦□ v`, or the registry carrying it). To decide; the graceful restart's
  callers (restart1/restartN) reuse the stopped generation's registry, so `M = ∅` would not fit them.
- **G9, step 14's resources.** `IsDirWriteable(cfg.WALDir())` writes and removes `.touch` in the WAL
  directory, whose names the WAL extension's ghost state owns. Needs a WAL-level law or spec (an
  `IsDirWriteable` of the WAL directory under `walAreaRes`/`walDiskAtI`), proved in the WAL proofs.

Proof gaps (no statement change):

- **L1, linking.** `openWALFromSnapshot`, `bootstrapWALFromSnapshot`, `recoverSnapshot`, and `wal.Exist` /
  `Unsaved` are proved over WAL specs at a `WalA`'s instances (`a.ext`, `a.W`); the WAL Link's results are
  stated under `[WalGS GF] [os.Assumptions] …` (`Proof/.../storage/wal/Link.lean:300-309`), which the server
  Link's context lacks (the same reason `bootFs.walExist.law` is `?` there). The server Link can only take them
  as `?` hypotheses until the server-level specs are restated to take the WAL callees at every `a` and the
  server Link gains the WAL Link's assumptions (or a linking module composes the two Links). To design.
- **L2,** the pure facts: not unsaved from `bootLen ≤ σ.commit`; `bootstrapRaft`'s `σ` premises from
  `walReadFacts σ`; `rtMax` and the raft term row (`Hrt : ciRaftTerm γA.ci σ.hs.Term'`, from `ciRaftTerm 0` and
  `rtMax 0 t = t`); `id` the WAL metadata's (`walFilesC`'s `walMetaEnc id cid`, `walReopened`'s `mp ↦ mk id cid`).
- **L3,** `Hmembers`/`Hrmsi`/`dir` from `bootClusterDoneR` and the contract's static-membership premise.

## Brief items

1. `snapOpensOk` in case 2: G5 (and case 1 unless `bootstrapBackend.spec` is weakened).
2. `d.cut = 0`, not torn: G2; needs G1's replacement of `srvFilesCH` (not a separable conjunct).
3. `c.uf = []`: G6; not given by `walReadFacts`/`wal.bootOk`; avoidable by restating two proved specs.
4. CS-18 `Kw`: not implemented; `wal.restartOk`'s shape untouched. The WAL handle's area: `walReopened` keeps
   `a` (step 16), so etcd-grove-03's "`wal.Open` on the crashed area returns that area" stays a local addition.

## Order of work (proposed, pending the decisions above)

1. Restate `openWALFromSnapshot.spec`/`bootstrapWALFromSnapshot.spec` over the content form (G6) and weaken
   `bootstrapBackend.spec`'s `snapOpensOk` to the recovery (G5); re-prove the three.
2. The restart's resource predicate (`memberAreasR`, G3) and the files-with-area predicate (G1/G2); restate both
   contracts (each change its own conjunct, before/after recorded in "Packet (S5)" below); carry `NewServerRAt`'s
   `bootstrapAtR` and its two instance lemmas.
3. The leaves: `bootstrapSnapshot`'s restart arm, the WAL laws for `Exist`/`Unsaved`/`IsDirWriteable` on the
   restart's area (G9), `Finalize`'s `beExist = false` arm (G7), the registration lemma (G8).
4. `bootstrap.wp_proofRestart` as a theorem (both contracts' cases), in a new proof module
   `Proof/.../etcdserver/bootstrapRestartBranch.lean` (or `bootstrap.lean` extended), and
   `bootstrapCrashContract.law` proved; the server Link with the `?` laws of L1.
5. Retire the axiom and the law (tcb baselines and collections), the Adequacy's use moved to the linked result.

## Packet (S5)

(Before/after of each contract change: written as each lands.)

### G6 (brief item 3): the snapshot argument at its wire content (2026-12-03, done)

- `openWALFromSnapshot.spec`: `(so : Option SnapshotM)`, `snapOpt sp dq so`, `snapPairOf so` →
  `(so : Option SnapC)`, `snapOptCC sp dq so`, `snapPairOf (so.map SnapC.model)` (pre and post). A weakening:
  the conf state may carry unknown fields. Its proof reads the index and term through the getters' content
  specs `raftpb.SnapshotMetadata.GetIndex.specCC` and the new `GetTerm.specCC`
  (`Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__GetTermCC.lean`, proved from the code).
- `bootstrapWALFromSnapshot.spec`: the same change of its snapshot (`snapOptCC bb.snapshot' sdq so`).
- So no `c.uf = []` premise is needed: `bootstrapBackend`'s `ownSnapCC` snapshot is `snapOptCC (some …)`.

### G5 (brief item 1): `snapOpensOk` only for the recovery (2026-12-03, done)

- `recoverSnapshot.spec`: premise `storage.snapOpensOk` → `uint.Z γA.m0.1 < uint.Z σ.base.index' →
  storage.snapOpensOk` (its proof uses it only in the recovery branch).
- `bootstrapBackend.spec`'s restart pre: `storage.snapOpensOk` → `uint.Z m0.1 < uint.Z σ.base.index' →
  storage.snapOpensOk`.
- So case 1 of the contracts (`σ.b ≤ i`, with the files not torn and nothing purged: base = newest) needs no
  `snapOpensOk`; case 2 (`i < σ.b`) gains `storage.snapOpensOk` as a conjunct of its pure premise.

### G1/G2: the files at a named area (2026-12-03, definitions in; contracts not yet restated)

- `srvFilesCHA dd id σ Hs D a` and `srvFilesCH_A` copied verbatim from etcd-grove-03's `etcd-crash-t7/2026-12-01`
  @ `47e5f64af9` into `InvRestart.lean` (their merge is then trivial). The binder is theirs: `(a : WalA GF)` last
  in each case's `∀`.
- `walFilesR`'s two facts (`d.cut = 0`, not torn) are about `walFilesC`'s existential incarnation and durable
  state, so they cannot be a conjunct beside `srvFilesCHA` (a separate persistent conjunct would be a wand over
  the WAL's exclusive disk state, which no producer can prove once it has handed the files over). So the
  contracts take `srvFilesRA dd id σ Hs D a` (new: `srvFilesCHA` with `walFilesR` in place of `walFilesC`,
  `srvFilesRA_CHA : srvFilesRA ⊢ srvFilesCHA`), and the area's share as its own conjunct `∃ qp, walAreaHeld a qp`
  (`walAreaOk`, the root's `osPathS` at `qp`, `walAreaRes`, half the root's call permission: the other half is
  `walFilesC`'s, `callKey` being the root's). For etcd-grove-03: their `srvFilesCHA … a ∗ srvCrashRows … a`
  becomes `srvFilesRA … a ∗ (∃ qp, walAreaHeld a qp) ∗ srvCrashRows … a`; their crash image must produce
  `walFilesR` (cut `0`: no purge while `MaxWALFiles = 0`; not torn: from the crash's torn authority, W1) and the
  area's share.
- `walFilesR` and `walFilesR_walFilesC` moved from `RestartSnaps.lean` to `OpenWalDefs.lean` (names and
  statements unchanged), so that `InvRestart.lean` can name them.

### G3: what the snapshot directory needs (found 2026-12-03; design open)

`bootstrapSnapshot` at a restart (`bootstrap.go:243-286`): `TouchDirAll(SnapDir)` (existing: its `.touch`
claim; a failure is `Fatal`, safe), then three `RemoveMatchFile(SnapDir, pred)` (`tmp*`, `db.tmp*`, `*.snap`;
errors only logged), then `snap.New`. `RemoveMatchFile.spec` covers only an **empty** directory (`∀ b, h.cur !! b
= none`, the names `.except []` at `dqn`). A restart's snapshot directory holds `db` (the backend file, claimed by
`srvFilesCH`'s `fileHolds`) and the `<j>.snap.db` files (claimed by `snapHeld`, and in the image by the snapshot
directory's invariant `snapDirKeep`). So the restart arm needs a `RemoveMatchFile` spec over a directory whose
other names are claimed elsewhere (a read of the directory, deletions only of matching names, none of which a
restart's directory holds: or the matching names' claims), and the restart-area predicate must say how the
snapshot directory's names split between `bootstrapSnapshot`, `fileHolds`, `snapHeld` and `snapDirKeep`. The
data and member directories' part is simple (`TouchDirAll.specExisting`'s spine, call permission, `.touch`
claim and `osAboveInv`; the member directory's `.touch` claim is `bootstrapCluster`'s `memberProbe`).

**Check of the three patterns, 2026-12-03 (the coordinator's ask): no pattern matches a name claimed by the
files, but every matching name is already claimed, by the snapshot directory's invariant.** Go
(`server/etcdserver/bootstrap.go:252-283` at the pin): `fileutil.RemoveMatchFile(lg, cfg.SnapDir(), p)` with
`p` = `strings.HasPrefix(fileName, "tmp")`, `strings.HasPrefix(strings.ToLower(fileName), "db.tmp")`,
`strings.HasSuffix(strings.ToLower(fileName), ".snap")`. The files' names: `db` (`backend.fileHolds`, the
backend's path `member/snap/db`) and `snapDBName i = hex16 i ++ ".snap.db"` (`snap/Defs.lean:57`): `db` has no
`tmp`/`db.tmp` prefix and no `.snap` suffix; `<16 hex>.snap.db` starts with a hex digit and ends in `.db`. So
none of the three matches `snapDirNames` (`db` and every index's canonical name). But the restart's image
holds the directory's invariant (`srvDiskImage`'s `snapDirInvH (config.snapDirOf dd) …`,
`InvRestart.lean:365`; the crash frame's `snapDirKeep`), whose `snapDirInvK` keeps `snap.snapDirOwn`
(`snap/Defs.lean:185`): `osNames J (.except snapDirNames) (DFrac.own 1) h`, the claim on **every other name of
the directory, held there for good**, precisely so that no one else creates a `tmp*` or non-canonical file there
(its docstring). So there is no name of `member/snap` that is not claimed elsewhere: a restart-area predicate
owning the unclaimed names would own nothing, and every name `RemoveMatchFile` may remove (`tmp*`, `db.tmp*`,
`*.snap`) is under the invariant's claim. `RemoveMatchFile` (Exist, `ReadDir`: Open/Readdirnames/Close, then a
loop of `os.Remove`) is not one atomic step, and the claim is whole (`own 1`), so it cannot be lent out of the
invariant for the call. Options (not taken; the coordinator's decision): (i) a `RemoveMatchFile` law over the
invariant handle (as the snapshot axioms `SaveDBFrom`/`ReleaseSnapDBs` take `snapDirInvH` whole), proved in the
directory's package (it seals `snapDirInvK`) with atomic forms of `Readdirnames`/`Remove` opened around each
step, or stated as a `?` law; (ii) the restart's image hands the directory's claim and body out of the
invariant (as the first start's `bootSnap.snapDir_carve`), and `bootstrap`'s restart puts them in with
`snapDir_init` after `bootstrapSnapshot`: a change of the crash law's and `srvCrashImageAt`'s `snapDirKeep`
(etcd-grove-03's rows).

### G8 (AR-10, soundness): the registry's fresh key (analysis 2026-12-03; fix not yet chosen)

`bootOkR`'s `%HMn : M !! bv.storage' = none` for the caller's `M`: `memStorRegAuth M` is a bare `ghostMapAuth`, so
nothing excludes the fresh storage's location from `M`'s domain: the contracts' post is unprovable as stated.
The producers: the graceful restarts (restart1, restartN, etcdstart) pass the stopped generation's registry
(its old storage's location still allocated in the same heap); the crash restart a fresh registry (`∅`). So
`M = ∅` does not fit the graceful producers. A sound premise must make every key of `M` an allocated location
the new allocation cannot return: the registry's entries carry `memStorLock l γs` (persistent: a mutex
invariant over the storage's fields), which gives no exclusive cell to compare against. Candidates: (a) the
contracts take `[∗ map] l ↦ _ ∈ M, l.[MemoryStorage, f] ↦□ v` for a field `f` the new storage owns
exclusively after `bootstrappedWAL.MemoryStorage` (to check: which field, if any, is outside the mutex
invariant), producers keeping such a fragment at registration; (b) the registry's authority itself carries the
fragment (a change of raft's `memStorRegAuth`, wider); (c) a fresh registry name per generation (`M = ∅`) with
the graceful producers moved to it.

**Check of (a), 2026-12-03 (the coordinator's ask): no field qualifies; reported before (b).** The fields of
`MemoryStorage` and who owns them once a storage is registered (`InvMemstorage.lean`, `MemstorageInstance.lean`,
`BaseRestartStor.lean`):
- `Mutex`: only inside `sync.isMutex` (`memStorLock`, persistent), whose `isLock` is Perennial's sealed
  invariant; opening an old storage's lock invariant and the new one's to compare their `mu` cells is two
  invariants of the same namespace at once, and leans on `isLock`'s internals.
- `hardState` (halves), `ents`, `callStats.{firstIndex,lastIndex,...}`: `memstorageFields`, inside the lock's
  invariant `memstorageInv`, or with the lock's holder.
- `snapshot`: `memSnapHome`, in the justification invariant `memJustInv` (`memStorInvP`) or with the lock's
  key's holder (`memKey γs.lk`), or in the detached `memStorFresh` before attachment.
- `callStats.initialState`: `memStorMeta`, owned (`↦`, not `↦□`), consumed by the node (`InitialState` writes
  it: `callStats.initialState++`), so it cannot be discarded to `↦□` either.
No raft predicate holds a persistent points-to (`↦□`) of a storage field (the only `DFrac.discard`s are the
log's ghost fragments), and the registry's entries (`memStorReg ms γs`, a persistent ghost-map fragment) and
`memStorLock` imply no allocation fact a fresh `↦` excludes. The fresh storage itself does own
`snapshot ↦` (`memStorFresh`) and `callStats.initialState ↦` (`memStorMeta`) exclusively
(`bootRaftBuiltR`'s `memStorRestarted`), so `l ↦□ _ ∗ l'.[f] ↦ _ ⊢ ⌜l ≠ l'⌝` would work for either field if
the old keys had the `↦□`: they do not. So (a) is not available without a change to raft: (b) (the registry
keeps, per key, a fragment proving allocation, e.g. `memStorReg_register` taking and keeping a discarded
fraction of a field Go never writes after `NewMemoryStorage`; there is none: every field is written later, so
(b) would need a ghost allocation witness Perennial's heap provides, if any) or (c). Stopped here, per the
coordinator's instruction.

**(a′) and the crash registry, 2026-12-03 (the coordinator's second ask).** (a′) an exclusive witness: no. A
graceful stop keeps of the registry only `srvStop.imagePart`'s `∃ M, memStorRegAuth M` (`StopApi.lean:73`);
the old storage's `memStorMeta` (`callStats.initialState ↦`) goes at node start into the raft wrapper's
environment (`NodeStartLinked.lean:333`, for `SetHardState` in the loop), `snapshot ↦` into `memJustInv`, and
the stop returns neither. A producer would need the raft loop's exit to give `memStorMeta` back through
`rnStopClaim` and the stop to keep it. (crash) `bootstrapCrashContract` quantifies `∀ M`; on lean nothing
produces `srvCrashImageAt`; on etcd-grove-03's `etcd-crash-p4` the only producer, `crashImage_of`
(`dist/crash/MemberCrash.lean`), builds it at a fresh registry `r'` with `M = ∅`. A non-empty `M` after a
crash would make `M !! bv.storage' = none` false (the new heap may reuse an old address): proposed, the crash
contract's cases and `srvCrashImageAt` at `M = ∅`.

**AR-10 decision and what (c) meets, 2026-12-03.** Decision (coordinator): both contracts take `⌜M = ∅⌝`
(binder `M` kept; etcd-grove-03's `srvCrashImageAt … M` text unchanged, `crashImage_of` gives `∅`); the graceful
producers allocate a fresh registry (c), after a check that nothing needs registry continuity.
Before (each case of `bootstrapRestartContract` and `bootstrapCrashContract`): `∀ … M, ⌜…⌝ -∗ … {{ … ∗
memStorRegAuth M ∗ … }} bootstrap {{ … bootOkR … M b }}`. After: the same with `⌜… ∧ M = ∅⌝`.
The check found continuity needed, so (c) is not applied yet (reported): `restartNames ρo ρ`
(`InvRestart.lean:1016`, `ρ'.rd.raft = ρ.rd.raft`, the whole `SrvRaft` with `.reg`; 44 uses in NewServerR,
NewServerRAt, NewServerRFacts, InvRequest and the restart/restart1/restartN/etcdstart specs and proofs); the
graceful image `srvDiskImage` made by `StopShutdown` at the incarnation's `γ` with `memStorRegAuth M` at
`γ.reg` (`srvStop.imagePart`); and the examples' persistent contracts at one `γ` (etcdstart `Restart.lean:46`).
(c) needs `restartNames` up to `reg`, transport lemmas of the cluster predicates the restart reads (as
etcd-grove-03's `memberRestartFacts_reg`), the examples' contracts at every `reg`, and the stop's image at a
fresh `r'`.

**AR-10, as done (2026-12-03, the coordinator's final decision).** Crash half only:
- `bootstrapCrashContract` (`InvCrashImage.lean`), both cases. Before: `⌜… ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0)⌝`
  (case 2: `j`). After: `⌜… ∧ (uint.nat i = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ M = ∅⌝` (binder `M`, `memStorRegAuth M`
  and the post unchanged).
- `bootstrapAtR_of_crash` (`NewServerRAt.lean`) takes `(hM : M = ∅)`; `NewServer.specC`
  (`Spec/.../NewServerCrash.lean`) gains the premise `M = ∅ →` after `N + 7 + bootWB ≤ backend.wbInit →`
  (the image's registry; etcd-grove-03's `crashImage_of` gives `∅`). `srvCrashImageAt` unchanged. The
  graceful-is-a-crash route is used only by `NewServer.wp_proofC`, at the crash image's `M`, now `∅`; the
  graceful restart (`NewServerR`) uses `bootstrapAtR_of_restart` directly, unchanged.
- `bootstrapRestartContract` (graceful) unchanged; `bootstrap.wp_proofRestart` stays an axiom.

**AR-10 graceful (deferred): the `memStorMeta`-return route.** The graceful claim `M !! bv.storage' = none` is
true in the model (memory is never freed) but needs a witness: raftNode's stop hands back the loop's
`memStorMeta l γs _` (owning `l.[MemoryStorage, callStats].[initialState] ↦`) per registered storage; the
server's stop keeps it beside the registry (`srvStop.imagePart`: `∃ M, memStorRegAuth M ∗ [∗map] l ↦ _ ∈ M, ∃ n,
l.[…initialState] ↦ n`); the graceful image (`srvDiskImageAt`'s registry row, a new conjunct) and the contract
take it; the fresh storage's own `initialState ↦` (`memStorRestarted`'s `memStorMeta`) then gives `l ≠
bv.storage'` for every key. Files: `NodeStartLinked.lean`/`NodeStart.lean` (where `memStorMeta` enters the
wrapper), the raft loop's stop (`rnStopClaim`, `InvRaftNode.lean` and the loop's exit), `StopApi.lean`
(`srvStop.imagePart`, `keep_intro`, `image_inputs`), `StopShutdown.lean`, `InvRestart.lean`
(`srvDiskImageAt`, `bootstrapRestartContract`), `NewServerRAt.lean`/`NewServerR.lean`. The crash proof is to
take freshness as a premise ("the new key is absent from `M`", from `M = ∅` here), so the graceful contract
follows once the witness exists.

### G9 (2026-12-03): a named `?` law; the torn variant of the files

- `walFilesRT` (`OpenWalDefs.lean`, new): `walFilesR` without its not-torn premise, the crash contract's files
  (etcd-grove-03's and coordinator-E's correction: a crash mid-`Save` tears the last record); `walFilesR_RT`.
- `bootstrapWalDirWriteable.spec` (`Spec/.../etcdserver/bootstrapWalDirWriteable.lean`, new, a `?` law for the
  server's link): `IsDirWriteable(a.dir)` over `walFilesRT a … ∗ walAreaHeld a qp` returns some error and gives
  both back. Not proved: the claim on `.touch` in the WAL directory is inside the WAL extension's ghost state.

### G7 (analysis 2026-12-03): what `Finalize`'s `beExist = false` arm meets

`bootstrapBackend`'s restart post allows `bk.beExist' = false` with `D = ∅` (`existHolds.law`: `fileHolds`
admits no file and `D = ∅`, bbolt's `nameHolds`). `Finalize` (`bootstrap.go:562-577`) then loads the members
from the backend and, if the cluster version is ≥ 3.0 (`databaseFileMissing`), `os.RemoveAll(cfg.BackendPath())`
and returns an error; otherwise continues. Case 1 (skip, `Dn = D = ∅`): the empty buckets give no version, so
the arm continues (needs `clusterImageOk` of `withMemBkts ∅`, members `∅`, version none). Case 2 (recovery,
`Dn = Ds`, the snapshot's database renamed onto the backend's path): `Ds`'s version is normally ≥ 3.0, so Go
`RemoveAll`s the open database's file and returns an error, and `bootstrap` then closes the backend: the arm
needs `RemoveAll` of the backend's name (its claim, `bPath`, is the caller's) while bbolt holds the inode, and
bbolt's `Close` after the unlink (its spec gives `fileHolds path D` back, false once the name is gone).

### G3 (2026-12-03): a named `?` law, F1 deferred

`bootstrapSnapDirClean.spec` (`Spec/.../etcdserver/bootstrapSnapDirClean.lean`, new, `?` in the server's link):
`RemoveMatchFile(lg, sd, mf)` with `snapDirInvH sd γd img Rm` and `mf` deciding a pure `p` that rejects every
name of `snap.snapDirNames` returns some error (post `True`: nothing the invariant's holders see changes). The
docstring gives why it is true of Go and what discharges it: **F1**, a shared-mode `os.Remove` spec with the whole
claim in the atomic update for every entry kind (500-800 lines in `Proof/os` over `UnlinkN`), then the law over it
(300-400 lines: `ReadDir` at `.only []` split off with `osNames_split` at `[]`, the loop, the closures).

### G7 (2026-12-03): case 2 takes `D ≠ ∅`; case 1's arm still to prove

- `bootstrapCrashContract` case 2. Before: `⌜… ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ M = ∅⌝`. After:
  `⌜… ∧ (uint.nat j = 0 ∨ σ.hs.Term' ≠ W64 0) ∧ D ≠ ∅ ∧ M = ∅⌝`. Justification (docstring): an invariant of
  reachable images (the first start opens the backend, creating `db`, before the WAL; the only Go path removing
  `db` is `Finalize`'s `databaseFileMissing` → `RemoveAll`, which runs only when `db` is already absent). A `db`
  deleted externally with a WAL snapshot left wedges the member (its next restart panics): outside etcd's usage,
  no `issues/` entry.
- `bootstrapAtR_of_crash` takes `(hD : uint.nat i < σ.b → D ≠ ∅)`; `NewServer.specC` gains the premise
  `(uint.nat i < σ.b → D ≠ ∅) →` after `M = ∅ →`. **etcd-grove-03's crash image must produce it** (with `M = ∅`).
- Case 1 (skip, `D = ∅` allowed, `beExist` false): `Finalize.spec`'s restart arm needs an arm for
  `bk.beExist' = false` with the data `∅` (`withMemBkts ∅`: no members, no version, so `databaseFileMissing` is
  false and `Finalize` continues). Not done.

## Handoff (2026-12-03, end of this session's S5 work)

**Head** `s5-bootstrap/2026-12-02` (see `git log`; last commit names "G3 ? law, G7 (b)"). Stacked on the S4-A stack;
`s4a-canon/2026-12-02` merged at `02b18b41fd`. Builds: every milestone VM-built exit 0 (logs `m0`..`m3`); tier-check
ok (204 known), bounds-check ok (383/383).

**Proved so far in S5**: G5, G6 (callee specs re-proved: `recoverSnapshot`, `bootstrapBackend`,
`openWALFromSnapshot`, `bootstrapWALFromSnapshot`, `GetTerm.specCC`). Neither contract is proved yet:
`bootstrap.wp_proofRestart` (axiom) and `bootstrapCrashContract.law` (interim law) stand; no TCB line retired; the
server Link unchanged (the new `?` laws are not yet in `etc/link-lean-first-server.txt`: add them when the
`haveWAL` proof uses them).

**Named `?` laws added** (for the server's link): `bootstrapWalDirWriteable.spec` (G9), `bootstrapSnapDirClean.spec`
(G3). Planned: `?` entries for `openWALFromSnapshot`/`recoverSnapshot` (L1: the WAL Link's results need `WalGS`
and `os.Assumptions`, absent from the server Link's context).

**Contract changes so far** (all on `bootstrapCrashContract`; `bootstrapRestartContract` unchanged): `M = ∅` in
both cases (AR-10), `D ≠ ∅` in case 2 (G7); `bootstrapAtR_of_crash`'s `hM`, `hD`; `NewServer.specC`'s two premises.
Definitions added, not yet in a contract: `srvFilesCHA` (etcd-grove-03's, verbatim), `srvFilesRA`, `walFilesRT`.

**What's left, in order** (the coordinator's order):
1. G7 case 1: `Finalize.spec`'s `beExist = false` arm at data `∅` (fold into the canonical spec; re-prove).
2. Restate both contracts and thread them (`bootstrapAtR`, its two lemmas, `NewServerR`, `NewServerCrash`):
   the files `srvFilesRA … a` (graceful) / the crash contract's with `walFilesRT` (an `srvFilesRTA`, to define),
   the area share `∃ qp, walAreaHeld a qp`, `a` the last binder of each case (etcd-grove-03's shape @47e5f64af9),
   `srvTermPos γ.cl` by `srvTermPos_of_cluster.law` (a `?`-callee in `NewServerR`), `snapOpensOk` in case 2.
   The S4-A callees (`bootstrapBackend`, `recoverSnapshot`) take `walFilesR`: weaken them to `walFilesRT` for the
   crash contract (their proofs use not-torn only through VSE's post; see (W)). Producers: the images carry only
   `srvFilesCH` (`walFilesC`): `StopShutdown` must give `walFilesR` (cut 0, not torn) and the area share; record
   what etcd-grove-03's crash image must give (`walFilesRT`, the share, `M = ∅`, `D ≠ ∅` in the window).
3. The non-torn `haveWAL` proof of `bootstrap` (both crash cases), over the canonical specs, the freshness of the
   new storage key taken as a premise (from `M = ∅` here; from the deferred `memStorMeta` witness for the graceful
   contract later). Then retire `bootstrapCrashContract.law` (tcb-baseline, collections) and link.
4. (W) cleared by the WAL owner (#15 7363537826; nobody else edits ValidSnapshotEntries/the read path): strengthen
   VSE's canonical torn post: the list consists of snapshot records of the synced history. Their checks: (a) use
   W1's `Typ89` invariant (bytes 8-9 a writer's type or zero), not CRC alone, so a torn region never decodes as a
   type-4 record; (b) after `Repair` truncates the list is unchanged (snapshot records sit before the cut): the post
   must hold for both reads of `openWALFromSnapshot`'s retry.
5. (S): the crash contract's pre takes the snapshot directory's handle and `walDanglingValid` (separate conjuncts);
   the dangling-snapshot arm folds into `recoverSnapshot`'s/`bootstrapBackend`'s canonical specs, ending at
   `openWALFromSnapshot`'s `Fatal` via `walFilesSnapT`'s torn disjunct.
6. F1 (discharges G3's `?`), when scheduled.
7. AR-10 graceful (the `memStorMeta`-return route), then `bootstrap.wp_proofRestart` from the same core proof.

**etcd-grove-03's third case** (backend ahead of the WAL's commit, `catchUpWithBackend`; not started, awaiting the
coordinator): `catchUpWithBackend` (`bootstrap.go:760-822`) is proved only in its no-write case
(`bootstrappedWAL__catchUpWithBackend.lean`, 126 lines). The third case needs its two writing branches proved
(`ReadConsistentIndexRaftTerm`, the `inLog` read of `ents`, `Save`+`Sync` on the handle `openWALFromSnapshot`
returns; or `buildConfStateFromV3store`, `SaveSnapshot`+`Save`+`Sync`+`Close` and a second `openWALFromSnapshot` at
the new snapshot), the WAL handle's write specs at the reopened handle, `wal.restartOk` at the boot fix's records
`σ'` (sealed; producible after writes: `notes/keepguard-optD/t10-t4-impact.md` §3 item 7), and the raft ghost move
`raftState S → S'` at the durable point (a new raft law, §3 item 4, an API change), with the image's term row
(§3 item 3). Estimate: the largest single piece of S5 (roughly the non-torn `haveWAL` proof again, plus a raft API
law); it fits after item 3 (it reuses that proof's state at `catchUpWithBackend`) and before (W)/(S).
