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

### `NewServer.specC` without `#HbootC`; the interim law deleted (2026-12-03, twelfth session; approved, coordinator-E #50 7370266248, etcd-grove-03 7370252236)

- `NewServer.specC` (`Spec/.../etcdserver/NewServerCrash.lean`). Before: pre `… ∗ "#HbootC" ∷ bootstrapCrashContract cfg U
  γ id N dir ∗ "#HbootG" ∷ bootstrapRestartContract cfg U γ id N dir ∗ …`, no premise on the deployment's names. After: no
  `#HbootC`; nine pure premises more (after `(uint.nat i < σ.b → D ≠ ∅)`), the deleted law's at `ps := γ.vs`: `γ.vs =
  bootGo.ps U cfg.InitialClusterToken' → γ.vs ≠ [] → γ.vs.Nodup → W64 0 ∉ γ.vs → id ∈ γ.vs → srvBootLogOk γ.vs γ.boot →
  id = bootGo.id cfg U → bootGo.idRaftOk cfg U → (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs =
  some (dir f)) →`. `#HbootG` (the graceful contract, for the graceful-image case) unchanged. Imports `BootValues`.
- `NewServer.wp_proofC` (`Proof/.../NewServerCrash.lean`): one hypothesis more, `hCC : ∀ [MemStorReg GF],
  bootstrap.specCrashContract` (the server Link's `wp_bootstrapCrashContract`); it makes `#HbootC` from `#Hpkg` (with
  `ReceiptBoundLe GF (2^60)` from `receiptBound GF ≤ 2^48`). The graceful case as before; the WIP `sorry` (the non-graceful
  images) as before, now with `#HbootC` in its context.
- **Not linked** (a deviation from the decision's "it rests on `h_tornObl` through its server Link entry"): `wp_proofC`
  still has its WIP `sorry`, and no `Link` passes it (its docstring: no exported result reaches it). A Link entry
  (`etcdserver_NewServer+C: … etcdserver_bootstrap+CrashContract`) would make the `sorry` reach an exported result (a
  trust-base change: `etc/tcb-baseline.txt`'s `sorry` lines), so it is left to the coordinator.
- `bootstrapCrashContract.law` (`CrashInterim.lean`) deleted (its docstring with it): no users (grep; in no
  `etc/tcb-baseline.txt` or collection line: an `abbrev`). The file header says where the contract comes from now.
- Ledger: `notes/specs-only/ledger.md`, 2026-12-03.

### G14 applied (2026-12-03, twelfth session; the coordinator's decision) and the contract assembled

- `bootstrapCrashContract.recover` (`InvCrashImage.lean`), the second case only. Before: pure premise `⌜uint.nat i < σ.b ∧
  uint.nat j = σ.b ∧ backend.dget D meta ciKeyBytes = encMeta i ∧ walReadFacts σ ∧ …⌝ -∗ (image at j, Ls, Ds) -∗ (⌜j = 0⌝ ∨
  srvCIPair γ.cl j (metaTermOf Ds)) -∗ {{…}}`. After: `⌜uint.nat i < σ.b ∧ uint.nat j = σ.b ∧ metaIs D (i, metaTermOf D) ∧
  walReadFacts σ ∧ …⌝ -∗ (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗ (image at j, Ls, Ds) -∗ (⌜j = 0⌝ ∨ …) -∗ {{…}}`
  (`metaIs D (i, _)` implies the old conjunct, `.1`; the new wand mirrors case 1's at `D`, placed before the image as in
  the core's statement). Docstring paragraph (G14): the Go path (`OpenBackend` with the hooks, `UnsafeReadConsistentIndex`'s
  `binary.BigEndian.Uint64` on a short `term` value) and that reachable images carry both (`srvCrashImageAt`'s `imageRestAt`,
  `imageRestAt_metaIs`, and its pair row).
- **A false statement found and fixed** (the same class as AR-11): as stated, the second case promised a safe run on a `D`
  at `i ≠ 0` whose `term` value is shorter than 8 bytes, where Go panics. **In no trust base**: `bootstrapCrashContract.law`
  is an `abbrev` with no users (no axiom, no `sorry`, no baseline entry), and the contract is otherwise only
  `NewServer.specC`'s premise `#HbootC`, so no proved result rested on the false case.
- The core's second case (`bootstrap.specRestartRecoverAt`) unchanged (its docstring now says the contract carries G14's two
  premises). Users of the contract: `bootstrapCrashContract_persistent` (unchanged proof), `CrashInterim`'s law (unchanged
  text), `NewServer.specC` (unchanged).
- Assembly (`Spec/.../bootstrapRestartBranch.lean`): `bootstrapCrashContract.recover_of_core` (from
  `bootstrap.specRestartRecoverT`, as `kept_of_core`), `bootstrapCrashContract_of_core : [ReceiptBoundLe GF (2^60)] →
  specRestartBranchT → specRestartRecoverT → (the law's premises) → isPkgInit etcdserver ⊢ bootstrapCrashContract …`, and
  `bootstrap.specCrashContract : Prop` (the law's statement with `isPkgInit` for `emp`, `∀ [ReceiptBoundLe …]` inside);
  proved by `bootstrap.wp_proofCrashContract` (`Proof/.../bootstrapRestartBranch.lean`) over the core's two cases.
- Server Link (`etc/link-lean-first-server.txt`): `etcdserver_bootstrap+CrashContract: etcdserver_bootstrap+RestartBranchT
  etcdserver_bootstrap+RestartRecoverT`, giving `wp_bootstrapCrashContract [MemStorReg GF] : bootstrap.specCrashContract`,
  a linked result resting on `h_tornObl` and the decided pending entries (`h_touchExisting`, `h_walExistFiles`,
  `h_walUnsavedFiles`, `h_walReopenSrv`, `bootstrapWALFromSnapshot`, `bootstrapWalDirWriteable`, `bootClusterRowsR`,
  `bootClusterImageR`, `ConfState.String`, and the Link's earlier pending entries).

### G14 (found 2026-12-03, eleventh session): case 2 holds nothing of the old backend's meta term and pair (reported; applied in the twelfth session, above)

`bootstrapBackend.spec`'s restart arm (and `specRestartAt Fw`) takes, for the data `D` the backend's name holds,
`metaIs D m0` (the consistent index **and** the term key at `m0`) and `⌜m0.1 = 0⌝ ∨ □ srvCIPair cl m0.1 m0.2`,
unconditionally: `bootstrapBackend` opens the old backend (`OpenBackend` with the hooks, whose batch-lock resource is
`metaTMR cl`; "restore consistentIndex" loads the stored pair through `UnsafeReadConsistentIndex`) before
`recoverSnapshot` replaces it. The crash contract's second case gives of `D` only `dget D meta ciKeyBytes = encMeta i`:
no term key, no pair. So the core's second case cannot be met from the contract as stated, and the case is **false of
Go** as stated: a `D` at `i ≠ 0` whose term value is shorter than 8 bytes makes `UnsafeReadConsistentIndex`
(`schema/cindex.go:39-51`, `binary.BigEndian.Uint64`) panic during `bootstrapBackend`, while the contract promises a
safe run (outside reachable images: the crash image's producer has both facts, `srvCrashImageAt`'s `imageRestAt … i …
D` and its pair row `⌜i = 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)`). Proposed: the second case's pure premise replaces
`dget D … ciKeyBytes = encMeta i` by `metaIs D (i, metaTermOf D)` (which implies it) and the case takes the wand
premise `(⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗` (as case 1's at `D`); the producer gives both from
`imageRestAt_metaIs` and the image's row. Alternative (not proposed): weaken `bootstrapBackend.spec` to take `D`'s pair
only on the skip arm, which its proof cannot meet (the open's hooks need the pair whatever the branch). The core's
second case (`bootstrap.specRestartRecoverAt`) takes the two as premises meanwhile.

### G13 applied (2026-12-03, eleventh session; the coordinator's decision)

- `bootstrapCrashContract`, first case only (the second needs none: `i < σ.b ≤ σ.commit`). Before: `⌜… ∧ γ.cl.bootLen ≤
  uint.nat i ∧ bootCfgOk cfg ∧ …⌝`. After: `⌜… ∧ γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen ∧ bootCfgOk cfg ∧ …⌝`;
  docstring paragraph (G13): true of every reachable state (each cluster boots with at least one member;
  `srvRaftLogInv_bootLen_pos`, which the crash image's producer holds). Threading: nothing else changes (the law's
  conclusion is the contract; `NewServer.specC` passes `#HbootC` through, and has `#Hsrl` for its eventual use).

### The crash contract's two cases as definitions (2026-12-03, eleventh session; no change of meaning)

- Before: `bootstrapCrashContract … := iprop((□ ∀ … case 1 …) ∗ (□ ∀ … case 2 …))`. After: `bootstrapCrashContract.kept
  … := iprop(□ ∀ … case 1 …)`, `bootstrapCrashContract.recover … := iprop(□ ∀ … case 2 …)` (the texts verbatim) and
  `bootstrapCrashContract … := iprop(bootstrapCrashContract.kept … ∗ bootstrapCrashContract.recover …)`; the docstring
  stays on `bootstrapCrashContract`. So the first case is assembled alone while the second waits for G14. Users:
  `bootstrapCrashContract_persistent` (`NewServerRAt.lean`) unfolds the three.

### The core's second case and the first case's assembly (2026-12-03, eleventh session)

- `bootstrap.specRestartRecoverAt (Fw)` (`Spec/.../bootstrapRestartBranch.lean`): the contract's second case word for
  word at `Fw`, the interim law's premises, and G14's two premises; proved by `bootstrap.wp_proofRestartRecoverAt`
  (case 1's proof with `bootstrapBackend`'s recovery arm; `j = σ.base.index'` substituted; `R'` returned). Instances
  `specRestartRecover` (`walFilesR`, from `bootstrapBackend.spec`), `specRestartRecoverT` and `specRestartBranchT`
  (`walFilesRT`, from `bootstrapBackend.tornObl`), proved by `wp_proofRestartRecover`, `…RecoverT`, `…BranchT`.
- `bootstrapCrashContract.kept_of_core` (same Spec file): `[ReceiptBoundLe GF (2^60)] → bootstrap.specRestartBranchT →
  (the interim law's premises) → isPkgInit etcdserver ⊢ bootstrapCrashContract.kept cfg U γ id N dir`.
- Server Link: `?(h_tornObl : bootstrapBackend.tornObl)` and `wp_bootstrapRestartRecover`, `wp_bootstrapRestartBranchT`,
  `wp_bootstrapRestartRecoverT` (the latter two over `=h_tornObl` in place of `etcdserver_bootstrapBackend`).

### G12 decided: option (a), `bootClusterImageR.spec` (2026-12-03, tenth session; the coordinator's decision)

- Before: no source for step 20's `membership.clusterImageOk bc.cl' (withMemBkts (rbData d.P D)) mem'` (G12 above).
  After: a named `?` law, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterImageR.lean`, `bootClusterImageR.spec : Prop`:
  for `c cfg id cid γk boot i L D P ps`, `γk.c0 = 0 → imageRestAt γk boot i L D → (the rest model's members are the boot
  log's, with their peer URLs) → srvBootLogOk ps boot → id ∈ ps → clusterVerLogOk L → P.has membersBI → P.has
  membersRemovedBI → P.has clusterBI → clusterBuiltR c cfg id cid ⊢ clusterBuiltR c cfg id cid ∗ ⌜clusterImageOk c
  (schema.withMemBkts (rbData P D)) (restModel 0 boot L).mem⌝`. Its docstring says why Go meets it and that it is
  discharged once `memBucketsOk` is defined over the buckets (R-B1/B6/B7, branch `recover-proof/2026-12-03`). Linked as
  pending (`etcdserver_bootClusterImageR: ?`, a hypothesis of `wp_bootstrapRestartBranch`).

### `bootstrapSnapshot.spec`'s `DirFits` only at a first start: confirmed (2026-12-03, tenth session; the coordinator)

- As recorded above (ninth session): before `Fs.DirFits cfg.DataDir' → …`, after `(fresh = true → Fs.DirFits
  cfg.DataDir') → cfg.DataDir'.length < 2 ^ 60 → …`. The core uses it at `fresh = false` with `dataDir_len_of_walDir`.

### The core's spec renamed, and G13 (2026-12-03, tenth session; G13 reported)

- `bootstrap.specRestartBranch (Fw)` renamed `bootstrap.specRestartBranchAt (Fw)`; `bootstrap.specRestartBranch : Prop :=
  bootstrap.specRestartBranchAt walFilesR` (a `Prop`, for the server's Link).
- **G13** (found writing step 6): the probes' leaves (`wal.Exist.wp_filesFw`, `wal.Unsaved.wp_filesFw`,
  `RestartWalProbe.lean`) need `0 < σ.commit` (`walFilesFactsC_not_blank`: files at commit `0` may be blank, and then
  `Exist` answers `false`). The contract's case 1 has `γ.cl.bootLen ≤ σ.commit` but nothing makes `γ.cl.bootLen`
  positive (`Cluster.bootLen` is raft's, sealed; `SrvRaft` ties `γ.boot` to `ps`, not to `γ.cl.bootLen`). Before: the
  core's premises as the interim law's. After: one premise more, `0 < γ.cl.bootLen` (beside `srvBootLogOk`), from which
  the proof takes `0 < σ.commit`. Callers with the server's raft invariant have it (`srvRaftLogInv_bootLen_pos`); the
  crash contract (`bootstrapCrashContract.law`, `CrashInterim.lean`) does not carry it, so **the assembly needs a contract
  conjunct (or a fact tying `γ.cl.bootLen` to `γ.boot`): reported, not changed** (the rules: a new contract conjunct
  stops for a decision).

### G11 applied (2026-12-03, ninth session; approved by the coordinator)

- `bootstrapWalDirWriteable.spec` (G9's `?` law). Before: post `walFilesRT a id cid σ Hs ∗ walAreaHeld a qp`. After:
  `fmtErrorOkOrNil err ∗ walFilesRT a id cid σ Hs ∗ walAreaHeld a qp` (what `fileutil.IsDirWriteable.spec` gives; the
  header says so). Not yet linked (no user); built (VM exit 0).

### `bootstrapSnapshot.spec`: `DirFits` only at a first start (2026-12-03, ninth session; a weakening, re-proved)

- Found writing step 4: `bootstrapSnapshot.spec` took `Fs.DirFits cfg.DataDir'` in both arms, and a restart has no source
  for it (the crash contract carries the data directory only through `srvRestartDirs`, whose `restartDir` states
  `d.length < 2^60` inside `onFs`; the WAL area's `a.fits : DirFits a.dir` is of `srvWalDirOf dd = walBase ++ dd.drop 21
  ++ "/wal"`, which does not give `dd`'s window property). The restart arm's proof used it only for `DataDir`'s length
  (`MemberDir()`/`SnapDir()`'s premise).
- Before: `∀ cfg fresh, Fs.DirFits cfg.DataDir' → {{…}}`. After: `∀ cfg fresh, (fresh = true → Fs.DirFits cfg.DataDir') →
  cfg.DataDir'.length < 2 ^ 60 → {{…}}`. The proof: the restart arm takes the length, the first-start arm `Hfits rfl`;
  `bootstrap.wp_proof` passes `(fun _ => Hfits) Hlen`. The core gets the length from `a.fits` (`len dd ≤ len a.dir + 2`).
  Built (VM exit 0): `bootstrapSnapshot`, `bootstrap`, the server `Link`.

### G12 (found 2026-12-03, ninth session): step 20's `clusterImageOk` of the restart's new cluster has no source (reported)

`Finalize.spec`'s restart arm takes `membership.clusterImageOk bc.cl' (withMemBkts (rbData d.P D)) mem'`, i.e. the opaque
`membership.memBucketsOk c mem' …` (`InvRest.lean:666`) at the cluster `c = bc.cl'` that `bootstrapCluster` has just
allocated (`clusterBuiltR`: raw fields, no members, no `isRaftCluster`). The opaque depends on `c` (its local member is
among the image's members), so a pure fact of it is produced only by an axiom about `c`: the one there is,
`membership.clusterImageOk_restModel.wp_proof`, needs `isRaftCluster c`, `clusterMem c mem` with `mem` at the rest model's
ids (the new cluster has none until `Recover`) and `srvRLogLb γ L'` at `ServerRaftNames` (the contract holds no raft
ghost state), so it does not apply before `Finalize`. The planned route (`clusterImageOk_of_bkRestAt`) moves the fact
from the rest model's buckets to the image's but needs it at the model first. Nothing in the crash contract, the callee
posts or the decided laws gives it: steps 20-28 cannot be proved as stated. Options: (a) a named `?` law, the restart's
analogue of the image tie: on the cluster `bootstrapCluster` built at the WAL metadata's `id`, an image `imageRestAt γk
boot i L D` with the contract's static membership, `id ∈ ps` and `clusterVerLogOk L`, `clusterBuiltR c cfg id cid ⊢
clusterBuiltR c cfg id cid ∗ ⌜clusterImageOk c (withMemBkts (rbData P D)) (restModel 0 boot L).mem⌝` (true of Go by
`memBucketsOk`'s meaning: the buckets are the rest model's, which decode to its members, the local member `id` among
them, the version accepted); (b) restate `memBucketsOk` without `c` (its local member as an id argument), a trusted
text change, so `clusterImageOk_restModel`'s facts become reusable at the new cluster; (c) a contract conjunct. Proposed:
(a). Not changed.

### A1-A3 decided (2026-12-03, eighth session; the coordinator's decisions on the seventh session's gaps)

- **A1: the WAL area's pure facts go into `walAreaHeld`** (S5's own definition, `OpenWalDefs.lean`), not a contract
  conjunct. Before: `walAreaHeld a qp := walAreaOk … ∗ osPathS a.R a.r (own qp) a.jr ∗ walAreaRes a.jr ∗ osCallPerm
  (callKey a.R a.r) ½`. After: the same `∗ ⌜walAreaFacts a⌝`, with `walAreaFacts a := WalFs.InArea a.r a.dir go!"wal" ∧
  cleanAbsPath a.r ∧ Fs.PathFits a.dir` (new) and `walAreaHeld_facts : walAreaHeld a qp ⊢ walAreaHeld a qp ∗
  ⌜walAreaFacts a⌝`. The callees keep their premises (the core derives them). Users re-checked: the three proofs that
  open the share (`RestartSnaps`' two `specFiles*_of_spec`, `RestartWalProbe`'s two probes, `openWALFromSnapshot`)
  carry the fact through; nothing produces `walAreaHeld` yet (the crash image's producer will, from `walAreaFresh`,
  which states the same facts). Built (VM exit 0): those, `recoverSnapshot`, `bootstrapWALFromSnapshot`,
  `bootstrapBackend`, `BootRestartFs`, `BootRestartR`, `WalReopenLaw`, `CrashInterim`, `NewServerCrash`,
  `bootstrapBackendRestartAt`, `bootstrapWalDirWriteable`.
- **A2: `fileutil.TouchDirAll.specExisting` at the file-system instances is a `?` entry** of the server Link (L1's reason).
- **A3: the assembly takes `[ReceiptBoundLe GF (2^60)]` as an instance binder** (callers derive it from `2^48`,
  `NewServerR.lean:1004`).

### The leaves of steps 16 and 22-27 (2026-12-03, eighth session; defs, built)

- `BootRestartWal.lean`: `bootRestart.walFromSnap_wp`, step 16 whole: from `bootstrapBackend`'s restart post (the
  snapshot `ownSnapCC … ⟨none, some ⟨co, base⟩, []⟩`, `bootBackendRowsR`, `bootBackendNew`), the files `walFilesRT`, the
  area's share and `γA.m0.1 ≤ σ.hs.Commit'`, `bootstrapWALFromSnapshot.spec`'s post with the rows at the files' term
  (`bootBackendRowsRAt … σ.hs.Term'`) and `bootBackendNew` back. The reader's slot is borrowed from `bootBackendNew`
  (`bootBackendNew_metaSlot`: one of the `rdSlotsN` tokens and one `rdOpen` share of `bootLeft`'s `bOpen 1`), the
  meta reads gated (`bootMetaAt_gate` at `Hthr`'s window state), the view opened (`pureMeta_open_le`), the pair
  predicate carried up from term `0` (`srvCIP_rt0_mono`), `rtMax 0 t = t` (`rtMax_zero_left`).
- `BootRestartSnap.lean`: the snapshot store (`snapCC_meta_open`, `smCC_setCS`, `csOptCC_of_ownCSM`, `snapArg_of_cc`:
  `ownSnapCC` at the fresh conf state ⊢ `snapArg … (walSnapCS σ cc.model)`), and the read entries for `bootstrapRaft`
  (`entsPtsZ_of_walEntsIn`: `esl ↦*□ esL ∗ walEntsIn walSrvP esL σr.ents ⊢ entsPtsZ true esl □ σ.ents`, from
  `walReadAllOk` (`walReadAllOk_ents_mem`), protobuf's round trip (`entryEncC_entBytes`) and `walEntsSizedW` (below)).

### G10 (found 2026-12-03, eighth session; approved by the coordinator the same day, applied): the read entries' size needs `ufWire` in `walEntsSized`

**Applied (2026-12-03), in place (one predicate, no twin):**
- Before: `walEntsSized H := ∀ hs es, save hs es ∈ H.map toM → ∀ e ∈ es, ∃ c, e = walEntW c ∧ entSizeOk c`.
- After: `… ∃ c, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c` (`WalRecs.lean`). Producers
  `walRecs_saveAU`/`walHistH_saveAU` give `(hc c hcm).1`; `walEntsSized_take` unchanged; the draft twin
  `walEntsSizedW` (`BootRestartSnap.lean`) removed, `entsPtsZ_of_walEntsIn` takes `walEntsSized`. No part copies
  `WalRecs` (none under `*/Proof`). Built: `WalRecs`, `WalRecsH`, `WalRecsCrash`, `WalRecsHGen`, `OpenWalDefs`,
  `BootRestartSnap`, then every leaf of `etc/importers.py --leaves` of `WalRecs.lean` (65 modules but the three
  `notes.*`, not a Lake target), the server Link and the WAL Link.

The finding, as reported:

`bootstrapRaft.spec`'s WAL arm takes the entries sized (`entsPtsZ true bw.ents' edq σ.ents`: each object a content
with `entSizeOk`, for `memStorRestarted`'s sized storage). `bootstrapWALFromSnapshot` returns them as `walEntsIn
walSrvP esL σr.ents` (`walEntInW`: a content `c` at the object, `e = walEntW c`, `ufWire c.uf`, `entrySize c < 2^48`:
no `entSizeOk`). The files' facts say every `Save` record's entry is `walEntW c'` with `entSizeOk c'`
(`walEntsSized`, `WalRecs.lean:110`), and the read's entries are those (`walReadAllOk_ents_mem`), so `entryEncC c =
entryEncC c'`. The sizes transfer only if both contents' unknown fields are valid (`entryEncC_entBytes`, by
`Wire.decode_encode`); `walEntsSized` does not give `ufWire c'.uf`. Without it the bound is lost (a `c'` whose
unknown fields hold known-field records decodes into a `c` with up to twice the bytes). **Proposed:** `walEntsSized`
states `∃ c, e = walEntW c ∧ ufWire entrySchema c.uf ∧ entSizeOk c` (= `walEntsSizedW`, `BootRestartSnap.lean`). Its two
producers, `walRecs_saveAU` (`WalRecs.lean:369`) and `walHistH_saveAU` (`WalRecsH.lean:189`), have `ufWire` in their
`hc`; `walEntsSized_take` is unchanged. It strengthens a pure fact inside `walFilesC`/`walRecs`/`walHistH`, which the
restart contracts' files name, so the crash image's producer must give it too (from the same `Save`s). Not done: a
change to what the contracts' preconditions mean.

### G11 (found 2026-12-03, eighth session): step 14's error path needs `fmtErrorOkOrNil err` from G9's law (reported, not changed)

On `IsDirWriteable(cfg.WALDir())`'s error, Go returns `fmt.Errorf("cannot write to WAL directory: %w", err)`
(`bootstrap.go`, step 14). `fmt.Errorf.spec`'s `fmt.argsOk` for `%w` needs `fmtErrorOkOrNil err`
(`fmt.argOkAt_of_fmtErrorOkOrNil`, as `bootstrapClusterWithWAL`'s proof does for the member directory). The `?` law
`bootstrapWalDirWriteable.spec` (G9, `Spec/.../etcdserver/bootstrapWalDirWriteable.lean`) returns only `walFilesRT ∗
walAreaHeld`, nothing on `err`, so the core cannot pass the error path. **Proposed:** its post `fmtErrorOkOrNil err ∗
walFilesRT a id cid σ Hs ∗ walAreaHeld a qp`. That is what `fileutil.IsDirWriteable.spec` already gives (its post's first
conjunct), so the law's eventual proof (from the generic spec at the WAL area's directory) is not harder. Not done: a
change to a `?` law's text.

### Sortedness: the crash law takes `γ.vs = bootGo.ps` (2026-12-03, sixth session; the coordinator's decision)

- `bootstrapCrashContract.law` (`CrashInterim.lean`). Before: `… → γ.vs = ps → ps ≠ [] → ps.Nodup → …`. After: `… →
  γ.vs = ps → γ.vs = bootGo.ps U cfg.InitialClusterToken' → ps ≠ [] → ps.Nodup → …` (alongside, as
  `bootstrap.specRestart`; sorted by `BootParts`' `bootGo.ps_sorted`/`ps_lt`, with `ps.Nodup` strictly). No new
  sortedness premise. The contract is unchanged.
- **Consumer check:** nothing on this branch produces the law's premises (nothing calls `NewServer.specC`; the law is
  used by nothing yet). A caller of `specC` gets `id = bootGo.id cfg U` (B3) from the same `bootstrap.spec` premise list
  that has `γ.vs = bootGo.ps U token` (`bootstrap.specRestart`'s), so the source is the one B3 already threads.

### `Finalize` leaves the tracked buckets idle (2026-12-03, sixth session; a proved spec, no trust change)

- Found in the core's inventory: step 23 (`buildConfStateFromV3store`, after `Finalize`) needs the membership buckets
  idle (`rbOwnIn d.γB memberBkts`), but `bootstrappedCluster.Finalize.spec`'s post gave only `backend.newPostK` (its
  `rbOwn`: pending flags), although both arms of the proof hold `rbOwnIn` at the end.
- Before: post `backend.newPostK d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D)`. After: `bootNewPostIn …`
  (same arguments; `BootFinalizeR.lean`): `newPostKM … none`'s rows with `rbOwnIn γ (fun _ => True) (rbData P D)` for
  `rbOwn`; `bootNewPostIn_newPostK` forgets it. `Finalize.spec_fresh` keeps `newPostK` (the first start unchanged).
  Bounds: `bootNewPostIn` restates `newPostK`'s slots, a decl-scoped `stock` entry in `etc/bounds-allow.txt`.
- Also: the first draft of the sortedness commit added `bootGo.ps_sorted` to `BootBuild.lean`, clashing with
  `BootParts`' (caught when `bootstrapNewClusterNoWAL` imported both); removed.

### The leaves (2026-12-03, sixth session): `BootRestartR.lean` (defs, built)

- `walFilesRT_walFilesSnapT`: `walFilesRT a id cid σ Hs ⊢ walFilesSnapT a id cid σ Hs (basePair σ)` (cut 0).
- `v3ConfStateIs_of_keys` (pure): from `membership.membersDecode bk`, the `members` bucket of `D` equal to `bk`'s, and
  the read's `keys` (`k ∈ keys ↔ membersOfBk` has `k`, `keys.Nodup`), `v3ConfStateIs D (ConfStateM.mk (keys.filter
  (!learnerOfBk bk ·)) (keys.filter (learnerOfBk bk)) [] [] false)`; via `membership.membersOf_decode` (existing axiom),
  members listed by `Classical.choice` over the bucket's `toList`. `membersDecode_of_image`: an image's data decodes.
- `csOwn_of_struct`: the alloc'd `ConfState{Voters, Learners}` with its slices ⊢ `ownCSM p (own 1) ⟨vs, ls, [], [], false⟩`.
- `bootBackendRowsRAt` (= `bootBackendRowsR` at a raft term `t`; `bootBackendRowsR_at` at `0`), and
  `bootOkR_of_parts`: the parts ⊢ `|==> bootOkR cfg γ id N dir σ Hs i L D M b`, the registration by
  `memStorReg_register` under the key-freshness premise `M !! bv.storage' = none`.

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

**AR-10 graceful, done (2026-12-03, branch `ar10-graceful/2026-12-03`, upamanyus worker fd2397cc; ledger
2026-12-03).** Simpler than the route below: the `initialState` cell is in no invariant (`memStorMeta` is not
handed to the raft loop: `NodeStart` returns it and `NewServer` dropped it), so neither the loop nor `rnStopImage`
changes. `memStorCells M` (`MemstorageInstance.lean`) holds the registered storages' cells; the stop slot keeps
them beside the registry (`srvStop.imagePart`), the graceful stop frames them into `srvDiskImageAt`'s new row, the
restart inserts its storage's cell (`bootOkR`'s `HMn`), and the cores take them in place of `M = ∅`
(`bootRaftBuiltR_fresh`). **Next (3), retiring `bootstrap.wp_proofRestart`** (94365971's design, #50 7389134989):
`bootstrapRestartContract`'s pre becomes `bootstrapCrashContract.kept`'s (`srvFilesRTA` at a named area,
`walAreaHeld`, `srvTermPos`, `srvRestartDirs`, the snapshot handle with its counter), the core instantiated at
`nt = false` with kept's `Fw`/`Ph`/`Tk`, and the graceful image carries those rows (`walAreaHeld` and
`srvRestartDirs` kept through `bootOkR` and the run to the stop; `d.cut = 0` from the producer): etcd-grove-03's
image design, to be confirmed by 03.

### Retiring `bootstrap.wp_proofRestart`: the graceful image's rows (branch `ar10-rows/2026-12-03`, upamanyus worker fd2397cc; handoff, 2026-12-03 21:15Z)

**Design** (94365971, #50 7389134989; coordinator-E OK 7391515618; 03 7392377155): `bootstrapRestartContract`'s pre
becomes `bootstrapCrashContract.kept`'s (`srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
srvRestartDirs dd ∗ (∃ γd γm c, ⌜γ.snapLoc id = some γd ∧ c ≤ i + 1⌝ ∗ snapDirInvH … ∗ monoNatAuthOwn γm 1 c)`), the
core used at `nt = false` with kept's `Fw`/`Ph`/`Tk` (no not-torn needed), `bootstrapRestartContract_of_core` as
`kept_of_core`, the axiom deleted. The graceful image carries the rows:
- **files at a named area**, 03's exact form: `(∃ (Hs : WalHist) (a : WalA GF), srvFilesCHA dd id σ Hs D a ∗ P a ∗ …)`
  (`P` the crash image's slot, default `fun _ => emp`; may be left out now, 03 adds it at their merge);
- **`∃ qp, walAreaHeld a qp`**, its own conjunct beside `P a` (not in `P`: it holds in both images);
- **`srvRestartDirs dd`**, a new row;
- **`d.cut = 0`** (nothing purged), ours (03: edit `WalRecsH.lean`'s `walHistH`/`walFilesAt`, a separate commit);
- `srvTermPos` needs no row (`srvTermPos_of_cluster.law`; `NewServerR` takes it as one more hypothesis);
- the snapshot handle's counter bound `c ≤ i + 1`: check at the stop (`snapRowB2` with `wal.stopImage`'s `σ.b ≤ i`).

**Done** (`033d1e6942`, VM green): `walAreaFacts`/`walAreaHeld` moved to `storage/WalAreaFresh.lean` (+ `walAreaFreshA_ok`,
`walAreaHeld_intro`); the `?` law `wal.Create.specSrv` gives the area's pieces back (coordinator-E's explicit OK
7391591173, with a fresh `axiom` look required before landing, aimed at whether a boot-time reader could use the
returned pieces to derive a fact about the files); `bootstrapNewWAL` assembles `walAreaHeld h.toWalA 1`; `wal.bootOk`
carries it (`bootOk_startK` returns it).

**Done next (option A, coordinator-E #50 7392699907; 94365971 7392701743).** The approved shapes left the restart's share at the image's area `a`, but the keep slot is at `γrn.wal.h.toWalA`, and `wal.restartOk` hides its handle: no tie. So `wal.restartOk`'s `∃ h` carries `∃ qp, walAreaHeld h.toWalA qp` (as `wal.bootOk`; `restartOk_startK`/`_startRK` return it), the law gains `InArea`/`cleanAbsPath` (post text unchanged), `okR` passes them, the cores' posts, `bootOkR` and the contract's post stay; the contract (both cases) and `bootstrapAtR` take `srvFilesCHA … a ∗ (∃ qp, walAreaHeld a qp)` at a new `∀ a`; `srvStop.imagePart` keeps the share; `srvDiskImageAt`'s files row is at a named area with it; `srvCrashImageAt_disk` takes it as a premise wand (`∀ Hs a, srvFilesCHA … a -∗ |={E}=> srvFilesCHA … a ∗ ∃ qp, walAreaHeld a qp`), supplied by a second WIP `sorry` in the unlinked `NewServer.wp_proofC`. The plan as it stood:

**Done next: the restart directories (`srvRestartDirs`; coordinator-E #50 7394149881, plan 7394096936).** `bootOk` and `bootOkR` carry `"HrDirs" ∷ srvRestartDirs cfg.DataDir'` (the two definitions moved to `InvBoot.lean`). Restart: the cores keep the data directory's probe (`TouchDirAll(DataDir)`'s `memberProbe` with its above-root invariant, `bootFs.restartDir_of_probe`) and the member directory's (`bootstrapCluster`'s restart post returns it) and hand both to `bootRestart.okR`/`bootOkR_of_parts`. First start: the data directory and the member directory share one call key (one root), and `bootFs.dirFresh` holds it whole for `bootstrapSnapshot`'s `TouchDirAll(snap)`, so the `?` law `bootFs.touchMember.law` gives back only `bootFs.dataLeft` (a spine fraction and the `.touch` claim, no call permission); `bootstrapSnapshot.spec`'s fresh arm (proved, re-proved) takes it (lend) and returns `srvRestartDirs`: half the member directory's spine and call permission kept before the snapshot directory is carved, the member's `.touch` split off its names, a quarter of the key converted to the data directory's (`osCallPerm_unchild`, after `Fs.wp_osSharedAgree` equates the two roots). The stop slot keeps the row, `srvDiskImageAt` has it after its files row, `bootstrapRestartContract` (both cases) and `bootstrapAtR` take it, `srvCrashImageAt_disk` takes `|={E}=> srvRestartDirs dd` (03's `srvCrashRows_restartDirs`), supplied in `NewServer.wp_proofC`'s existing labelled `sorry` block.

**Next, in one go** (else a statement claims something false): `wal.Reopen.specSrv.law` (a `?` law, OK'd) gives the
area's pieces back (path, `walAreaRes`, half call permission: `walReopened` keeps the half, `wal.restartOk` lacks it);
`bootRestart.okR` and the cores' success disjunct return `walAreaHeld a qp`; `bootstrapRestartContract`'s pre/post take
and give it; `srvStop.imagePart` keeps `∃ qp, walAreaHeld γrn.wal.h.toWalA qp` (fresh: `NewServer`'s `bootOk_startK`
gives it, `Hrnν : γrn.wal.h = hw`; restart: the contract's post); `StopShutdown` frames it into the image's new row.

**Done: nothing purged (`d.cut = 0`; step 3, 2026-12-03, branch `ar10-cut/2026-12-03`).** `walHistH` and `walRecs`
carry `d.cut = 0` (their pure conjunct's last); the AU lemmas keep it (`Save`/`SaveSnap`/`Release`/`Close` change
`H`/`unl` only), `walHistH_crash` gives it back; `walFilesAt` carries it (from `walHistH_closeAU`), and
`walFilesAt_walFilesRT` (`OpenWalDefs.lean`, under `walFilesAt_walFilesC`'s premises, `sized = true`) makes the
graceful files `walFilesRT`; `walFilesRT_walFilesC` and `srvFilesRTA_CHA` (`InvCrashImage.lean`) go back. Restart side:
`walFilesSnapT`, `walFilesTorn` and `walReopened` carry `d.cut = 0` (`walFilesRT_walFilesSnapT`, `openWALFromSnapshot`
re-proved); `walFilesSnap_walFilesSnapT`, `walFilesVS_snapT`, `walFilesVS_newestIdx` (unused, from forms without
the cut) deleted. Trusted statements made stronger: `wal.Create.specSrv` (post), `wal.Reopen.specSrv.law` (post, and
its premise), `wal.ValidSnapshotEntries.tornLaw` (post), `bootstrapLeftContract.law`, `NewServer.crashAware_dist.law`,
the axioms `bootstrap.wp_proofOne`/`_dist`/`Unserved`, `NewServer_dist.wp_proof` (posts, first starts), and
**`bootstrap.wp_proofRestart`, whose post now claims `d.cut = 0` while its pre (`srvFilesCHA`) does not carry it: step 4
(the contract's pre at `srvFilesRTA`) must land with this.**

**Step 4 (2026-12-03, branch `ar10-cut/2026-12-03`): the files row at `srvFilesRTA`; the axiom NOT retired (two
blockers, for coordinator-E).** Done: `srvFilesRTA` (with `srvFilesRA_RTA`, `srvFilesRTA_CHA`, new `srvFilesRTA_pure`)
moved from `InvCrashImage.lean` to `InvRestart.lean`; `bootstrapRestartContract` (both cases) and `bootstrapAtR` (both)
take the files as `srvFilesRTA … a` in place of `srvFilesCHA … a` (nothing else in the pre changed); `srvDiskImageAt`'s
files row is `∃ Hs a, srvFilesRTA dd id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ walDanglingValid …`; the stop
(`StopShutdown.lean`) builds it with `walFilesAt_walFilesRT` (`srvStop.*` unchanged); `srvCrashImageAt_disk` takes a
new first premise `∀ Hs a, srvFilesCHA … a -∗ |={E}=> srvFilesRTA … a` (03's `srvCrashRows_filesRT`) and the area
share's wand at `srvFilesRTA`, both supplied by `NewServer.wp_proofC`'s existing labelled WIP `sorry` block. This makes
step 3's post (`wal.restartOk`'s `d.cut = 0`) follow from the axiom's pre. Not done, and why:
1. **The axiom cannot be deleted without leaving a closed theorem's closure.** The cores' linked instances
   (`wp_bootstrapRestartBranchT`/`RecoverT`, and `wp_bootstrapCrashContract`) are in the server `Link`'s `links_pending`
   section: they take its 30 pending hypotheses (`bootstrapWALFromSnapshot.spec`, `bootClusterImageR.spec`,
   `wal.Reopen.specSrv.law`, `recoverSnapshot.specT`, ...), none proved. `etcd_restart_safe_single_process`
   (`etcd/all/Adequacy.lean`, collection `etcd-all-single-process`) passes `bootstrap.wp_proofRestart` directly; a linked
   replacement would make it rest on those hypotheses (top-level premises, or 30 new axioms). As `bootstrap.wp_proofOne`
   (whose linked `wp_bootstrap` is pending too), the axiom stays until the pending entries are proved.
2. **kept's snapshot rows consume the removal counter.** `bootstrapCrashContract.kept`/`.recover` lend
   `monoNatAuthOwn γm 1 c` to the revival's take (`srvSnapTake`), and the cores' posts do not give it back; the graceful
   restart (`NewServerR.lean`, ~line 1973) needs the counter after `bootstrap` for the restarted server's snapshot
   directory. So `bootstrapRestartContract` restated as kept's pre (with the handle and counter) could not be used by
   `NewServer.wp_proofRG` as is: the cores' posts would have to return the counter (or the take unused), a change to
   `bootstrap.specRestartBranchAt`/`RecoverAt` and their proofs. Hence `srvTermPos`, the handle and `snapOpensOk` were not
   added to the graceful contract (they serve only the proof from the cores).
Case 2 of the graceful contract is used (`NewServerR.lean`'s second case of `snapRowB2`, the `.snap.db` recovery) and
was kept.

**Open question to 03** (#50 7392397389): `srvCrashImageAt_disk` (the crash image that is a graceful one →
`srvDiskImageAt`, used by `NewServer.wp_proofC`'s proved case) would need the same rows from the crash image: (i) 03 adds
them to `srvCrashImageAt` and its producers, (ii) we do, or (iii) `wp_proofC`'s graceful case goes through the crash
contract's `kept` case instead (since S6/AR-10 it covers any registry). Wait for the answer before the image row.
94365971 (#50 7392469507): (iii) only moves the rows; `srvCrashImageAt` lacks them on either route (that gap is
`NewServerCrash.lean:99`'s `sorry`). Plan: `srvCrashImageAt_disk` takes the rows as explicit premises until 03's crash
image carries them, which leaves a second labelled `sorry` in the unlinked `NewServer.wp_proofC`; asked coordinator-E
for an explicit OK (#50, after 7392469507). 03 agrees (#50 7392512600) and asks that the premises be **the same pieces in the same
order** as their branch's discharge lemmas (`etcd-crash-t7`, `NewServerRAt.lean`, each a WIP `sorry` there):
`srvCrashRows_filesRT` (files as `walFilesRT`, nothing purged), `srvCrashRows_areaHeld`, `srvCrashRows_restartDirs`,
`srvCrashRows_snapDirInvH`, `srvCrashRows_termPos`; once their image carries the rows they take route (iii).

**Maps** (explore agents, 2026-12-03): `walAreaHeld` is dropped by `wal.Create.specSrv` (fresh) and consumed into
`wal.restartOk` by `wal.Reopen.specSrv.law` (restart); nothing in the running server uses it (`WAL.Close.wp_shared`
neither takes nor returns it). `srvRestartDirs`: the core drops the data dir's probe claim at
`bootstrapRestartBranch.lean:261` and the member dir's at `:461` (after `bootstrapCluster`'s restart post returns it);
on a fresh start `bootFs.touchMember.law` and `bootstrapSnapshot.lean:252` drop them; `memberProbe d ∗ osAboveInv` →
`restartDir d` is a short new lemma. `cut`: `walDurFresh` has `cut = 0`, save/snapshot-save/release keep it, only a
purge changes it (`walPurgeW`, held in `walPurgeRight` to `Close`); `walHistH`/`walFilesAt` record no `cut`
(`walRecs_iff_hist` ties `walHistH` to `walRecs`, which does not either: the change cascades); on a restart
`walFilesRT_walFilesSnapT` (`BootRestartR.lean:203`) hides it, so `walFilesSnapT`/`walReopened` must keep it (re-proving
`openWALFromSnapshot`/`bootstrapWALFromSnapshot`); for the crash side also `d.pur = 0`.

**AR-10 graceful (the plan, superseded by the above): the `memStorMeta`-return route.** The graceful claim `M !! bv.storage' = none` is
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

### G7 case 1 (2026-12-03, second session): closed by a lemma, no `Finalize` arm

`imageRestAt_ne_empty` (`Proof/.../etcdserver/ImageNonEmpty.lean`, new defs module): an image's data is never `∅`
(the rest model starts with the `lease` bucket, `restModel_lease`, and the live leases' records keep it,
`restLeasesWith`). Case 1 takes `imageRestAt γk γ.boot i L D`, so `bootstrapBackend`'s `beExist' = false → D = ∅`
gives `beExist' = true`, which `Finalize.spec`'s restart arm takes. `Finalize.spec` unchanged. (The planned
`beExist = false` arm at data `∅` could not have been proved anyway: the empty `members` bucket fails
`clusterImageOk`, which requires the local member, so neither `Recover.specFolded` nor `rcLocalIn` can be met.)

### The crash contract restated (2026-12-03, second session): G1/G2/G4/G5/AR-11

`bootstrapCrashContract` (`InvCrashImage.lean`); posts unchanged:
- Case 1. Before: `□ ∀ σ Hs i L D M, ⌜σ.b ≤ i ∧ i ≤ σ.commit ∧ walReadFacts σ ∧ bootLen ≤ σ.commit ∧ … ∧ M = ∅⌝ -∗
  img -∗ pair -∗ {{ … ∗ memStorRegAuth M ∗ srvFilesCH dd id σ Hs D }} bootstrap {{ … }}`. After: `□ ∀ σ Hs i L D M
  (a : WalA GF), ⌜σ.b ≤ i ∧ i ≤ σ.commit ∧ walReadFacts σ ∧ bootLen ≤ σ.commit ∧ bootLen ≤ i ∧ … ∧ M = ∅⌝ -∗ img -∗
  pair -∗ {{ … ∗ memStorRegAuth M ∗ srvFilesRTA dd id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl }}
  bootstrap {{ … }}`.
- Case 2. Before: `□ ∀ σ Hs i D j Ls Ds M R', ⌜… ∧ storage.dbOpensOk ∧ N + 7 + … ∧ D ≠ ∅ ∧ M = ∅⌝ -∗ … {{ … ∗
  srvFilesCH dd id σ Hs D ∗ storage.snapHeld … }}`. After: `□ ∀ σ Hs i D j Ls Ds M R' (a : WalA GF), ⌜… ∧
  storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + … ∧ D ≠ ∅ ∧ M = ∅⌝ -∗ … {{ … ∗ srvFilesRTA dd id σ Hs D a ∗
  (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗ storage.snapHeld … }}`.
- **AR-11** (#50 7363636702/7363659020, the coordinator's instruction; etcd-grove-03's fix landing on lean, the
  same text, to coincide at the merge): `γ.cl.bootLen ≤ uint.nat i` in case 1's pure premise. Case 1 is false
  without it (`i < bootLen`: Go's `Members()` returns the backend bucket's prefix, the post claims all `ps`).
- `srvFilesRTA` (new, in `InvCrashImage.lean` rather than `InvRestart.lean`: the crash cone, 150 modules, not
  `InvRestart`'s 1990): `srvFilesCHA`'s shape with `walFilesRT`; `srvFilesRA_RTA`. `a` the last binder of each case
  (etcd-grove-03's ties 7/7b at `47e5f64af9`; case 2 after AR-7's `R'`).
- `srvTermPos γ.cl` is a conjunct, not derived: nothing in the contract names the cluster's invariant
  (`isCluster`); the caller has it by `srvTermPos_of_cluster.law` (`CIPair.lean`; `0 < bootLen` by
  `srvRaftLogInv_bootLen_pos`).
- **Threading.** `bootstrapAtR_of_crash` (`NewServerRAt.lean`) is deleted: `bootstrapAtR` (the graceful form,
  unchanged) gives only `srvFilesCH`, from which neither `walFilesRT`'s `d.cut = 0` nor the area's share follows.
  `NewServer.specC`'s image row (`srvCrashImageAt`'s `srvFilesCH`) no longer feeds the crash contract:
  **etcd-grove-03's crash image must give `srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp)`** (with `M = ∅` and `D ≠ ∅` in
  the window, as before), and `wp_proofC` then supplies `srvTermPos` (`srvTermPos_of_cluster.law`) and `snapOpensOk`
  (case 2).
- **`NewServer.specC` gains the graceful contract** (the coordinator's decision, same day, restoring
  `NewServer.wp_proofC`'s graceful-image case, which the deletion had left in a `sorry`). Before: `{{ … ∗ "#HbootC" ∷
  bootstrapCrashContract cfg U γ id N dir ∗ "#Hzlg" ∷ … }}`. After: `{{ … ∗ "#HbootC" ∷ bootstrapCrashContract cfg U γ
  id N dir ∗ "#HbootG" ∷ bootstrapRestartContract cfg U γ id N dir ∗ "#Hzlg" ∷ … }}`. The graceful-image case is
  `bootstrapAtR_of_restart` of `#HbootG` (the proof as before otherwise); only the non-graceful case is the WIP
  `sorry`. The caller provides the graceful contract as the graceful restart's callers do (today from the axiom
  `bootstrap.wp_proofRestart`; later from the same core proof).
- **The S4-A callees stay at `walFilesR`** (not weakened to `walFilesRT`): on a torn incarnation
  `ValidSnapshotEntries`'s post is any list, so `recoverSnapshot` may take the recovery branch at a pair above the
  backend's index with no `.snap.db` held. The torn case is not harmless there; (W) (VSE's strengthened torn post)
  and (S) (the dangling arm) make it so.

### The data and member directories' `.touch`, any state (2026-12-03, third session)

The coordinator's ruling: `srvRestartDirs` must not require `.touch` absent (a crash between `IsDirWriteable`'s
`WriteFile` and `Remove` leaves the file), and `TouchDirAll`'s one spec takes it. Done, folded (no twin):
- `fileutil.TouchDirAll.specExisting`. Before: premise `hJ.cur !! ".touch" = none`, pre `… ∗ osNames J (.only
  [".touch"]) (own 1) hJ`. After: no premise; pre `… ∗ osNames J (.only [".touch"]) (own 1) hJ ∗ (⌜hJ.cur !! ".touch" =
  none⌝ ∨ ∃ i, ⌜hJ.cur !! ".touch" = some (.file i)⌝ ∗ trFile i False)`; post unchanged. Proof: the probe branches on
  the disjunct, `IsDirWriteable.spec` or `IsDirWriteable.specFile` (a new binder of `wp_proofExisting`). Callers:
  `BootFsLaws` (`bootFs.touchData_law_holds`, the left disjunct), the WAL Link (regenerated, `--walfs`).
- `os.WriteFile.specTruncS`'s post gains `fmtErrorOkOrNil err` (as `specEmptyS`'s), which `TouchDirAll`'s `%w`
  needs: proved from `os.OpenFile.wp_truncS`'s error disjunct (it already had `fmtErrorOkOrNil`), `Write.wp_empty`'s and
  `Close`'s. No os spec was missing: the truncating open existed with a printable error; only `WriteFile`'s
  restatement dropped it. `IsDirWriteable.specFile`'s post gains `fmtErrorOkOrNil err` too, and its file disjunct
  is now `∃ i'` (any inode, as `specExisting`'s pre).
- **The first start has the same exclusion** (etcd-grove-03's area, recorded, not changed): `bootFs.memberProbe`
  (`BootRestartParts.lean`, `bootstrapCluster`'s and `bootstrapClusterWithWAL`'s) and the first start's
  `bootFs.dirFresh`/`dataAreaFresh` require `.touch` absent. `IsDirWriteable.specFile` now has the printable error,
  so a widening of `memberProbe` to "absent or a file" is provable the same way (its docstring says so).

### G3 widened: the snapshot directory's restart prefix (2026-12-03, third session; option (i))

`bootstrapSnapDirClean.spec` (name kept). Before: one triple, `RemoveMatchFile(lg, sd, mf)` over `snapDirInvH sd γd
img Rm` and `□ ∀ s, {{ True }} mf s {{ RET #(p s); True }}` with `p` rejecting `snapDirNames`. After: two triples,
(1) `TouchDirAll(lg, sd)` over `isPkgInit fileutil ∗ zapLoggerOk lg ∗ backend.onFs osAboveInv ∗ snapDirInvH sd γd img
Rm`, post `True`; (2) `RemoveMatchFile(lg, sd, mf)` over the handle and `□ ∀ s, {{ True }} mf s {{ (b : Bool), RET #b;
⌜b = true → s ∉ snap.snapDirNames⌝ }}` (relational: `strings.ToLower`'s spec does not make the closures' result a
function of `s`), post `True`. Docstring: why Go meets it, and that F1 plus a shared-mode `WriteFile` discharge it.
snap's sealed invariant unchanged.

`bootstrapSnapshot.spec` folded with its restart arm. Before: `∀ cfg, DirFits → {{ pkg ∗ zapLoggerOk ∗ bootFs.dirFresh
member }} … {{ ss, isSnapshotter ss sd ∗ snapFreeAll … ∗ fileFree … ∗ snapDirOwn … }}`. After: `∀ cfg (fresh : Bool),
DirFits → {{ pkg ∗ zapLoggerOk ∗ (if fresh then bootFs.dirFresh member else (∃ γd img Rm, snapDirInvH sd γd img Rm) ∗
backend.onFs osAboveInv) }} … {{ ss, isSnapshotter ss sd ∗ (if fresh then (the three as before) else True) }}`.
Proved (`bootstrapSnapshot.wp_proof`, new binders: the law, `strings.ToLower`, Perennial's `HasPrefix`/`HasSuffix`);
the closures by `BootSnapNames.lean` (pure: no cleanup predicate accepts `db` or `<16 hex>.snap.db`, each its own
lower case). `bootstrap.wp_proof` calls it at `fresh = true`. `bootstrapSnapshot` stays `?` in the server Link.

### The crash contract's directories (2026-12-03, third session)

`bootFs.restartDir d` and `srvRestartDirs dd` (`InvCrashImage.lean`): `restartDir d` is `TouchDirAll.specExisting`'s
pre with `.touch` in any state (`d.length < 2^60`, `osInv`, `osSharedInv R`, `osAboveInv`, spine, call permission,
the `.touch` claim, `none ∨ file i ∗ trFile i False`), under `backend.onFs`; `srvRestartDirs dd` is it at `dd` and
`dd/member`. `bootstrapCrashContract`, both cases. Before: `{{ … ∗ srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp) ∗
srvTermPos γ.cl (∗ storage.snapHeld … in case 2) }}`. After: the same `∗ srvRestartDirs cfg.DataDir' ∗ (∃ γd img Rm,
snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm)`. Producer (etcd-grove-03's crash image): the data and member
directories' rights (a row of `srvCrashImageAt`, not yet there) and the handle (the image's `snapDirKeep` gives it).

### B2 done: the pool built by `bootstrap` (2026-12-03, fifth session; #50 7367082983)

- **`bootOkR`'s `Hnew` row** (`InvRestart.lean`, only that row). Before: `"Hnew" ∷ backend.newPostK d.γB d.P (fun _ =>
  mvcc.api.mvccW d.gx) (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P)) (bootLeft N) d.be D`. After: the same
  arguments to `bootNewPool` (`BootBackend.lean`, new definition): `newPostK`'s rows with the `rdSlotsN` raw slots
  replaced by `rdPool ∗ rdTok ∗ rdAuth ∗ rdStock` (the owner's named bundles, as `bootRdToks_split` makes them; no
  `List.replicate` count in etcdserver). `newPostK_bootNewPool` (`BootStore.lean`) is the conversion (`threadBound GF ≤
  backend.rdPoolN`, a fancy update). `boot_storageR` takes `bootNewPool` and no longer splits.
- **Both contracts** (`bootstrapRestartContract`, `bootstrapCrashContract`; and `bootstrapAtR`, `NewServerRAt.lean`):
  the pre gains `∗ threadTok`, the post becomes `threadTok ∗ (⌜err ≠ nil⌝ ∨ …)`, and the pure premise of each case
  gains a last conjunct `threadBound GF ≤ backend.rdPoolN` (**forced by B2**, not on the decided list: building the pool,
  `rdPool_init`/`bootRdToks_split`, needs it; `NewServer.specR`/`specC` already take it as `Hbnd`, so `NewServerR`
  passes `Hbnd`, and nothing above changes). Flagged for the coordinator: the alternative is the pool's bound read off
  `bootstrapBackend.spec`'s `ThreadBoundLe GF (2^29)`, which is weaker than `rdPoolN` (`2^28`) would need.
- `NewServer.wp_proofR` lends `Htok` to `bootstrap` and gets it back; `wp_proofC` passes the contract through
  (unchanged text). `bootstrap.wp_proofRestart` (axiom) and etcdstart's `BootRestart` rebuilt unchanged.
- Built on the VM (exit 0, twice): BootStore, InvCrashImage, NewServerRAt, NewServerR, NewServerCrash, CrashInterim;
  then BuiltRestart, SrvCrash, bootstrapRestart, etcdstart's Restart and BootRestart, the server Link and Results.
  tier-check and bounds-check (383 = baseline) pass.

### R1 decided (a): `bootClusterRowsR.spec` (2026-12-03, fifth session; the coordinator's decision)

- New `?` law `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRowsR.lean`, beside `bootClusterRows.spec`:
  `∀ c cid mem ps dir, membership.idsSorted mem ps → (∀ f ∈ ps, (mem.lookup f).map peerURLs = some (dir f)) →
  isRaftCluster c ∗ clusterCid c cid ∗ clusterMem c mem ⊢ clusterMem c mem ∗ srvMembersDir c ps dir ∗
  clusterApplyRest c`. Stated at the list `Members()` returns (`mem`'s keys ascending), not at `γ.vs`. Built (exit 0);
  not yet in the Link (it enters with the core).
- **Sortedness: not derivable from the crash law's premises (reported, decision needed).** `bootOkR`'s `#Hmembers` is
  at its `ps`, which `%Hraft` fixes as `γ.vs` (`γ.vs = ps`). `bootstrap.specRestart` has `γ.vs = bootGo.ps U token`, and
  `bootGo.ps` is sorted (`bootGo.ps_eq`, `BootBuild.lean`: it is `MemberIDs()`' `idsSorted` answer), so the graceful
  path is fine. But `bootstrapCrashContract.law` takes only `γ.vs = ps`, `ps.Nodup`, `W64 0 ∉ ps`, `id ∈ ps`,
  `srvBootLogOk ps γ.boot`, the ids and `dir`: nothing orders `ps`. Options: (i) a law premise
  `ps.Pairwise (fun a b => a.toNat < b.toNat)` (as B3: the deployments' `γ.vs = bootGo.ps` meet it by `ps_eq`), or
  (ii) restate `bootOkR`'s `#Hmembers` at a sorted `ps'` of the same members (a `bootOkR` text change, etcd-grove-03's
  area; NewServerR's uses of `Hmembers` with `γ.vs` would follow). Not changed; proposed: (i).
- **The law's premises otherwise met (checked):** both crash-contract cases carry `∀ f, ((restModel 0 γ.boot L).mem
  .lookup f).map peerURLs = ((memBoot γ.boot).lookup f).map peerURLs` (the static cluster), so `mem` has `memBoot
  γ.boot`'s keys (the set of `ps`, by `srvBootLogOk`/`memBoot_keys`) and records at `dir`'s URLs (the law's `dir`
  premise). Only the order of `ps` is missing.

### B1-B4 decided (2026-12-03, fourth session; the coordinator's decisions)

- **B1 (a): `wal.Reopen.specSrv.law`** (`Proof/.../etcdserver/WalReopenLaw.lean`, new defs module; name by the WAL
  owner, #15 7367015157). Before: nothing (no bridge). After: `∀ inj cfg a id cid w σ σr Hs s qp, a.dir =
  cfg.DedicatedWALDir' → walReadFacts σ → walReopened a inj id cid w σ Hs s σr ∗ (osPathS a.R a.r qp a.jr ∗
  walAreaRes a.jr) ⊢ |={⊤}=> wal.restartOk cfg id cid w σ Hs` (fancy, not basic: `walOpenWS_alloc` allocates an
  invariant; `walReadFacts σ` because `wal.restartOk` carries it and `walReopened` does not). Docstring: why Go meets it,
  discharged once `walInv` carries a per-file size bound (`ReadAll`/`Open` giving `walOpenWFR … walFreshRoom`). Not
  yet a hypothesis of anything; enters the server Link with the core proof.
- **B3: no new contract premise.** `bootstrapCrashContract.law` (`CrashInterim.lean`). Before: `… → id ∈ ps →
  srvBootLogOk ps γ.boot → (dir) → ⊢ contract`. After: also `id = bootGo.id cfg U → bootGo.idRaftOk cfg U →`, the first
  start's and `bootstrap.specRestart`'s fact (`BootValues.lean:182`, from the deployment, `RaftIdOk.lean`). The contract
  itself is unchanged; its producer is the law.
- **B4: a contract conjunct** (the WAL predicates do not constrain it: `walFilesFactsC`/`walReadFacts` say nothing of a
  snapshot record's term, and `walSaveSnap` at index 0 sets the base to the record's term). `bootstrapCrashContract`,
  both cases. Before: `⌜… ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ …⌝`. After: `⌜… ∧ walReadFacts σ ∧ γ.cl.bootLen
  ≤ σ.commit ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ …⌝`. Docstring: an invariant of reachable images (the only index-0
  snapshot record is `Create`'s `walpb.Snapshot{}`, term 0). **etcd-grove-03's crash image must give it.** Nothing
  else uses the contract's premise (`specC` passes `#HbootC` through), so nothing else changed.
- **B2, the no-trust-change route (evaluated 2026-12-03, the coordinator's ask): does not work as a contract
  conjunct.** `threadTok`: available, `NewServer.specC`'s `"Htok"` can be lent to `bootstrap` and given back (a pre and
  post conjunct of the contract). The pool: not available at that point. `NewServer` builds the reader pool itself, after
  `bootstrap`, from `bootOkR`'s `Hnew` (`newPostK`'s `rdSlotsN` `rdTok`s, `backend.newPost_pool`/`rdPool_init`), and a
  pool is a thread-pool invariant (`rdPool`: `threadPool.isThreadPool`, persistent) that absorbs its slots for good: no
  lemma gives them back, so `bootstrap` cannot build a pool for step 23 and still return `Hnew` with the slots
  (`bkRPool_shares` returns only the `bOpen` shares). The only route without a trust change is a restatement of
  `bootOkR`'s `Hnew` (the pool built inside `bootstrap`, `bootOkR` carrying `newPostP`-like rows) with `NewServer.wp_proofR`
  and `wp_proofC` adapted: a change of `bootOkR`'s rows (etcd-grove-03's area). Reported; the coordinator takes the axiom
  widening or that restatement.
- **B2: not done; reported.** `schema.membershipBackend.MustReadMembersFromBackend.wp_proof` is an **axiom** (the
  trust boundary, `Proof/.../storage/schema/membershipBackend__MustReadMembersFromBackend.lean`), so folding an
  owned-slot case into its spec strengthens an axiom (a trust change, though the same Go read: `ReadTx`'s `RLock` on a
  slot, the pool only supplies one). Awaiting the coordinator's confirmation before changing it; then
  `buildConfStateFromV3store.spec` (proved, 99 lines) gets the same folded case and its proof, callers
  `EtcdServer__applyConfChange`, `InvRest`, the server Link.

## Remaining: B1 (2026-12-04, AR-10 graceful)

The axiom `bootstrap.wp_proofRestart` is now implied by the server `Link`'s `wp_bootstrapRestartContract :
bootstrap.specRestartContract` (its statement; `bootstrapRestartContract_of_core` over `wp_bootstrapRestartBranchT` and
`wp_bootstrapRestartRecoverT`), which sits in `links_pending`. What it rests on transitively, the pending entries of
`etc/link-lean-first-server.txt` (`?`) and the pending laws (`=h_…`), computed from the list (the entries the three
theorems reach; the Link's `include` passes the section's other hypotheses too, which they do not use). Once all are
proved and linked, the axiom goes and `etcd_restart_safe_single_process` takes the linked theorem. (B1 bridge, 2026-12-04, branch `b1-bridge/2026-12-04`:
six cleared, 20 left; second commit: `bootstrapWALFromSnapshot` and its torn arm cleared, `recoverSnapshot+T` replaced by
the three hypotheses its proof rests on (`tornLaw`, `CloneWalCs`, `SizeSnapshot`), 20 left. The server Link imports the WAL Link (as `RnNewStorageLinked` did) and passes its results as
`=` terms at the hypotheses' file-extension instances, which Lean introduces for the term (`∀ [ExtSemantics Fs.fsExt]
[Fs.FsSemOk] [HasExt Fs.fsExt], …`); the WAL Link's results that need no WAL ghost names are now stated without its
section's `[W : WalGS GF]` (`omit W in`, `etc/link_walfs.py`: 247 of them), since the server's `TouchDirAll`/`IsDirWriteable`
hypotheses have no WAL generation. No axiom, `sorry`, opaque or trusted statement added.)


- `ConfState__String`: `raftpb.ConfState.String.spec`, `Spec/go_etcd_io/raft/v3/raftpb/ConfState__String.lean`
- `config_ServerConfig__advertiseMatchesCluster`: `config.ServerConfig.advertiseMatchesCluster.spec`, `Spec/go_etcd_io/etcd/server/v3/config/ServerConfig__advertiseMatchesCluster.lean`
- `etcdserver_bootClusterImageR`: `bootClusterImageR.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterImageR.lean`
- `etcdserver_bootClusterRows`: `bootClusterRows.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRows.lean`
- `etcdserver_bootClusterRowsR`: `bootClusterRowsR.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRowsR.lean`
- ~~`etcdserver_bootstrapBackendExistFree`~~ **cleared (B1 bridge, 2026-12-04)**: proved, `bootstrapBackendExistFree.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistFree.lean`), linked over the WAL Link's `go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist`
- ~~`etcdserver_bootstrapBackendExistHolds`~~ **cleared (B1 bridge, 2026-12-04)**: proved, `bootstrapBackendExistHolds.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistHolds.lean`), linked over the WAL Link's `go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist`
- `etcdserver_bootstrapBackendMetaSnap`: `bootstrapBackendMetaSnap.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendMetaSnap.lean`
- ~~`etcdserver_bootstrapClusterWithWAL`~~ **cleared (B1 bridge, 2026-12-04)**: linked, the server Link's `wp_bootstrapClusterWithWAL` (its `IsDirWriteable` the WAL Link's `go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable`)
- `etcdserver_bootstrapSnapshot`: `bootstrapSnapshot.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapshot.lean`
- ~~`etcdserver_bootstrapWALFromSnapshot`~~ **cleared (B1 bridge, second commit)**: linked, the server Link's `wp_bootstrapWALFromSnapshot`, over `wp_openWALFromSnapshot` (`openWALFromSnapshot` linked, its WAL callees `OpenWalLinked.lean`'s `srvWal*_linked`)
- ~~`etcdserver_bootstrapWALFromSnapshot+Torn`~~ **cleared (B1 bridge, second commit)**: linked, `wp_bootstrapWALFromSnapshotTorn`, over `wp_openWALFromSnapshot`
- ~~`etcdserver_bootstrapWalDirWriteable`~~ **cleared (b1-idw, 2026-12-04, option (A) of the WAL owner and coordinator-E,
  #50 7399363686/7399376491)**: proved, `bootstrapWalDirWriteable.wp_proof` (`Proof/.../etcdserver/bootstrapWalDirWriteable.lean`),
  linked over the WAL Link's `fileutil.wp_IsDirWriteableWal walSrvMr`, an `=` term. The new WAL-level spec
  `fileutil.IsDirWriteable.specWal Mr` (`Spec/.../storage/wal/IsDirWriteableWal.lean`: `walAreaOk walCodec Mr R jr r ∗
  walAreaRes jr ∗ osCallPerm (callKey R dir) qc ∗ walUnlockedTok ∗ walDiskAtI dir i d`, all given back, the error
  `fmtErrorOkOrNil`) is proved in `Proof/.../storage/wal/IsDirWriteableWal.lean`: the claim taken out and the lock
  taken as `wal.Exist` does (`walInv_existStart`), a path lent (`walInv_dirPath`); the create inside
  `os.WriteFile.specEmptySncN`'s update (new, `Spec/os/WriteFileN.lean`, over `OpenFile.specCreateTruncSncN`) with
  `walCreateOther_osAUnc` (`BrokenAu.lean`'s `walBroken_osAUnc` generalized from `.wal.broken` names to any name the
  claim holds that is no `.wal` name; `walBroken_osAUnc` is now its instance, statement unchanged) and the new file
  lent; a leftover `.touch` lent first (`walInv_lendOther`) and truncated (`WriteFile.specTruncS`); given back
  (`walInv_unlendOther`); the remove inside `os.Remove.specFileSncNFmt`'s update (new, `Spec/os/RemoveN.lean`: `specFileSncN`
  with `isPkgInit os` and `fmtErrorOkOrNil`, from `RemoveParts.lean`'s `wp_fileSncNFmt`) with the purge's
  `walPurgeOther_osAUnc`; then released (`walInv_dirPathRet`, `walInv_existEnd`). The WAL directory claim's shape
  (`X = walTmps`), `Create`, the boot and `BootTake` unchanged; no WAL invariant statement changed.
- `etcdserver_isMemberBootstrapped`: `isMemberBootstrapped.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/isMemberBootstrapped.lean`
- ~~`etcdserver_recoverSnapshot+T`~~ **replaced (B1 bridge, second commit)**: linked, `wp_recoverSnapshotT`, over the three entries below and `ConfState__String` (the plain `recoverSnapshot` is linked too, `wp_recoverSnapshot`, its `ValidSnapshotEntries.specFilesR` from the WAL Link's result: `srvWalVSEFilesR_linked`)
- `proto_CloneWalCs` (new, from `recoverSnapshot`): `proto.CloneWalCs.spec`, `Spec/google_golang_org/protobuf/proto/CloneWalCs.lean` (PROPOSED, S4-A; to become an instance of `proto.ClonePb.spec` once walpb's conf state is a registered type)
- `proto_SizeSnapshot` (new, from `recoverSnapshot`): `proto.SizeSnapshot.spec`, `Spec/google_golang_org/protobuf/proto/SizeSnapshot.lean` (PROPOSED, S4-A; to become an instance of `proto.SizePb.spec`)
- `=h_tornLaw` (new, from `recoverSnapshot+T`): `wal.ValidSnapshotEntries.tornLaw`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/ValidSnapshotEntriesTorn.lean`. Not provable from the WAL's proved spec (its torn disjunct returns any list): it needs a redesign of that disjunct over the pre-crash history, which `s6-wal/2026-12-03`'s `notes/vse-torn-post.md` found false as requested (a torn commit-only `Save` followed by a whole `SaveSnapshot` record), plus the server's facts on the snapshot records of that history
- `membership_RaftCluster__Member+Mem`: `membership.RaftCluster.Member.specMem`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberMem.lean`
- `membership_RaftCluster__MemberByName+Mem`: `membership.RaftCluster.MemberByName.specMem`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberByNameMem.lean`
- `membership_RaftCluster__MemberIDs+Mem`: `membership.RaftCluster.MemberIDs.specMem`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberIDsMem.lean`
- `membership_RaftCluster__Recover+Folded`: `membership.RaftCluster.Recover.specFolded`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__RecoverFolded.lean` **Not cleared (b1-recover, 2026-12-04): assessed, blocked by `notes/recover-proof.md`'s B1/B3/B5/B7-B10 (trust decisions, coordinator-E #50) and the folded spec's own premise gaps (ledger 2026-12-04: owned case's local member, owned slot vs pool, schema init, claim tokens); its shared case also by #85's `downgradeInfo` in `rcLockInv`. `UpdateCapability` and `MustDetectDowngrade` are proved (2026-12-03); `ClusterVersionFromBackend`/`DowngradeInfoFromBackend` translated, unspecified.**
- ~~`schema_Validate`~~ **cleared (b1-schema, 2026-12-04)**: restated over the backend's meta view (coordinator-E #50
  7399376491; ledger 2026-12-04): `metaReadTx rt E View RT ∗ metaViewOpen E View ∗ RT`, `metaReadTx`'s `RLock` now also
  giving the raw `storageVersion` read (`svRangeSpec`, `InvCindex.lean`); proved over its callees (`unsafeValidate`,
  `UnsafeDetectSchemaVersion`, the reusable `UnsafeReadStorageVersion`, `newPlan`, `newMigrationStep`,
  `schemaChangesForVersion`, `trimToMinor`, `localBinaryVersion`, `simpleSchemaChange.upgradeAction`/`downgradeAction`, newly
  translated), all linked; `schemaInit` gives `MetaStorageVersionName`'s bytes and the `schemaChanges` map, version's fact
  `V3_5`. `bootstrapBackend`'s four calls read through `bootMetaAt_gate` at `pureMeta γ.m0` (`pureMeta_viewOpen`), lending
  the reader slot and the apply thread's half; its `backend.ReadTx` hypothesis is gone (`isMetaBackend`'s `ReadTx`).
- `wal_Create+Srv`: `wal.Create.specSrv`, `Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean`
- `zap_Logger__Named`: `zap.Logger.Named.spec`, `Spec/go_uber_org/zap/Logger__Named.lean`
- ~~`=h_touchExisting`~~ **cleared (B1 bridge, 2026-12-04)**: the WAL Link's `fileutil.wp_TouchDirAllExisting`
- ~~`=h_walExistFiles`~~ **cleared (B1 bridge, 2026-12-04)**: the WAL Link's `wal.wp_Exist walCodec walSrvMr`
- `=h_walReopenSrv`: `wal.Reopen.specSrv.law`, `Proof/go_etcd_io/etcd/server/v3/etcdserver/WalReopenLaw.lean`
- ~~`=h_walUnsavedFiles`~~ **cleared (B1 bridge, 2026-12-04)**: the WAL Link's `wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply` (its pending premises `U`, `U.Ok`, `U.SnapCoh`, `WalDecEnvSupply` all proved: `RaftModel/Srv.lean`, `DecEnvSupply.lean`; nothing moved into the server's pending section)

## Handoff (2026-12-04, AR-10 graceful: the graceful contract in the cores' form)

**For the axiom's review (2026-12-04, coordinator-E's OK #50 7399265428):** the restated `bootstrap.wp_proofRestart`
(`bootstrap.specRestart`, giving `bootstrapRestartContract`) is the crash contract's `bootstrapCrashContract.kept`/`.recover`,
verbatim, minus three differences: (1) no `M = ∅` premise; (2) `memStorCells M` in the pre, given back on success; (3) the
snapshot handle's names and removal counter as outer binders (`∀ γd γm c`), its counter `monoNatAuthOwn γm 1 c` lent and
given back on success (kept: `c ≤ i + 1`; recover: `c ≤ σ.b + 1`, as the crash contract's since `3605e10df6`). The server
Link proves the same statement from the cores (`wp_bootstrapRestartContract`, pending), modulo "Remaining: B1".

**Done**: the cores (`bootstrap.specRestartBranchAt`/`specRestartRecoverAt`, their `…T` and plain instances) take a held
resource `Rk`, lent to the revival's take (`Tk x j -∗ Rk -∗ £ 1 -∗ …`) and given back on success; `bootstrapBackend.
specRestartAt` threads it (`recoverSnapshot`'s `Kr`). The crash contract's `_of_core`s use `Rk := True` (statement
unchanged). `bootstrapRestartContract` restated as kept/recover's statements without `M = ∅`, with `memStorCells M` and
the snapshot handle and removal counter lent and given back (recovery: counter at most `σ.b + 1`);
`bootstrapRestartContract.kept_of_core`/`recover_of_core`/`bootstrapRestartContract_of_core` (Rk := the counter),
`bootGo.restartNamesOk`, `bootstrap.wp_proofRestartContract`, the Link's `wp_bootstrapRestartContract` (pending). The
axiom kept, its statement the new contract. `NewServer.wp_proofRG` supplies the new pre from `srvDiskImageAt` and the raft
log invariant (B4 by raft's durable log view, `baseTerm0_of_full`; `srvTermPos` by `srvTermPos_of_cluster_holds`); its
`.snap.db` branch takes the file with `snapDir_takeQ` (new, `Net.lean`: the take whose update also keeps a `Q` outside
the seal), so the raised counter is kept for the contract. No premise of a top-level statement or of etcdstart changed.

**Note**: the crash contract's recovery case (`snapHeld j … R'` and, separately, the counter with `c ≤ σ.b`) cannot be
met when the caller takes the file out of the directory itself (the take raises the counter to `j + 1 = σ.b + 1`): the
graceful form's `c ≤ σ.b + 1` is the satisfiable bound; the crash caller (`NewServer.wp_proofC`, WIP) will need the same.

**Follow-up (2026-12-04, etcd-grove-03's t7, #50 7397346495)**: the crash contract's snapshot rows are now the graceful
form's: `bootstrapCrashContract.kept`/`.recover` take the names `γd γm` and the counter's value `c` as binders (until then
an `∃` inside the pre), the pre `⌜γ.snapLoc id = some γd ∧ c ≤ i + 1⌝` (kept) or `⌜… ∧ c ≤ σ.b + 1⌝` (recover; until then
`snapSaved γd j ∗ (⌜c ≤ σ.b⌝ ∨ ⌜c = σ.b + 1⌝ ∗ fileAt …)`, unsatisfiable after the caller's own take) with the handle and
`monoNatAuthOwn γm 1 c`, and the success post gives back `monoNatAuthOwn γm 1 c` (the same `c`, so `≤ i + 1`, resp.
`≤ σ.b + 1 = j + 1` at the restart's index `j`); `kept_of_core`/`recover_of_core` pass the counter as `Rk`. Proved
statement, unlinked users only; no trust change.

## Handoff (2026-12-03, twelfth session)

**Done** (Packet: G14 applied and the contract assembled; `NewServer.specC` without `#HbootC`): G14 in the crash
contract's second case (`notes/axiom-review/g14-crash-recover-meta.md`); `bootstrapCrashContract.recover_of_core`,
`bootstrapCrashContract_of_core`, `bootstrap.specCrashContract` / `bootstrap.wp_proofCrashContract`; the server Link's
`wp_bootstrapCrashContract` (over `h_tornObl` and the Link's pending entries); `NewServer.specC` drops `#HbootC` and
takes the deployment's names, `NewServer.wp_proofC` takes `bootstrap.specCrashContract`; `bootstrapCrashContract.law`
deleted; ledger entry.

**Open:** (1) linking `NewServer.specC` (`etcdserver_NewServer+C`): held back, it would expose `wp_proofC`'s WIP `sorry`
to an exported result (the coordinator's call). (2) `bootstrapBackend.tornObl` ((W)/(S)'s): the one hypothesis the crash
contract adds over the Link's other pending entries. (3) The axiom `bootstrap.wp_proofRestart` (the graceful contract)
not yet retired by the core's `walFilesR` instances (`wp_bootstrapRestartBranch`, `wp_bootstrapRestartRecover`).

## Handoff (2026-12-03, eleventh session)

**Done** (Packet: G14, G13 applied, the contract's two cases as definitions, the core's second case and the first
case's assembly): G13 in the crash contract's first case; the core's second case (`bootstrap.wp_proofRestartRecoverAt`,
no `sorry`, over G14's two premises); the instances at `walFilesR`/`walFilesRT`; `bootstrapCrashContract.kept_of_core`;
the server Link's `wp_bootstrapRestartRecover`, `wp_bootstrapRestartBranchT`, `wp_bootstrapRestartRecoverT` with the one
new pending hypothesis `h_tornObl`.

**Stopped on G14** (Packet): the contract's second case lacks the old backend's term key and pair, which
`bootstrapBackend` needs (and without which the case is false of Go). `bootstrapCrashContract.law` (`CrashInterim.lean`)
stands: `tornObl` is not discharged ((W)/(S)'s), and the second case is not assembled.

**The exact remaining obligation** for the law: (1) G14's decision, then `bootstrapCrashContract.recover` from
`wp_bootstrapRestartRecoverT` (an assembly lemma as `kept_of_core`, with G14's premises from the contract); (2)
`bootstrapBackend.tornObl` (= `bootstrapBackend.specRestartAt walFilesRT`). With both, `isPkgInit ⊢
bootstrapCrashContract` for the deployment's names. **Retiring the law by changing its consumer** (not done, an option):
the law is used by nothing; `NewServer.specC` takes the contract as `#HbootC`, and `NewServer.wp_proofC`'s non-graceful
case (the WIP `sorry`) would get it from `#Hpkg` by the assembly instead of a premise, so `specC`'s caller no longer
supplies `bootstrapCrashContract` (a premise fewer for etcd-grove-03's crash image) and `specC` instead rests on
`h_tornObl` (and the Link's other pending hypotheses) through its own Link entry; `bootstrapCrashContract.law` and
`specC`'s `#HbootC` then go. That changes `NewServer.specC`'s text (a premise removed) and needs the interim law's raft
premises (`γ.vs = bootGo.ps …`, `bootGo.idRaftOk`, `dir`) at `specC` (it has `γ.vs` facts through `#Hsrl` and the
deployment's), so it is the coordinator's call.

## Handoff (2026-12-03, tenth session)

**Done (built on the VM, exit 0; tier-check, bounds-check 383 = baseline):** the core, case 1: `bootstrap.wp_proofRestartBranchAt
(Fw)` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRestartBranch.lean`, no `sorry`), straight-line over the
callee specs, the leaves and the decided `?` laws, and `bootstrap.wp_proofRestartBranch` (at `walFilesR`, from
`bootstrapBackend.spec` by `specRestartAt_R`); `BootRestartCore.lean` (defs: `memBoot_isSome_iff`, `restMem_idsSorted`,
`restMem_dir`, `walReopened_ents`, `bootBackendRowsRAt_pure`, `bootRestart.okR`); G12's law `bootClusterImageR.spec`; the
server Link's `wp_bootstrapRestartBranch` (pending: `bootstrapWALFromSnapshot`, `bootstrapWalDirWriteable`,
`ConfState.String`, `bootClusterRowsR`, `bootClusterImageR`, and the laws `h_touchExisting`, `h_walExistFiles`,
`h_walUnsavedFiles`, `h_walReopenSrv`; `SnapshotMetadata.GetTerm+CC` linked). The proof's shape, for case 2: steps as
the eighth session's plan; `wp_join at next with [unsaved uerr]` for step 8's log join; `rw [Hbe1]` before
`confState_wp`; `iapply wp_fupd` before `bootstrapRaft` so that `bootRestart.okR`'s update runs at the end.

**Stopped on G13** (Packet): the core takes `0 < γ.cl.bootLen`, which the crash contract does not carry; the assembly of
`bootstrapCrashContract` (with `tornObl` explicit) needs it as a contract conjunct or a fact. Not started.

**Next, in order:** (0) G13's decision. (1) Case 2 (the recovery arm: `bootstrapBackend.specRestartAt`'s recovery
post, the backend behind the WAL). (2) The assembly with `tornObl` explicit: `wp_proofRestartBranchAt walFilesRT` with
`hBack := tornObl`, case 2's, and the contract's premises; `bootstrapCrashContract.law` stays until then.

## Handoff (2026-12-03, ninth session)

**Done (built on the VM, exit 0; tier-check, bounds-check 383 = baseline):** G11 applied (Packet "G11 applied");
`bootstrapSnapshot.spec` takes `DirFits` only at a first start (Packet; found writing step 4, re-proved, the server
`Link` built); `BootRestartImg.lean` (defs, the image's pure facts the core needs, all decision-independent:
`imageRestAt_withMemBkts` (step 20's `bootGo.withMemBkts D = D`), `imageRestAt_metaIs` (step 12's `metaIs D (i,
metaTermOf D)`; with `metaTermOf_of_metaIs` the contract's pair fact is at `m0 := (i, metaTermOf D)`),
`membersDecode_rbData_of_image` (step 23's `hdec`, after rewriting `withMemBkts`), `rbData_members` (step 27's `hDm` for
`v3ConfStateIs_of_keys` at `bk := rbData d.P D`), `dataDir_len_of_walDir` (the data directory's length from `a.fits`
and `a.dir = srvWalDirOf dd`: `MemberDir()`, `bootstrapSnapshot`'s new premise, `bootstrapBackend`'s)).

**Stopped on G12** (Packet): step 20 (`Finalize`'s restart arm) takes `clusterImageOk bc.cl' …` of the cluster
`bootstrapCluster` just built, an opaque fact of that location with no source (the one axiom producing it needs the
cluster's lock, its members and raft's log ghost state). Proposed: a named `?` law over `clusterBuiltR` (option (a)).
Steps 1-19 have everything; steps 20-28 wait for G12. `bootstrap.wp_proofRestartBranch` not written; server Link
unchanged; `bootstrapCrashContract.law` stands.

**Also found while preparing the core (no decision needed; for the proof):**
- `go.BasicIntoValInj` (the probes', step 16's leaf and `wal.Reopen.specSrv.law`'s instance) is `inferInstance` from
  `hG`/`sem` (as `gods/.../redblacktree/Defs.lean:905`): no binder.
- The WAL's `Assumptions` come from the server's (`etcdserver.Assumptions.import_wal_Assumption`).
- Step 8's `uerr != nil` arm logs `zap.String("wal-dir", WALDir())`, `zap.Error(uerr)` (`zap.Error.spec`: any error).
- Step 14's error: `fmt.ErrorfWrap.spec` with `fmtErrorOkOrNil_ne`; no `Close` on that path.
- Step 18/19's `if w = null` / `if wl = null`: `bw ≠ null` from `bw ↦ …` (the leaf's post).
- Step 20's `mem'`: `(restModel 0 γ.boot L).mem` (what `bootOkR_of_parts` names); the error arm closes the backend from
  `bootNewPostIn_newPostK`'s `bOpen` as the first start does.
- Step 22's `sn == nil` test: `bk.snapshot' ≠ null` from `snapCC_meta_open`.
- Step 27's `walEntsSized d.H` is `walFilesFactsC`'s last conjunct, inside `walReopened` (open it for the pure facts,
  close it again for `wal.Reopen.specSrv.law`).

**Next, in order:** (0) G12's decision. (1) The core as planned in the eighth session's Handoff (below), with the
above. (2) Link entries. (3) Case 2. (4) The assembly with `tornObl` explicit.

## Handoff (2026-12-03, eighth session)

**Done (built on the VM, exit 0; tier-check, bounds-check 383 = baseline):** A1 (`walAreaFacts` in `walAreaHeld`,
Packet "A1-A3 decided"); step 16's leaf (`BootRestartWal.lean`); the snapshot store and the read entries
(`BootRestartSnap.lean`); the core's statement `bootstrap.specRestartBranch Fw` (`Spec/.../etcdserver/
bootstrapRestartBranch.lean`: the crash contract's first case word for word, files at `Fw`, premises `∀ …, Fw ⊢
walFilesRT` and the interim law's, from `isPkgInit`, `[ReceiptBoundLe GF (2^60)]`; its B2 premise needed a
`spec-thread` entry in `etc/bounds-allow.txt`, the contract's bound restated); G10 applied after the coordinator's
approval (`walEntsSized` with `ufWire`, in place; Packet "G10").

**Stopped on G11** (Packet): step 14's error path calls `fmt.Errorf(… %w, err)`, which needs `fmtErrorOkOrNil err`;
the `?` law `bootstrapWalDirWriteable.spec` gives nothing on `err`. Proposed: add `fmtErrorOkOrNil err ∗` to its post (the
generic `IsDirWriteable.spec` gives it). A change to a `?` law's text, so reported, not made. No other new gap was found
going through steps 1-28 against the specs (below). One defect of my own statement was found and fixed: the probes
(steps 6, 8) run before `bootstrapBackend` and return `walFilesRT` at a fresh existential incarnation, so with only `Fw ⊢
walFilesRT` the form `Fw` (`walFilesR`'s not-torn fact is about one incarnation) was lost before step 12. The premise is
now `walFilesOpens Fw` (`OpenWalDefs.lean`: `Fw` opens to `walFilesRT`'s pieces at `i`, `d` with a wand closing it at
them; `walFilesRT_opens`, `walFilesR_opens`, `walFilesOpens_RT`) and the probes are stated over such an `Fw`
(`wal.Exist.wp_filesFw`, `wal.Unsaved.wp_filesFw`, renamed from `wp_filesRT`, no other users).

**Not started:** `bootstrap.wp_proofRestartBranch`, the Link entries (`?` entries are hypotheses of the results that
reach them: they come with the core's Link line), case 2, the assembly. `bootstrapCrashContract.law` stands; server
Link unchanged.

**Next, in order:** (0) G11's decision. (1) The proof of `bootstrap.specRestartBranch Fw` in
`Proof/.../etcdserver/bootstrapRestartBranch.lean` (template `bootstrap.lean`; `bootstrapBackend.specRestartAt Fw` a
binder; `ThreadBoundLe GF (2^29)` built from `threadBound ≤ rdPoolN`). The steps, in Go's order (`chunk0.lean:645`):
1 Warn as the first start; 2-3 `bootFs.restartDir_touch` (A2's `TouchDirAll.specExisting`) on `DataDir` and
`member` (`srvRestartDirs`; error: `hWrap` with its `fmtErrorOk`; member's output `memberProbe` is step 18's, each gives
`onFs osAboveInv`); 4 `bootstrapSnapshot.spec cfg false` (`snapDirInvH`, persistent, and an `onFs osAboveInv`; G3's
`bootstrapSnapDirClean` inside its proof); 5 as the first start; 6 `wal.Exist.wp_filesFw` (area facts from `walAreaHeld_facts`, `0 < σ.commit` from `0 < bootLen ≤ σ.commit`; on `Fw`
itself, `walFilesOpens Fw`: the probes give the form back for step 12, and `walFilesOpens_RT` turns it into `walFilesRT`
after step 12); 8 `wal.Unsaved.wp_filesFw` (b = false; `Warn` with `zap.Error` on `uerr`); 12 `specRestartAt Fw` skip arm
(`uint.Z σ.base.index' ≤ uint.Z m0.1`, `m0 := metaOf D`, `metaIs D m0`, `beExist` by `imageRestAt_ne_empty`); 14
`bootstrapWalDirWriteable.spec` (G9; G11); 16 `bootRestart.walFromSnap_wp`; 18 `bootstrapCluster` (`w ≠ null`); 19
`bootstrapStorage` (`wl ≠ null`); 20 `Finalize` haveWAL arm (`clusterImageOk_of_bkRestAt`,
`bootGo.withMemBkts_of_present`); 22-25 `snapCC_meta_open`, `smCC_setCS`, `bootRestart.confState_wp` (the contract's
`threadTok`), `csOwn_of_struct`, `csOptCC_of_ownCSM`, log line over `GetIndex.specCC`/`GetTerm.specCC`/
`ConfState.String.spec`/`zap.Uint64`/`zap.String`; 27 `bootstrapRaft` WAL arm (`snapArg_of_cc`, `hsOpt`,
`entsPtsZ_of_walEntsIn` with `walEntsSized` from the files' facts, `v3ConfStateIs_of_keys`); the end
`wal.Reopen.specSrv.law` (B1) to `wal.restartOk`, `bootClusterRowsR.spec` (R1), `bootOkR_of_parts` with `M = ∅`
(`memStorReg_register`). (2) The Link entries for the decided `?` laws with the core's line. (3) Case 2. (4) The
assembly with `tornObl` explicit.

## Handoff (2026-12-03, seventh session)

**Builds.** First: the sixth session's `Finalize` post (`bootNewPostIn`) and crash-law change, built at every leaf of
`bootstrappedCluster__Finalize`'s spec and `CrashInterim` plus `NewServerCrash`, the server `Link` and `Results` (36
targets, VM exit 0): nothing was broken, no fix needed (the callers already went through `bootNewPostIn_newPostK`).
Then the leaves below and the `HbootM` row (VM exit 0: the four new modules; `bootstrapBackend`, `BootRestartR`; the
34 leaves of `BootBackendR`, see the commit). tier-check and bounds-check (383 = baseline) pass.

**Done (leaves of the core, all built):**
- `RestartWalProbe.lean` (defs): `wal.Exist.wp_filesRT` (`true` on files of commit above 0) and `wal.Unsaved.wp_filesRT`
  (not `true`), over `walFilesRT ∗ walAreaHeld`, from the instance-quantified `wal.Exist.spec walCodec walSrvMr` /
  `wal.Unsaved.spec walSrvMr` (the core's binders, `?` in the Link, as decided).
- `BootRestartFs.lean` (defs): `bootFs.restartDir_touch`: `TouchDirAll(lg, d)` on `bootFs.restartDir d` gives an error or
  `bootFs.memberProbe d ∗ backend.onFs osAboveInv` (step 3's output is step 18's `memberProbe`; step 4's `osAboveInv`),
  from `∀ [fs instances], fileutil.TouchDirAll.specExisting`.
- `BootRestartConf.lean` (defs): `bootRestart.confState_wp`, step 23 whole: `buildConfStateFromV3store` from `threadTok ∗
  bootNewPostIn … (bootLeft N) … D` to `threadTok ∗ bootNewPool … D` and the keys (premise `membersDecode (rbData d.P D)`).
- `Spec/.../bootstrapBackendRestartAt.lean`: `bootstrapBackend.specRestartAt Fw` (the restart arm at a files form `Fw`),
  `bootstrapBackend.specRestartAt_R : bootstrapBackend.spec → specRestartAt walFilesR`, and **the torn arm's obligation
  `bootstrapBackend.tornObl := specRestartAt walFilesRT`** (named, not a hypothesis of anything yet). Design: the core
  is to be stated for every `Fw` with `Fw ⊢ walFilesRT` and `specRestartAt Fw` (only `bootstrapBackend` needs the files
  not torn; `IsDirWriteable`, the probes and `walFilesRT_walFilesSnapT` take `walFilesRT`), so `Fw := walFilesR` is the
  non-torn core and `Fw := walFilesRT` with `tornObl` the crash contract's case 1.
- **`bootBackendRowsR` gains a persistent row `#HbootM : bootMetaAt γA d.γB d.P d.be bk.be'`** (a strengthening of the
  proved `bootstrapBackend.spec`'s post; `bootstrapBackend.lean`'s four producing sites prove it from the `Hmeta` /
  `HbmN` they already build `HmetaB` from; `bootBackendRowsRAt` too). Why: step 16 needs the meta reads at a slot it can
  give back; `HmetaB` is a wand into `applyMeta`'s *existential* names, so after using it neither the `d`-slot nor the
  wand can be rebuilt. With `HbootM`: borrow a `metaSlot d.γB d.P d.be` (one `rdTok` of the slots, one `rdOpen` of
  `bootLeft`'s `bOpen 1`), `bootMetaAt_gate` with the apply thread's half (`Hthr`, a window state), `pureMeta_open_le`
  for the opener, and give the slot back. Not a contract or `bootOkR` change.

**Gaps found (report; not changed):**
- **(A1) The crash contract lacks the WAL area's facts** `WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r` (and
  `Fs.PathFits a.dir`): `bootstrapBackend`'s restart arm, `wal.Unsaved`, `bootstrapWALFromSnapshot` take them as premises;
  `srvFilesRTA` gives only `a.dir = srvWalDirOf dd`, `walAreaHeld` nothing pure about `a.r`, and `WalA` carries only
  `fits : DirFits dir`. The first start's area (`walAreaFresh`, `WalAreaFresh.lean:54`) states them. Proposed: a conjunct
  `WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r` of both cases' pure premise (or inside `srvFilesRTA`); the crash
  image's producer has them from the area's creation. Meanwhile the core takes them as its own premise.
- **(A2) `TouchDirAll.specExisting` enters the server Link as a `?` entry** (at the fs instances, proved in the WAL Link
  only: L1's case, as `bootstrapSnapshot`'s `hTouch`); not on the decided list by name.
- **(A3) `[ReceiptBoundLe GF (2^60)]`**: `bootstrapBackend` needs it; nothing in the contract gives it (`walAreaOk` has
  `2^62`, weaker). The assembly takes it as an instance (as `NewServer`'s context has it); the law's statement does not.

**Next, in order:** (1) step 16's leaf `bootRestart.walFromSnap_wp` (the slot borrow above; the `P` monotonicity
`□ ∀ k t, srvCIP … k t 0 -∗ srvCIP … k t (rtMax 0 σ.hs.Term')`, to write from `srvCIP`'s shape; `Hrt` to `rtMax 0 t = t`);
(2) the snapshot store (`sn.Metadata.ConfState = &cs`, inline: unfold `ownSnapCC`/`smPtsCC`, store, refold with
`csPts_csPtsCC` of `csOwn_of_struct`'s cell; the log line over `GetIndex.specCC`/`GetTerm.specCC`/`ConfState.String.spec`;
then `snapOptCC_snapOpt` to `ownSnapM … (walSnapCS σ cs)` for `bootstrapRaft`); (3) the spec `bootstrap.specRestartBranch`
(case 1, `∀ Fw`, the law's premises, the area facts) and its proof `bootstrap.wp_proofRestartBranch` in
`bootstrapRestartBranch.lean`, template `bootstrap.lean`, ending in `bootOkR_of_parts` with `M = ∅`; (4) the Link entries
(`etcdserver_bootstrap+RestartBranch`; `?` for `wal.Exist`/`Unsaved`/`TouchDirAll` at instances,
`bootstrapWALFromSnapshot`, `bootstrapWalDirWriteable`, `bootClusterRowsR`, `wal.Reopen.specSrv.law`); (5) case 2. The
law stays until (A1), `tornObl` and case 2 are settled.

## Handoff (2026-12-03, sixth session)

**Head**: the sortedness change, `Finalize`'s idle post, the leaves (`BootRestartR.lean`), all built and committed (see
the Packet's three sixth-session entries). The core `bootstrapRestartBranch.lean` is not written; the law stands; the
server Link is unchanged.

**Next**: the core over the canonical specs (template: `bootstrap.lean`'s first start). Step 23's sequence: split
`bootNewPostIn`'s `rbOwnIn ⊤` into `memberBkts` (`rbOwnIn_split_compl`), weaken the rest to `newPostK`
(`rbOwnIn_part`), `newPostK_bootNewPool`, split `bootLeft`'s `bOpen 1` (`bOpen_one_pool`), `bkRPool_intro`,
`buildConfStateFromV3store`, recombine (`bkRPool_shares`, `bOpen_one_pool.2`), then `csOwn_of_struct` and the store into
the snapshot's metadata. Step 16: `walFilesRT_walFilesSnapT`. The end: `bootOkR_of_parts` with `M = ∅`. Link: `?`
laws `∀ [instances], wal.Exist.spec …`/`wal.Unsaved.spec …` (as `openWALFromSnapshot.wp_proof`'s `hOpen`),
`wal.Reopen.specSrv.law`, `bootClusterRowsR.spec`, and `?` entries for `bootstrapWALFromSnapshot`,
`bootstrapWalDirWriteable`, `bootstrapSnapDirClean`; the core as `etcdserver_bootstrap+RestartBranch`.

## Handoff (2026-12-03, fifth session): B2 in; the core still blocked (new: the restart's cluster rows)

**Head**: B2 (above, "B2 done"), built and committed. The core `haveWAL` proof (`bootstrapRestartBranch.lean`) is not
started; `bootstrapCrashContract.law` stands; server Link unchanged.

**R1: decided (a), the law written (see "R1 decided (a)"); one follow-up open there: `γ.vs` sorted (the crash law
does not say it).** Original text:
**New blocker R1 (needs a decision; not on the decided list): `bootOkR`'s `#Hmembers` and `#Hisc` have no source on a
restart.** `bootOkR` needs `srvMembersDir …` (a WP of `Members()`, the ids `ps` in order, with `dir`) and
`clusterApplyRest bc.cl'`. On the first start they come from the `?` law `bootClusterRows.spec` (linked
`etcdserver_bootClusterRows: ?`), stated at `bootGo.memMap`/`bootGo.ps`/`bootGo.dir`; `Finalize`'s restart arm
(`bootClusterDoneR`) gives neither, and the first start's law does not apply at `(restModel 0 γ.boot L).mem` and `ps =
γ.vs` (`srvBootLogOk` does not say `γ.vs` is sorted, while `Members()` returns the ids sorted). The fourth session's
"L3, a lemma to write" covers `Hmembers` only if `Members()`' spec under the lock gives `srvMembersDir`'s order; `Hisc`
(`clusterApplyRest`, the cluster's apply-side resource) has no producer at all on this path. Options: (a) a restart
analogue `bootClusterRowsR.spec` (`?`), `isRaftCluster c ∗ clusterCid c cid ∗ clusterMem c mem ⊢ clusterMem c mem ∗
srvMembersDir c ps dir ∗ clusterApplyRest c` under premises relating `mem`, `ps` (sorted) and `dir`; (b) give
`Finalize`'s restart arm (`bootClusterDoneR`) the two rows, proving them where the first start's law is assumed (the
same gap as that law). Plan meanwhile: the core takes them as an explicit hypothesis, not linked without a decision.

**Still to do, in order:** the leaves (the snapshot conf-state write, `v3ConfStateIs` from the keys via
`membership.membersOf_decode`, `bootOkR_of_parts` with the registration `|==>` and the key-freshness premise, `Hrt` at
`σ.hs.Term'` from `bootBackendRowsR`'s `W64 0` by `bootstrapWALFromSnapshot`'s `rtMax`); the core (case 1 over
`walFilesR`, step 14 after `walFilesR_RT`, step 16's `walFilesSnapT` from `walFilesRT` purely at `d.cut = 0`; case 2);
the assembly with the torn arm and R1 explicit; then the Link (`?` entries for the decided laws) and the law's retirement
only if nothing is left. Notes for the core: `bootstrapBackend.spec` takes `[ThreadBoundLe GF (2^29)]
[ReceiptBoundLe GF (2^60)]` (the core takes the latter as an instance binder, the former from the new premise);
step 18 needs `bootFs.memberProbe` from step 3's `TouchDirAll.specExisting` post.

## Handoff (2026-12-03, fourth session): the core proof's inventory; stopped on four decisions

**Head**: this section, L2 (`RestartUnsaved.lean`, built on the VM, exit 0) and the merge of `origin/lean` (AR-11
landed; conflicts kept this branch's side: one `bootLen ≤ i` in case 1, `bootstrapAtR_of_crash` deleted; the merge's
targets InvCrashImage, NewServerRAt, NewServerCrash, CrashInterim and the server Link built, exit 0). The core `haveWAL` proof was not started: going
through Go's steps against the callee specs and the existing lemmas found obligations that need a new `?` law, a
callee spec change or a premise of the law, none of them on the decided list, so (per the rules) they are reported
here before anything is added. `bootstrapCrashContract.law` stands (interim, used by nothing; not in
`etc/tcb-baseline.txt` or any collection, so retiring it is deleting the `abbrev`). Server Link unchanged.

**Blockers** (decided the same day: see "B1-B4 decided" above; B2 awaits confirmation of an axiom change).
- **B1. `walReopened` to `wal.restartOk` (step 16 to `bootOkR`'s `Hwal`).** `bootstrapWALFromSnapshot.spec`'s post
  gives the reopened WAL at the area (`walReopened a inj id cid w σ Hs (snapPairOf …) σr`, `walOpenWFI` at the
  incarnation, the area's share back); `bootOkR` takes `wal.restartOk cfg id cid w σ Hs` (`WalApi.lean:888`, sealed),
  an open WAL at a `WalH` (`storage.walOpen h 1`: the shared handle `walOpenWS h.Sio …`, `walHistH h (walRestartHist
  Hs) true`, `walSyncedLb`, `walPurgeRight`, `walMetaIs`). No lemma bridges them, and `OpenWalDefs.lean`'s header
  already records why: (1) `walOpenWS_alloc` takes `walHdl Sio …`, which under `walCov Sio` (every `WalA` has it,
  `a.cov`) is `walOpenWFR … walFreshRoom i` (the handle's tail offset at most `2^43`), and no spec of `ReadAll` or
  `RecordSnapshotDrop` gives that room (the first start's analogue is the `?` law `wal.Create.specSrv`, STATUS
  "Hypotheses left"); (2) the history: `walHistH h (walRestartHist Hs)` from `walDiskAtI a.dir i d'` with `d'.H = d.H
  ++ walDropOps (walPendDrop …)` (`walReopened_hist`, `walDropOps_pendDrop` help) and a fresh `monoListAuthOwn h.γh`.
  Options: (a) a named `?` law at the server level, e.g. `bootstrapWalRestartOk.law : ∀ cfg a inj id cid w σ Hs s σr
  qp, a.dir = cfg.DedicatedWALDir' → walReopened a inj id cid w σ Hs s σr ∗ (the area's share
  `bootstrapWALFromSnapshot` returns) ⊢ |==> wal.restartOk cfg id cid w σ Hs` (stated in a defs module beside
  `WalApi`; discharged later by the WAL's room fact); (b) the room in `ReadAll`'s/`RecordSnapshotDrop`'s posts (WAL
  layer-1 work, `notes/wal-link-handoff.md` "nothing produces `walOpenWFR` yet"), then the bridge proved in `WalApi`.
- **B2. Step 23 (`buildConfStateFromV3store`) takes `backend.bkRPool ∗ threadTok`; `bootstrap` has neither.** The
  crash contract's pre holds no thread token (`NewServer.specC` has one, `"Htok"`, but does not lend it to
  `bootstrap`), and `bootOkR`'s `Hnew` (`newPostK … (bootLeft N)`) wants the constructor's `rdSlotsN` reader slots
  back, so no pool can be built and kept. `Finalize`'s restart arm met the same need with `Recover.specFolded`'s
  owned case (`rdTok ∗ bOpen qo`, borrowed from `newPostK`'s slots and `bootLeft`'s open token, given back). Options:
  (a) fold an owned-slot case into `buildConfStateFromV3store.spec` and `schema.membershipBackend
  .MustReadMembersFromBackend.spec` (both proved: `buildConfStateFromV3store.lean`, linked
  `buildConfStateFromV3store: schema_NewMembershipBackend schema_membershipBackend__MustReadMembersFromBackend`), a
  weakening of their pres, proofs re-done (the read transaction over a borrowed slot, as `bootstrapBackend`'s
  `ReadTx`/`Validate` and `Finalize` do); (b) the crash contract takes `threadTok` (and gives it back), `specC`
  lending its `Htok`: a contract change, and a pool would still have to be built from slots `Hnew` needs back.
  Proposed: (a).
- **B3. Step 27 (`bootstrapRaft`'s WAL arm) takes `mt.nodeID' ≠ 2^64-1 ∧ mt.nodeID' ≠ 2^64-2`** (raft's local
  message targets; the first start's `bootstrap.spec` takes `bootGo.idRaftOk` for it). `mt.nodeID'` is the WAL
  metadata's `id`. Nothing gives it: not the contract's pure premise, not `CrashInterim`'s law premises (`γ.vs = ps`,
  `ps ≠ []`, `ps.Nodup`, `W64 0 ∉ ps`, `id ∈ ps`, `srvBootLogOk ps γ.boot`, `dir`), not `srvBootLogOk` (it constrains
  the entries, not the ids' values). Proposed: a premise of the law beside `W64 0 ∉ ps`: `∀ p ∈ ps, p ≠
  W64 18446744073709551615 ∧ p ≠ W64 18446744073709551614` (or of `id` only), which the deployments' `ps` meet by
  `decide`. (A premise of the interim law, not of a top-level statement; but a change of the statement to prove.)
- **B4 (to check). Step 27's `σ.b = 0 → σ.base.term' = W64 0`.** `walReadFacts σ`'s I4 gives `σ.base = (m.Term',
  m.Index')` for the snapshot record `m`, not `m.Term' = 0` when `m.Index' = 0`; `walFilesFactsC` gives `walRead Hs = some
  σ` and the commit facts, nothing on a snapshot record's term at index 0. If `walRead`'s fold does not imply it, the
  contract needs it (a conjunct of the pure premise, as `walReadFacts`; raft's WALs have it: the first record is
  `walpb.Snapshot{}`).

**Solvable with existing lemmas (no decision; checked while inventorying).**
- Step 16's meta view: borrow a `metaSlot` (`rdTok` from `newPostK`'s slots, `bOpen rdOpen` from `bootLeft`'s), apply
  `HmetaB` to get `applyMeta γA be`, keep its persistent `bootMetaAt` and use `bootMetaAt_gate` (`BootMetaView.lean`,
  at the window state of `Hthr`, `bootWinSt`) for `bootstrapWALFromSnapshot`'s `isMetaBackend` and the opener
  (`pureMeta_open_le`, `i ≤ σ.commit`); afterwards rebuild `HmetaB` from `bootMetaAt` (`applyMetaAt_of_boot`) and
  give the slot back. `γA.ph`/`d.γB` names by `HγB`.
- Step 16's raft term: `Hrt : ciRaftTerm γA.ci (W64 0)` (`bootBackendRowsR`) to `ciRaftTerm γA.ci (rtMax 0
  σ.hs.Term')` = `σ.hs.Term'` (`bootOkR`'s `Hrt`); the `P` monotonicity premise from `srvCIP`'s shape (to write).
- Steps 6/8: `wal.Exist`/`wal.Unsaved` at `a`'s instances, the AU by `au_own` on `walDiskAtI a.dir i d`; the whole call
  permission from `walAreaHeld`'s half and `walFilesRT`'s half (both `callKey a.R _`, the root's); `Unsaved = true`
  excluded by L2, **done**: `walFilesFactsC_not_blank` (`RestartUnsaved.lean`, defs; `walRead_blank_commit`: a blank
  history reads as commit `0`), against `0 < bootLen ≤ σ.commit`.
- Step 20: `beExist` by `imageRestAt_ne_empty` (case 1) / `D ≠ ∅` (case 2); `clusterImageOk` by
  `clusterImageOk_of_bkRestAt` (`SnapRecvFacts.lean`); `bootGo.withMemBkts_of_present` for `Finalize`'s data.
- Step 28: registration by `memStorReg_register` with `M = ∅` (the freshness premise of the core lemma, so the
  graceful contract can reuse it with AR-10's witness).
- Steps 22-24 (the snapshot's conf state written through `sn.Metadata.ConfState = &cs`): a lemma from `ownSnapCC
  bk.snapshot' … ⟨none, some ⟨co, base⟩, []⟩` and the fresh `cs` to `snapArg bw.snapshot' (DFrac.own 1) (walSnapCS σ
  cs)`, plus `v3ConfStateIs Dn cs` from `buildConfStateFromV3store`'s keys (`membersOfBk`): both to write, sized ~100-200
  lines each (no existing lemma; `ownSnapCC_of_struct`, `InvSnapSend.lean:154`, goes the other way).
- `Hmembers`/`Hrmsi`/`ps` (L3): from `bootClusterDoneR` (`isRaftCluster`, `clusterMem` at `(restModel 0 γ.boot L).mem`),
  `RaftCluster.Members`' spec under the lock and the static-membership premise: a lemma to write (bootOkR's
  `Hmembers` is a WP, so the lemma takes the `Members` spec as a hypothesis).

**What's left, in order** (replaces the third session's item 1; its items 2-4 stand):
1. The decisions B1-B4. Then the leaves: the snapshot conf-state lemma, `v3ConfStateIs` from the
   keys, L3 (`Hmembers`), `bootOkR_of_parts` (inputs: the records, `%Hprt`, `wal.restartOk`, `#Hss`, `bootRaftBuiltR … cs
   bv` with `⌜v3ConfStateIs D cs⌝`, `memStorRegAuth M` with `⌜M !! bv.storage' = none⌝`, `bootClusterDoneR`, the ids'
   facts, `bootBackendRowsR`'s rows with `Hrt` at `σ.hs.Term'`, `bootBackendNew`; output `|==> bootOkR`).
2. The core (`bootstrapRestartBranch.lean`), case 1 over `walFilesR`, case 2, the assembly with the torn arm explicit;
   the `?` entries and `python3 etc/gen-link.py --server`.

## Handoff (2026-12-03, third session, end)

**Head** `s5-bootstrap/2026-12-02` (`git log`; last commit "crash contract: srvRestartDirs and the snapshot
directory's handle"). VM builds of the changed modules and their direct importers, exit 0; tier-check and bounds-check
pass. The second session's handoff (below) is superseded where this says so.

**Done this session** (Packet above): `TouchDirAll.specExisting` takes `.touch` absent or a file (proved, folded);
`WriteFile.specTruncS`/`IsDirWriteable.specFile` give a printable error; G3's law widened to the snapshot directory's
restart prefix; `bootstrapSnapshot.spec` folded with its restart arm, proved; `srvRestartDirs` and the `snapDirInvH`
handle in both cases of the crash contract. Obligations 1, 2 and 5 of the second session's list are met at the
statement level (the contract holds the resources; the specs take them).

**Not done: the core `haveWAL` proof (item 3).** No proof module yet; nothing added to the server Link (the `?`
entries for `wal.Exist`/`wal.Unsaved`, the G3/G9 laws and L1's `openWALFromSnapshot`/`recoverSnapshot`/
`bootstrapWALFromSnapshot` go in with the proof that takes them as binders: an entry is a binder of a `wp_proof`).
`bootstrapCrashContract.law` stands (interim, used by nothing). **The exact remaining obligation**: a theorem
`bootstrap.wp_proofCrashCore` (a new proof module, `bootstrapRestartBranch.lean`) stating, for case 1's binders
with `walFilesR` in place of `walFilesRT` (the non-torn core; the torn arm an explicit hypothesis of the lemma that
assembles the contract), the triple of `bootstrap` from the contract's pre, over: `TouchDirAll.specExisting` (both
directories, from `srvRestartDirs`; on success `.touch` none gives `bootFs.memberProbe` of the member directory for
step 18), `bootstrapSnapshot.spec` at `fresh = false` (its `osAboveInv` from `restartDir`'s), `NewRoundTripper`,
`wal.Exist`/`wal.Unsaved` at the area (`?`), `bootstrapBackend.spec`'s restart arm, `bootstrapWalDirWriteable.spec`
(G9, `?`), `bootstrapWALFromSnapshot.spec` (`?`, L1), `bootstrapCluster.spec`'s WAL arm, `bootstrapStorage`,
`Finalize`'s restart arm (`beExist` by `imageRestAt_ne_empty`), `buildConfStateFromV3store` and the log line,
`bootstrapRaft`'s WAL arm, then `bootOkR` from the parts (no `bootOkR_of_parts` lemma exists yet: the analogue of
`bootOk_of_parts`, sized like it) with `M = ∅` for the registration. Then case 2 the same with the recovery, and the
contract's assembly; then the law retired.

**What's left, in order** (replaces the second session's list's item 1; its items 2-5 stand):
1. The core proof above, with `bootOkR_of_parts`; the `?` entries and `python3 etc/gen-link.py --server`.
2. The torn arm ((W), (S)); the crash contract from `walFilesRT`; the law retired.
3. etcd-grove-03's side: the crash image's rows for `srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp)` and now
   `srvRestartDirs` (the data and member directories' rights; the handle is the image's); `memberProbe`'s widening
   (above) if the first start's coverage is wanted.
4. AR-11's excluded cases; etcd-grove-03's third case; F1 (discharges G3's widened law); AR-10 graceful;
   `bootstrap.wp_proofRestart` from the same core proof.

## Handoff (2026-12-03, second session, end)

**Head** `s5-bootstrap/2026-12-02` (see `git log`; last commit names "wp_proofC graceful case restored"). VM builds: the
changed modules and every leaf of `InvCrashImage`/`ImageNonEmpty` (`etc/importers.py --leaves`), exit 0;
tier-check and bounds-check pass.

**Done in S5**: G5, G6 (callee specs re-proved), the G3 and G9 `?` laws (not yet linked), AR-10's crash half, G7 (b)
(case 2's `D ≠ ∅`), G7 case 1 (`imageRestAt_ne_empty`), the crash contract restated (G1/G2/G4/G5/AR-11; Packet
above). Neither contract is proved: `bootstrap.wp_proofRestart` (axiom) and `bootstrapCrashContract.law` (interim,
an `abbrev` used by nothing and in no TCB baseline or collection) stand. Server Link unchanged.

**Why the `haveWAL` proof (item 3) did not start: the remaining obligations, in Go's order.** The core proof meets
steps whose resources the restated crash contract does not hold and whose addition is not decided:
1. **Steps 2-3** (`TouchDirAll(DataDir)`, `TouchDirAll(MemberDir)`: `TouchDirAll.specExisting`): the data and member
   directories' spines, call permissions, `.touch` claims and `osAboveInv`. Neither the contract nor
   `srvCrashImageAt` holds anything of these directories (G3's data/member part: a restart analogue of `wal.bootRes`,
   e.g. `memberAreasR dd`, to be decided as a contract conjunct and a crash-image row).
2. **Step 4** (`bootstrapSnapshot`): its spec has no restart arm (its pre is `bootFs.dirFresh member`). The arm needs
   the snapshot directory's `.touch` claim and the handle `snapDirInvH` for G3's `?` law `bootstrapSnapDirClean.spec`;
   the handle enters the contract only with (S). Then `snap.New` for `bootOkR`'s `#Hss`.
3. **Steps 6, 8** (`wal.Exist`, `wal.Unsaved` on the restart's area): their specs exist (`Spec/.../storage/wal/
   Exist.lean`, `Unsaved.lean`), at a `WalA`'s instances; in the server Link they are L1's case, so `?` entries like
   `openWALFromSnapshot`/`recoverSnapshot`, which the decided list (G3, G9, L1's two) does not name: to decide.
4. **Step 12** (`bootstrapBackend`): takes `walFilesR` (not torn); the contract gives `walFilesRT`. Telling the
   torn case apart needs the WAL's torn authority (`walTornI` is a fragment of a ghost map the WAL invariant holds),
   so the torn arm is (W)/(S)'s; the non-torn core takes `walFilesR`.
5. **Step 18** (`bootstrapCluster`'s restart arm): `bootFs.memberProbe (DataDir/member)`, the member directory's
   `.touch` claim: obligation 1's resource, which step 3 gives back.
The other steps (14, 16, 19, 20, 22-27, 28) have their specs or `?` laws: step 20's `beExist` is
`imageRestAt_ne_empty` (case 1) and `D ≠ ∅` (case 2); step 28's freshness is `M = ∅`.

**Decisions of 2026-12-03 (the coordinator, after the above) and what the first of them meets.** Decided: the crash
contract gains a restart-area conjunct (`srvRestartDirs …`: the data, member and snapshot directories' resources) and
the `snapDirInvH` handle as another conjunct; `bootstrapSnapshot.spec` gains its restart arm (folded); `wal.Exist` and
`wal.Unsaved` become `?` entries of the server Link; the torn arm an explicit hypothesis of the core lemma. **Found
before adding them (reported, not done): the snapshot directory's `.touch` claim cannot be in `srvRestartDirs`.**
`bootstrapSnapshot`'s restart arm starts with `TouchDirAll(cfg.SnapDir())` (`bootstrap.go:247`; on error `Fatal`),
whose spec (`TouchDirAll.specExisting`) takes the whole claim on the directory's name `.touch`. In the restart's image
that claim is inside the snapshot directory's invariant: `snapDirInvK` keeps `snap.snapDirOwn`
(`snap/Defs.lean:185`), `osNames J (.except snapDirNames) (own 1)`, and `snapDirNames` (`db` and the
`<16 hex>.snap.db` names) does not contain `.touch`. So, as with G3's `RemoveMatchFile`, no separate conjunct can
own it. Options: (i) widen G3's `?` law to the snapshot directory's whole restart prefix (`TouchDirAll(SnapDir)` and
the three `RemoveMatchFile`s over `snapDirInvH`, one law), or add a second named `?` law for `TouchDirAll(SnapDir)`
over the handle (true of Go: the probe writes and removes `.touch`, a name no holder of the invariant reads; F1's
shared-mode `os.Remove` and a shared-mode `WriteFile` would discharge it); (ii) carve `.touch` out of `snapDirOwn`
(`.except (".touch" :: snapDirNames)`) and give it to `srvRestartDirs`: a change of snap's sealed invariant and of
the first start's `bootstrapSnapshot` post. The data and member directories' `.touch` claims are unclaimed elsewhere
and fit `srvRestartDirs` as planned (a predicate like `bootFs.memberProbe` with `osAboveInv`, which `TouchDirAll`
gives back on success). A coverage note for the crash image's producer: a crash between `IsDirWriteable`'s
`WriteFile` and `Remove` leaves a `.touch` file, which `srvRestartDirs`' "`.touch` names nothing" excludes (as
`bootFs.memberProbe`'s docstring says of the first start).

**What's left, in order:**
1. Decide the snapshot directory's `.touch` (options (i)/(ii) above); the rest of obligations 1-3, 5 is decided.
   Then `srvRestartDirs` and the `snapDirInvH` conjunct (before/after in the Packet), `bootstrapSnapshot`'s restart arm (folded into its
   one spec), and the core `haveWAL` proof over `walFilesR` (the new storage key's freshness a premise), adding the
   `?` laws to `etc/link-lean-first-server.txt` as used (`python3 etc/gen-link.py --server`).
2. The torn arm: (W) (VSE's canonical torn post: snapshot records of the synced history; W1's `Typ89`; the post
   after `Repair`'s truncation) and (S) (the snapshot directory's handle and `walDanglingValid` in the pre; the
   dangling arm into `recoverSnapshot`/`bootstrapBackend`; `openWALFromSnapshot`'s `Fatal` by `walFilesSnapT`'s torn
   disjunct). Then the crash contract from `walFilesRT`, and `bootstrapCrashContract.law` retired (delete the
   `abbrev`).
3. etcd-grove-03's side: the crash image's files row `srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp)` (the graceful-image
   case of `NewServer.wp_proofC` goes through `specC`'s `#HbootG`, restored).
4. Later, AR-11's excluded cases (not started): `i < bootLen ≤ σ.commit` (the backend's prefix membership) and
   `σ.commit < bootLen` (Go's first-start branch after `wal.Discard`); and (S6's G12b, 2026-12-03) case 2's
   `σ.b < bootLen` (`notes/bootstrap-restart-s6.md`, "Later cases").
5. etcd-grove-03's third case (below), F1 (discharges G3's `?`), AR-10 graceful (the `memStorMeta`-return route),
   then `bootstrap.wp_proofRestart` from the same core proof.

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
