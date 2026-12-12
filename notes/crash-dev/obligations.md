# K3: the obligation map of the crash-safety skeleton (2026-12-11)

Compiled by the d4 hSC lead's helpers from the skeleton on `d4-skel/2026-12-11` @ `9a900a975e` (read-only; nothing built
for it). The skeleton proves, with no `sorry` and no axiom in `skel/`:
- `etcd_bootonly_robust_img : etcd_bootonly_robust.spec` (`skel/BootOnlyImgLinked.lean`), over `Skel.ImgOpenLaws`;
- `Skel.etcdBootCOff_img` (`skel/ThmAImageLinked.lean`), theorem A's first class, over `ImgR.Hyps` and
  `Serve_dist.specCanonOffNone`.
Both go through `laws_imgR`, which needs `ImgR.Hyps R` per member: `specs : ImgR.Specs`, `cmp`, `rel`, `fr : FreshSpecs`,
`newServer`, and the families of `ImgR` (including `K : SkelK`: `P`, `αw`, `αd`, `Clb`). This table is the fill-in plan:
one row per hypothesis, and the true remaining size.

## Findings from compiling the map (not etcd bugs: our statements or plan)

- **Milestone 1 is tied to the restart obligations as stated.** `ImgOpenLaws` → `ImgR.Hyps` contains `specs : ImgR.Specs`
  (`dataOpen`, `walOpen`, `raftOpen`, `protoCrash`, `protoRest`, `restTransfer`), which cannot be discharged emptily.
  Row F6: premise the image-side fields on "the disk is at an image", so the boot-only proof can pick a realization where
  they hold vacuously.
- **`FreshSpecs.crashR` and `FreshSpecs.rh` look false for theorem A** (risk 1). A fresh-booted generation runs `Start` and
  Saves, yet the fresh keep has no live WAL representation and `imgR_freshCrash` always returns `.fresh`. Fine for
  milestone 1 (no Save). `rh` also takes `raftState init` from one `RH` family shared with the restart path (risk 4).
  **Fixed** (branch `d4-skel-keep`): the fresh keep has a handover cell, and `rh` is gone. See risks 1 and 4 and rows C6, C13, D15, E6, E9.
- **`ImgR.Specs.protoCrash` is stronger than needed** (risk 3): it quantifies `m` independently of `w`; tie it to `recover`.
- **The trust boundary is unchanged.** Every axiom of both theorems is already in `etc/tcb-collections/etcd-dist.txt` on lean
  `bb1e6a39c9`; `bootstrap.wp_proof_dist` is not used.
- The helpers' `wal.go` line numbers in their handoffs are from another revision; this table uses the fork pin `ffcd2bf6`.

**Direct and indirect rows.** *Direct* rows are fields or families the theorems take. *Via X* rows are hypotheses
(`abbrev …spec/…law`) of the skel lemmas a direct row's proof is planned to use (`BootFreshWalk`, `MemberR`, `WalLive`;
neither theorem imports `BootFreshWalk`).

**Abbreviations.** `K/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/skel/`;
`S/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`; `R/` = `S/robust/`;
`D/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`; `C/` = `D/crash/robust/`;
`W/` = `Proof/go_etcd_io/etcd/server/v3/storage/wal/`.
**Refs.** `lean` = `bb1e6a39c9`; `archive` = `origin/d4-hsc-integ/2026-12-11`; Go = fork `upamanyus/etcd` @ `ffcd2bf6e`;
raft @ `d2c16c55`.
**Closeness.** *done*: proved, use as is; *adapt*: statement close, strip overlay; *re-prove*: mine lemmas, new statement;
*new*: nothing exists; *unverified*: not checked against the file.

| # | hypothesis (Lean name, file) | what it says | Go (fork file:line) | I-x | existing proof (ref), closeness | size |
|---|---|---|---|---|---|---|
| **A** | **K1-level pure laws through the maps** | | | | | |
| A1 | `FreshSpecs.ifFirst` (K/FacadeFresh) | `armU [] none DA.fresh`: empty directory is I-F at the empty log | bootstrap.go:52-76 | I-F | K1 `IF` at `none` vacuous + `αw none = none`, `αd DA.fresh` empty (B7/B8); new, trivial | 10-20 |
| A2 | `FreshSpecs.ifCrashU` = `IF_crashU.law` | arm U's pure part survives `walAbsCrash × dataCrashPU` (D3-13) | wal.go:1368, tx.go:615-624 | I-F, I-B | K1 `IF_crash`, `bootStage_img`, `walAbsCrashG`, `αw` commuting with crash; new | 30-60 |
| A3 | `FreshSpecs.ifCrashR` = `IF_crashR.law` | `MOk` and a data crash give arm U at `made md [] 0` | wal.go:131-287 | I-F, I-B | K1 `IF_unborn`, `bootStage_img`, MOk's I-B; new | 40-80 |
| A4 | `IF_createMOk.law` (K/MemberU), via G1 | arm U + a backend gives `MOk C (αd d) [0]` | wal.go:209 (index-0 snapshot record) | I-F, I-S | K1 `IF_create`, `IF_unsaved_dataOk`, `dbOK_zero`; new | 30-60 |
| A5 | `IF_removed.law` (K/MemberU), via G1 | arm U kept by `DA.removed` | bootstrap.go:302-320 | I-F | K1 `IF_empty`/`IF_congr` + `αd` of `removed`; new | 15-30 |
| A6 | `IF_discard.law` (K/MemberU), via G1 | no backend gives arm U at `none` | bootstrap.go:89-96, unsaved.go:105-120 | I-F | K1 `IF_discard`; new | 15-30 |
| A7 | `IF_open.law` (K/Specs/BootOps), via G1 | arm U kept by `openStep` (empty backend is preCreate, D3-13) | bootstrap.go:322-345 | I-F, I-B | K1 `bootStage_img` + `αd` of the empty bolt image; new | 20-40 |
| A8 | `IF_preImage.law` (K/Specs/BootOps), via G1 (D3-13, 2026-12-11) | arm U at `none`: the held backend is `bkPreImageU` | bootstrap.go:118 before :126; :75-96 | I-F | K1 `IF` at `none` (`preCreate`), `preCreate_dataOf`; DONE `skelK_IF_preImage` (MapsLaws) | done |
| C8 | `walU.isNone.law W (D.M \ memberUN)` (K/Specs/BootOps), `walkF.hyps.wn` (D3-13) | `isWalStoreU γw` agrees with `walAbsU ½ w` only at `none` | wal/util.go Exist, bootstrap.go:75, unsaved.go:114-117 | I-F | WAL store: open `storeInv`, pin's made bit false (`isWalStoreU`'s `walStoreAtF (i,p,false,x)`) = `walIsMade w`; new | 30-60 |
| D8' | `DataUI.preFinU` (D3-13): minted by `FreshSpecs.alloc`, held in arm U (`memberInvU`'s `FU`), returned at `Create`'s commit, consumed by `dataU.Finalize.spec`, taken by `crashU` | `Finalize` not run this generation | bootstrap.go:118, :126; auth/store.go:998-1020 after bootstrap | I-F | data store: `(stage pre ∗ payload commits preCreate) ∨ (stage fin ∗ preFinU)` in its invariant; D3 (bootstrapBackend α carries `bkPreImageU`), D6 (crashU gives `dataCrashPU`), D7 (alloc), Finalize re-proved | 200-500 |
| **B** | **K1's Params over the real image** | | | | | |
| B1 | `SkelK.P` types and ops (`Ent`, `KV`, `Conf`, `Md`, `kv0`, `applyE`, `confAt`, `sessions`, `compactStep`, `createMeta`) | K1's model of entries, KV image, ConfState | server.go:1930, hooks.go:45-61 | I-B, I-L, I-M | `srvImageOn` (design §4), `mvccImage`, `bkImg` (D/crash/BackendImage, lean); adapt. M1 may use a trivial `KV` | 150-300 |
| B2 | `P.kvEq` and its equivalence fields | ≈ is compaction freedom | kvstore_compaction.go:28, kvstore.go:213-216 | I-B | `mvccImage`'s `c`/`u` (Spec/.../mvcc/EtcdBackend:59); adapt | 100-250 |
| B3 | `P.kvEq_apply` | ≈ is a congruence for apply | server.go:1930-1991, kvstore_txn.go | I-L, I-B | new (K1's skeleton assumption); **risky** | 800-2000 |
| B4 | `P.sessions_zero` | an entry with no lock session writes nothing | server.go:1985-1991, :2054-2057 | I-L | CHECK §1; new | 50-150 |
| B5 | `P.compactStep_eq` | a compaction batch stays inside ≈ (E1) | kvstore_compaction.go:28-96 | I-L | `mvccImage` compaction rows; new | 100-300 |
| B6 | `P.createMeta_eq` | `CreateMetaBucket` invisible to ≈ (E2) | bootstrap.go:342, schema/bucket.go | I-L | new | 30-80 |
| B7 | `SkelK.αw` (`rsOf`) | `Robust.WalAbs` → `WalAbsG Md (RS P)`, commuting with crash; unborn ↦ unborn | wal.go:561, bootstrap.go:515-554 | I-W, I-R | `walAbsCrash` laws (R/Abs), `walAbsOfHist` (R/WalReads); new | 150-300 |
| B8 | `SkelK.αd` (`dataOf`) | `DA` → `DataAbs` (ci from meta bucket, kv, conf); `removed`/`openStep`/`fresh` laws | schema cindex.go:97-101, hooks.go:45-61 | I-B, I-S | `imageRestAt` (S/InvImage:216), `bkPreImage`/`bkBootData` (KBnoneWitness); new | 250-500 |
| B9 | `SkelK.Clb` + `Clb_persistent`/`Clb_timeless` | committed-log lower bound via the entries' map | raft log.go | I-R | `isCommittedLogLb` (raft InvNode); adapt | 30-80 |
| B10 | `ImgR.Hyps.cmp` = `Clb_cmp.law` (K/Specs/WalLive) | two bounds are prefix-comparable | — | I-R | `isCommittedLogLb_agree` (raft InvNode.lean:139); adapt | 50-120 |
| B11 | `ImgR.RecRel`, `ImgR.Hyps.rel`, `FreshSpecs.relFresh` | facade `MemberDur` vs K1's: fresh↔fresh, image→image | bootstrap.go:52-158 | (realization) | `absOf` (R/Abs:147-168) as ancestor; new (risk 3) | 50-150 |
| **C** | **WAL component (unborn and live)** | | | | | |
| C1 | `ImgR.FW : WalUI` and `ImgR.RestW` | unborn store (`walRepU`), closed WAL at rest | wal.go, unsaved.go | I-W, I-F | `walStore`, `walRep` (R/WalStore:59,148, lean); m1-walu F1/F2 drafts; adapt (drop `walLentAt`, `γk`) | 400-700 |
| C2 | `walU.Exist.spec`, via G1 | a read; `true` gives `walSeenU` (F1) | util.go:36; bootstrap.go:76 | I-F | `wal.Exist.wp_proof` (W/Exist:177), `walStoreF_probe`; adapt | 200-300 |
| C3 | `walU.Unsaved.spec`, via G1 | after `true`, returns `(true, nil)` (FsNoErr) | unsaved.go:36; bootstrap.go:89 | I-F | W/Unsaved:208, `walStoreF_unprobe`; adapt | 200-300 |
| V32 | `robust/NewServerFacade.lean` (6) `MemberDiskI.start.law` at `ImgR.IB` (`ImgR.Hyps.start`) | crash-aware `EtcdServer.Start` from `builtI`'s row | real | theorem A | V | real (M2) | K3 hypothesis: from `BuiltC` ∗ the Start kit and the thread token, `Start` (`server.go:531`) runs `fresh_handover` (C14, D15) before the raft loop's first `Ready` (`server.go:601` → `raft.go:182`) and gives `memberUpLK true …` with the split's rows; at an image `wp_Start_builtLK` after the split (as `MemberDiskI.start_of_none`) |
| V33 | `robust/NewServerFacade.lean` `MemberDiskI.Laws.start`'s default | `MemberDiskI.start_of_none` (`builtO = none`) | proved (`MainLogger.startB_builtLK`: `memberBuiltLK_split` + `wp_Start_builtLK`) | `I_slot`, `I_comp` | V | real (proved) | old realizations unedited |
| C4 | K/FacadeImage `ImgR.BuiltC` (new family) | the crash-aware built rows | realization of G2 | both | C | constraint | `memberBuiltLK`'s rows with the server's built row at the backend's crash tag (`some i0`), the snapshot/stop rows from the data store's code handle, no `SrvLent` (DECISIONS.md "Law (4)'s post", option (1)); (4) at `.fresh` must give it with the Start kit (G2) |
| C4 | `walU.Discard.spec`, via G1 | `w ↦ none` committed at the first rename | unsaved.go:105-120 (:114, :117) | I-F | W/Discard:133, `walDiscAU1/2` (R/WalFreshDiscard); adapt | 300-400 |
| C5 | `walU.Create.spec`, via G1 | `none ↦ made md [] 0` with the mark, after the parent fsync | wal.go:131-287 (:269, :283) | I-W, I-F | W/Create:535, `walStoreF_rename`/`createEnd`, `btfCreUpd` (C/BtFCreateC, archive); adapt | 600-900 |
| C6 | `FreshSpecs.crashU`/`crashR`, WAL conjunct | unborn store crashes to `walAbsCrash`, or to `made md [] 0` once Created; both take the pre-handover parts `PreW`/`PreD` (only claimed of a store not handed over) | wal.go:131-287 | I-W | `walRep_crash` first two arms, `walUnn_crash_none` (R/WalStoreCrash); adapt. Risk 1 fixed: claimed only before the handover (no Save, no apply) | 400-700 |
| C13 | `ImgR.PreW`/`PreD` + `FreshSpecs.preT` (K/FacadeImage, K/FacadeFresh) | the unborn stores' exclusive, timeless pre-handover tokens; `alloc` returns them | wal.go:131-287; bootstrap.go:302-345 | I-W, I-B, I-F | new (a token in each store's unborn invariant) | 20-60 |
| C14 | `ImgR.walHandover.spec` (K/FacadeFresh), at `Start` (since `d4-skel-fix`; was inside G1) | at `EtcdServer.Start` (`server.go:531`; until `d4-skel-fix`, `Create`'s return): the handle, the code's `walAbsU ½ w` and `PreW` give the WAL's live keep (`walLiveInv`, `walAbsU 1`), its crash law (`walKeep_crash.spec`) and `CodeW`; the unborn invariant keeps only the mark | bootstrap.go `bootstrapNewWAL` after wal.go:102-283 | I-W, I-R, I-S | `walLive_alloc` (K/WalLive, done) + the store's handover (Task 1's `walRepU` without the lend); `walOpen` at a first start; new | 300-600 |
| C7 | `FreshSpecs.alloc`, WAL part | `RestW` gives the store and `walAbsU ½` | — | I-W | `compWalNone_of_freshA` (C/CompFirst); adapt | 150-300 |
| C8 | `ImgR.Specs.restTransfer`, WAL part | closed WAL files cross `Fs.crashRest` | — | I-W | `walDiskAt_crash_keep` (W/Crash:1204); adapt | 150-300 |
| C9 | `ImgR.Specs.walOpen` | from `RestW`, `Clb`, `WOk`, receipts: the WAL keep, mark `WH`, `CodeW` | bootstrap.go:847-891; wal.go:414, 561, 973 | I-W, I-R, I-S | `walStoreR_alloc` etc. (R/WalRestart*), `walLive_alloc` (K/WalLive, done); re-prove | 1500-2500 |
| C10 | `walKeep_crash.spec` / `walLive_crash.spec`, inside C9 | live WAL crashes to `w'` with `WOk`, receipts, `RestW`, `ProtoX` | raft.go:264-296; wal.go:1341-1372 | I-R, I-W, I-S | `rnDurK_crash_law_holds` (S/InvWalCrashLaws:262), `walRepR_born_crash`; adapt to `walAbs` | 1000-2000 |
| C11 | `walSave`/`walSaveSnap`/`walSync.spec` (K/Specs/WalLive), via C9/G3 | each write an update over `walAbsU 1` (`rnDurInvK` + `walAbs`, design §3) | raft.go:269, :276, :291; wal.go:1489, 1552, 1368 | I-W, I-S | `rnDurInvK` Save proofs (S/InvWalCrash:542), `saveRel_ok`/`syncRel_ok` (done); re-prove | 1800-3000 |
| C12 | `walCatchUp.spec`, via G3 | catch-up's `SaveSnapshot(ci)`+`Save`+`Sync` as one synced write | bootstrap.go:782-846, :877 | I-CU | `brHInv` (C/BrHist, scratch `d4-hsc-bootfix`), `walBootSaved*` (scratch `d4-hsc-boot1p`); re-prove | 1000-2000 |
| **D** | **Data component** | | | | | |
| D1 | `ImgR.FD : DataUI` and `ImgR.RestD` | store at boot stages (S2, KB = bootStage), directory at rest | storage/backend.go:82; bootstrap.go:302-345 | I-B, I-F | `dataBodyAt`/`dataStore_nest` (R/DataRep); m1-datau draft; re-prove (drop DataCl/KB/γco) | 1000-1500 |
| D2 | `dataU.removeBackendDurably.spec`, via G1 | `d ↦ d.removed` at the directory fsync | bootstrap.go:302-320 (:314) | I-F, I-B | S/removeBackendDurably + DataRep rows; adapt | 300-500 |
| D3 | `dataU.bootstrapBackend.spec`, via G1 | `d ↦ openStep d` at `syncBackendDir`; `backendU` in crash mode | bootstrap.go:322-345 | I-B, I-F | `dataOpen0K` (R/DataFirstOpen), DataFirstOpenNew (archive), DataBootF; adapt | 800-1200 |
| D4 | `dataU.bootstrapSnapshot.spec` (+ 2 `TouchDirAll`), via G1 | no abstract change; snapshotter handle | bootstrap.go:63-70, :242-286; fileutil.go:36-84 | I-S | DataTouchM, DataBootF; `TouchDirAll.specTouchDir` (branch `d4-hsc-m5b`, done); `DataSnapLend` (archive); adapt | 300-400 |
| D5 | `bootCert.law` (K/Specs/BootOps), via G1 | opener's `kbIcLaw` at bootStage (cindex 0 at boot) | bootstrap.go:324; hooks.go:45; schema cindex.go:97-101 | I-B, I-F | `kbIcLaw` (InvBackend:2217), D/crash/KBStep; new (risk 6) | 150-400 |
| D6 | `FreshSpecs.crashU`/`crashR`, data conjunct (`dataCrashPU` for `crashU`, given `preFinU`, D3-13; `dataCrashP` for `crashR`/`crashRS`) | data crash keeps `snaps`; each backend preCreate (crashU) / bootStage (crashR) or already held | tx.go:615-624 | I-B, I-F | `dataBody_crash` first/opened/moved/run (R/DataCrash:2142-3560), `dbKeepF_crashD`; re-prove without KB. **Over the real image (B8 step 3, 2026-12-11, `skel/MapsLawsR.lean`):** at
`skelKR`, `dataCrashP` (for `crashR`/`crashRS`) needs each backend the crash leaves (and does not already hold) to be a
**boot stage in K1's terms**: stored index 0 **and** its `KVImg` ≈ the start state (`bootStage (skelPB …) (dataOfR confOf
D0)`, `skelKR_dataCrashP_of`'s premise). The index alone sufficed only at milestone 1's `Unit` image. So the caller must
show what `NewServer`'s constructors and `Finalize` commit at ci 0 (auth buckets at revision 1, `SetBackend`, the
`ForceCommit`s: risk 5) decodes (`kvImgIn`) to a state ≈ `kvStart`. `dataCrashPU` (`crashU`) is unaffected: `bkPreImageU`
at index 0 gives the start state (`kvOfData_pre`, `skelKR_dataCrashPU_of`) | 500-800 |
| D15 | `ImgR.dataHandover.spec` (K/FacadeFresh), at `Start` (since `d4-skel-fix`) | at `EtcdServer.Start`, after `NewServer`'s constructors' boot-stage commits and before the first apply (`raft.go:252`): the boot-stage store, the open backend and `PreD` give the run-time store (`dataStoreR_crash.spec`) and `CodeD` | bootstrap.go:322-345 → server.go NewServer; raft.go:240 | I-B, I-L | `dataOpen` (D9) at a first start; D10's crash law; new | 300-600 |
| D7 | `FreshSpecs.alloc`, data part | `RestD` gives the store and `dataAbsU ½` | — | I-B | `compDataIdle_fresh` (C/CompFirst); adapt | 150-300 |
| D8 | `ImgR.Specs.restTransfer`, data part | closed data files cross a crash at rest | — | I-B | `snapDir_crash_law_holds` (S/SnapDirCrash:742), R/DataRestCrash; adapt | 150-300 |
| B12 | `confOf`/`confAt` (the ConfState clause of `Img`, carried as a premise by `Img_dataOfR_of`, `Img_of_imageOn`, `srvImageOn_Img`, `skel/DataStoreKB.lean`; B8 left `Conf` a parameter) | instantiate `confOf D` as the backend's stored ConfState (meta bucket `confState` key, written by `UnsafeSaveConfStateToBackend` in the conf-change apply, server.go:2068, before the session that moves CI) and `confAt` as raft's ConfState after the log prefix (I-M); then the clause `0 < ci → confOf D = confAt (C.take ci) ∨ (ci < |C| ∧ confOf D = confAt (C.take (ci+1)))` | server.go:2068; schema/confstate.go; membership/store.go | I-M, I-L | **owner: D11 (b)** for the payload's data (`dsIC`: the non-`Key` buckets tied to the log at `eff`, ConfState among them; the D11 helper's step (b)); **D14** for received images (the network certificate `srvImageOn` has no ConfState row today: the leader's backend at `i` is I-L's at the leader, so D14 extends the certificate with D11 (b)'s tie, or `srvImageOn_Img` keeps the premise and D14 discharges it there; **the latter is preferred**: checked 2026-12-11, `Serve_dist`/`NewPeerHandler_dist` name no certificate (generic in the net names' `γn.N.img`, set by `memberNet` on the proof side), but `bootstrap.wp_proofRestart`'s text does (`bootstrapRestartContract` via `bootstrapRestartBranch.lean`'s `snapDirInvH … (srvImageM γ)`, collection `etcd-all-single-process`), so extending `srvImageOn` moves that row (claims more: a stronger certificate in its post); if D14 must extend it anyway, it brings the row with polarity). Not raft's snapshot-metadata ConfState: `Img` reads the backend's (`dataOfR`'s `confOf D`) | new; recorded 2026-12-11 so the premise is not left unowned | 100-300 (after D11 (b)) |
| D9 | `ImgR.Specs.dataOpen` (2026-12-11: in raftcrash's item-3 shape, `C A` and `MOk`, `SD` per record; it **returns the per-open floor `γf`**, which `walOpen` takes and `SD` is indexed by, as the backend opens before the WAL in `bootstrap()`). **Seam with raftcrash, ruled 2026-12-11:** (1) for the image's records `A` with `MOk C (αd d) A`, `dataOpen` returns a fresh `γf` with `□ ∀ j ∈ A, SDK (srvSnapSd γd γf) j` at `⟨G, atCtx L⟩`, and the store with its `dataStoreR_crash.spec` at the same `SD`; it is the `γf` `srvKB` uses (`νk.sd = srvSnapSd γd γf`); raftcrash proves `□ sd 0` itself. (2) *(corrected 2026-12-11: `Fs.crashRest` has no split by roots, so the split is sequential)* the WAL keep's crash law consumes the whole `crashRest` and hands back a generic leftover, a new `ImgR` row `CrD L L' Q V'` (at m1: `∃ Rd, dataIn L L' Q Rd dd V'`, `crashRest` with the WAL's files taken), which carries `Rd` and a persistent tie to `RestD`'s roots (`dataRootU`); in the running case the WAL keep holds `osSharedInv Rd` itself. The data half is a new `ImgR` spec, `restTransferD : RestD L0 d -∗ R.CrD L L' Q V' -∗ crashed -∗ idIssueCrashStart ={⊤}=∗ RestD L' d` (`L0 = atCtx L`), used by `runCrash`; the whole `restTransfer` stays for `restCrash`. raftcrash proves `restTransferD` at boot-only; **the running case is ours** (D9/D10's crash side, written against `CrD`) | at a restart, `RestD` + `dataAbsU ½` gives the run-time store, its crash law, `CodeD` | bootstrap.go:322-345, :525-583 | I-B, I-L | DataRestart, DataRestartOpen; re-prove | 800-1500 |
| D10 | `dataStoreR_crash.spec`, inside D9 | the S2-c chain: current data from payload commits with `MOk`; crash to `RestD` | tx.go:615-624; server.go:2121-2142 | I-B, I-L, I-S | `dataBody_crash` with I-L in place of KB; K1 `MOk_commitWrite/Sync` (done); re-prove; **risky** (risk 8). **2026-12-11: the prototype is not reused** (coordinator-approved; v2 plan of record: no overlay ghost mechanisms). `robust/DataRep.lean`/`robust/DataCrash.lean` (PROTOTYPE, not for landing) carry overlay state: `DataPh`'s phase tokens (`run`, `ropen`, `ren`, `live`) agreed through a half view `γv`; 17 per-generation names in `DataG` (a ghost map `γlt` of live-take marks, the take token `γtk`, the open tie `γdt`, the retirement one-shot `γrt`, window/pending marks, pins and registries, the payload pair `γdb`); `DataCl`'s `wal.Create` witness (`KBnone`/`KBpre`/`KBown`/`KBdrop`); and `dataAbsCrashP`, which weakens the crash relation in an open arm to any state at rest. Only `DataN`'s `γd`, `γix`, `γrm`, `γf` map to developer invariants. D10 is reproved on the prototype's case structure with none of these: the lifecycle from code state and I-F; I-S `snapDir_crash_law_holds` (SnapDirCrash), `dataLeft0_crashG` (DataLeftCrash), the backend's `cmtInvKc` crash (BackendKeep) with payload `dsKB` (I-L's backend half, `skel/DataStoreKB.lean`: `MOk` reassembled at the crash by `MOk_of_backendHalf`); only the prototype's pure outcome lemmas are copied | 2000-3000 |
| D11 | I-L per session in InvBackend/InvApply (design §2, §5), under D10 | the lock invariant certifies every commit | batch_tx.go:111-129; server.go:2491-2496 | I-L | `hooksSpecH` (C/IcSaveF1, scratch `d4-hsc-4d`; fails on the request path); re-prove. **2026-12-11, packet (`/shared/tmp/zeldovich-proving-3/kveq/D11-PACKET.md`, probe `kveq-d11probe` @ 04d4cc68e7, WIP) and E's ruling (#92):** I-L cannot live in the server's `W`/`Pk` alone (between commits `batchTxBuffered.Unlock` leaves the meta index behind the data, `batch_tx.go:328-360`, `hooks.go:45-54`), so `InvBackend`'s generic text changes: the hook hands out a held `Pkh` and a give-back `Sv` (4d's F1), the law stated at `Pkh`; the request path takes **fix S** (E: not T, whose saved predicate is a ghost mechanism v2 rules out); I-L is the server's save mark in `Lk`/`Q`. LeaseCheckpoint: option (c), checkpoint entries absent, **as a fact of the deployment's Go configuration** (the feature gate off in the dist server's config, read from the config value, no new hypothesis; header prose records it), the issues/ file kept with the nonissue folded in; the storage-version monitor: Go evidence first (if `Start` always runs it, "off" is false: proved or its axiom stays the boundary). Order: the non-`Key` buckets (auth, lease, claim, membership, ConfState) tied to the log at `eff` first; the 16 moved rows come with the finished branch, re-read axiom by axiom. D10 is stated generically in `Pkh` | **3200-6300** (E accepted, 2026-12-11; 10-17 days) |
| D12 | refreeze spec (`refreeze_law` premise, K/MemberR) | own snapshot's `KV().Commit()` and `Close` move `d` to the payload's image | server.go:2142; backend.go:380, :484 | I-B, I-S | `refreeze_law`/`armR_serve` (done), DataLive commit rows; new | 500-1000 |
| D13 | rename/fsync store specs (`renStartPre`/`renDonePre`), via G3 | RecoverSnapshotBackend at a restart below the WAL snapshot (milestone 2) | storage/backend.go:66-79, :113; bootstrap.go:525-583 | I-S | `renStart_law`/`renDone_law` (done), DataLive, DataSnapLend (archive); adapt. ~~**Milestone 3** (coordinator, 2026-12-11):
with no received snapshot the rename is unreachable, so it moves with D14 (risk 7)~~ **Withdrawn 2026-12-11; E ruled (a) (#92): milestone 2.** Received snapshots are reachable in M2 runs, so the restart's rename is too (risk 7) | 800-1500 |
| D14 | `SaveDBFrom`/`Release` store specs (`recvPre`/`releasePre`), **milestone 2** (E, #92, 2026-12-11, option (a): received snapshots are reachable in theorem A's runs, risk 7; was milestone 3) | receive `<j>.snap.db`; release older ones | snap/db.go:39-100; storage.go:75-81; server.go:1123, :2164 | I-S, I-N | `recv_law`/`release_law` (done), `snapDirInvH`, `ReleaseSnapDBs` (trusted), `dataFloorDur` (archive); adapt | 1000-1500 |
| **E** | **raft side** | | | | | |
| E1 | `ImgR.ProtoP`, `ImgR.ProtoX` | protocol state per `ds`; raft's crashed durable state over `w` | — | I-R | SlotRealize's proto (overlay); new | 100-250 |
| E2 | `FreshSpecs.protoOut`/`protoIn` | `ProtoP .fresh` ⊣⊢ `raftState init`, `nodeVacant`, registry, rows | — | I-R | definitional once E1 is fixed; new | 20-60 |
| E3 | `ImgR.Specs.protoCrash` | `ProtoX L w` + raft's arm gives `∃ ds, RecRel ds m ∗ ProtoP L' ds` at `m` with `recover (αw w) (αd d) = some m` | raft.go:179-351 | I-R | `rnDurK_crash.law` (S/InvWalCrash:820), `readyCrashEnter`; adapt. Risk 3's statement fix **done** (`978f67b8bd`: `m` tied to `recover`); milestone 2 | 300-700 |
| E4 | `ImgR.Specs.protoRest` | protocol state crosses a crash at rest | — | I-R | new (cluster-global) | 50-150 |
| E5 | `ImgR.Specs.raftOpen` | `ProtoP L ds` gives `RH L` and `CodeR` (RestartNode) | bootstrap.go:646-655, :675; raft node.go:281 | I-R | `rnDurK` restart rows, `wp_proofRLent` (scratch `d4-hsc-nsr`); adapt | 300-600 |
| E6 | `ImgR.RH` (`FreshSpecs.rh` **removed**, `d4-skel-keep`) | raft's handover mark, one family for both paths; no law turns it into `raftState init`. The fresh member invariant holds `RHf` = `RH ∗ token γp`. A crash before the handover refutes it with the cell's `γp`. A crash after it goes through `protoCrash` (E3) at `recover`'s `m`, which is `.fresh` if no Save ran | bootstrap.go:677; raft node.go:271 | I-R | `rnDurK_crash_fresh` (D/crash/MemberFirstFT:41) now discharges E3 at `.fresh`; risks 1 and 4 fixed | 0 (moved to E3) |
| E7 | `RaftD` step `▷RaftD w ={∅}=∗ ▷RaftD w'` (`walLive_serves` premise), via C11 | raft's `readyEnter` beside each WAL write | raft.go:264-296 | I-R | `readyEnterAt_*` (raft InvNode:1162-1188), `rnDurBodyK`; adapt | 300-800 |
| E8 | `walOk` of saved states (`walLive_serves` `hnew`), via C11/C12 | every saved read-back state is committed at a `Clb` | raft.go:852-858; bootstrap.go:782-846 | I-W, I-CU | T-b′ `readyEnterAt_bootCommit` and T2-T6 (scratch `d4-hsc-boot1p-scr2`), `walBootSaved*` (scratch); adapt | 500-1200 |
| E9 | `ImgR.raftStart.spec` (K/FacadeFresh), used by `fresh_startNode` inside G2 | `memberRaftU ={E}=∗ RH L ∗ CodeR L .fresh`: `newRaftNode` puts `raftState init` into `rnDurInvK` (fresh flag). `fresh_startNode` (proved) runs it inside arm `R`, with the token `γp` that `fresh_handover` gives the code, so it comes after the WAL's handover, as in Go | bootstrap.go:670-694 (:677); raft node.go:271 | I-R | `nodeVacant_arm` (InvNodeRule:944, done), `rnFreshLendK` in `wp_proofLent`; adapt | 200-500 |
| E11 | `ImgR.runCrash.law` (K/FacadeImage), an argument of `imgR_freshCrash` | a running member's crash, the restart keep's (`imgR_runCrash`), stated for the fresh keep's live arm | — | all | **done**: `imgR_runCrash_law` (from `Specs` + `cmp`, theorem A) and `bootOnly_runCrash` (vacuous) | 0 |
| E10 | `nodeCrash` (in `memberRaftU_crash`) | unborn member's raft state crosses a crash | — | I-R | raft InvNodeRule:964; done | 0 |
| **F** | **Facade plumbing** | | | | | |
| F1 | `ImgR.cl`, `ImgR.id`, `FreshSpecs.clEq`, `idEq` | the realization's raft names are member i's | config.go:300-352 | I-R | definitional (`memberClD`, `memberIdD`); new | 10-30 |
| F2 | `ImgR.rows`, `FreshSpecs.rowsP` | persistent kept rows (directories, snap dir, `nodeBootG`) | config.go:300-352; raft bootstrap.go:77 | (realization) | facade rows review (skel-boot handoff); request-id key row unresolved (coordinator); adapt | 50-150 |
| F3 | `FreshSpecs.first` | start share gives cluster facts, empty dirs at rest, `Clb []`, `ProtoP .fresh` | etcdmain start; bootstrap.go:63-70 | I-R, I-W, I-B | `memberFirst_of_share_law_holds` (D/bootonly/BootOnlyRobust) + stores' first rep; adapt | 300-600 |
| F4 | `FreshSpecs.whEq` | `WH L γw = (FW L).walHandedU γw` | wal.go:269-283 | I-W | definitional; new | 5-20 |
| F5 | `ImgR.CodeW`/`CodeD`/`CodeR` | what the boot program gets at an image | bootstrap.go:695-891 | (all) | chosen with G3; new | 50-150 |
| F6 | (K2 change) premise `walOpen`/`dataOpen`/`raftOpen`/`protoCrash` on an image | lets milestone 1 discharge the image `Specs` vacuously | — | — | **done** (`978f67b8bd`): `walOpen`/`dataOpen` premised on `mhist (αw w) ≠ []` (`dataOpen` threads `RestW`), `raftOpen` on `.image x`; K/FacadeBootOnly: `ImgR.bootOnly`, `bootOnly_specs`, `bootOnly_crash`, `ImgR.BootHyps`, `laws_bootOnly`; `ImgOpenLaws` asks `ImgR.BootHyps` | 0 |
| **G** | **Law (4) NewServer and the walk port** | | | | | |
| G1 | `ImgR.Hyps.newServer` at `.fresh`: bootstrap's fresh walk | port `bootstrap.wp_firstG` onto C2-C5, D2-D4 and the `*_member` triples | bootstrap.go:52-158 | I-F | `bootstrap.wp_firstG` (R/BootFirstG), `bootFirstS_holds` (C/BootFirstComp), K/BootFreshWalk triples (done); adapt | 1000-1500 |
| G2 | `newServer` at `.fresh`: constructors, `newRaftNode`/StartNode, to `builtI`'s row at `.fresh` (batch 3: `R.BuiltC` ∗ the Start kit, `ImgR.IB`; was `memberBuiltLK`) | the rest of NewServer at bootStage | server.go:296-400+; bootstrap.go:670-694 | I-B, I-R, I-L | `NewServer.wp_proofLent` (S/NewServerLent:202; strip `NSLentKit`/lent); re-prove | 2000-4000 |
| G3 | `newServer` at `.image`: restart walk + NewServer | bootstrapBackend at restart, recoverSnapshot, bootstrapWALFromSnapshot, catch-up, bootstrapRaftFromWAL | bootstrap.go:525-583, 646-655, 695-891 | I-W, I-CU, I-S, I-R | `wp_proofRLent` (scratch `d4-hsc-nsr`; port on `d4-hsc-phsc3`); `bootstrap.wp_proofRestart` is an axiom, not usable; re-prove | 3000-6000 |
| G5 | (6) `MemberDiskI.start.law` at `ImgR.IB` (theorem A only; batch 3, L8) | crash-aware `Start` from `builtI`'s row: `fresh_handover` at `.fresh` (C14, D15), `wp_Start_builtLK` at an image | server.go:531-601; raft.go:182 | I-F, I-R, I-W, I-B | `wp_Start_builtLK` (dist/server/MemberBuiltK) at the crash-aware rows; new | 800-1500 |
| G4 | `Serve_dist.specCanonOffNone` (theorem A only) | theorem A's existing `Serve` hypothesis | server.go (run) | (all) | `ServeDistOffLinked` (D/, lean); done, but composition with the new keep (C9-C11, D10) unverified | 0 (+ unverified) |
| **H** | **Trust-boundary axioms** (`#print axioms`: `/shared/tmp/etcd-grove-d4/hsc/skelboot2-axioms.txt`, `skelr2-ax.log`) | | | | | |
| H1 | 24 axioms of `etcd_bootonly_robust_img` | runtime/net.http/grpclog/client v3/etcdserver/binarylog init facts; prometheus ×7; `promSrvMetrics`; `URLStringAny_ok`; `fmt.ErrorfStrs`; `go_humanize.Bytes`; `os.Getpagesize`; `proto.EqualStatus`; `rand.Float64`; `semver.NewVersion`; `strings.ToLower` | — | — | all already in `etc/tcb-collections/etcd-dist.txt` on lean `bb1e6a39c9`; **none new**; no `sorryAx`; no `bootstrap.wp_proof_dist` | 0 |
| H2 | 104 axioms of `etcdBootCOff_img` (superset of H1) | adds `pb*T_reg` ×28, `http.*_ok` ×13, client/grpc/io/proto/rafthttp/snap/storage/txn/zap specs, `NewBackendQuota`, `newBoltLoggerZap`, `monitorStorageVersion`, `DBFilePath`, authd `*_dist` | — | — | all already in the collection; **none new**; `Serve_dist.wp_proof` replaced by G4's hypothesis. D11 moves the fingerprints of the axioms naming `isBackend` (`NewBackendQuota`, `newBoltLoggerZap`; design §5): rerun `tcb-report --check` | 0 |

**After F6 (`978f67b8bd`), the boot-only statement's hypotheses** (`ImgOpenLaws` → `ImgR.BootHyps R`, realization
`ImgR.bootOnly R`): `BootRest R` (`restTransfer` at a WAL with no `Save`: C8/D8 at the fresh disk; `protoRest` at
`.fresh`: E4 at `.fresh`), `FreshSpecs (ImgR.bootOnly R)` (its `relFresh` is `bootOnly_relFresh`; the others as in rows
A1-A3, C6, C7, D6, D7, E2, E6, F1-F4; its `RestW` carries `mhist (αw w) = []`, so `first`/`alloc`/`crashU`/`crashR`
also give that, B7's "unborn ↦ unborn"), and (4) `newServer` at `ImgR.I (ImgR.bootOnly R)` (G1, G2; its image case is
vacuous, `codeImg` is `False`), plus `R`'s families (`K`, `RestW`, `RestD`, `ProtoP .fresh`, `WH`, `RH`, `FW`, `FD`,
`rows`). Not in milestone 1 any more: C9, D9, E3, E5 (the image-side `Specs`), B10 (`Clb_cmp.law`: `bootOnly_crash`
does not use it), B11's `rel` (no `RecRel` at an image). Theorem A (`etcdBootCOff_img`) is unchanged: `ImgR.Hyps`
carries the premised fields.

## Totals (remaining lines, low to high)

| group | lines |
|---|---|
| A | 160-320 |
| B | 1.8k-4.2k |
| C | 7.7k-13.4k |
| D | 10.5k-17.9k |
| E | 1.9k-4.7k |
| F | 0.5k-1.2k |
| G | 6.0k-11.5k (+ G4 unverified) |
| H | 0 |
| **overall** | **28.5k-53k** (midpoint about 40k) |

By design §6, 30-40% of this is moved text (the "adapt" rows). The figure is above the design's 25-35k, mainly because of
D10-D11 (I-L) and G3.

## Recommended order

**Milestone 1 (boot-only), about 10.5k-19k lines, all on the fresh path.**
1. F6 first (**done**, `978f67b8bd`): premise the image `Specs` fields on an image, so the boot-only proof picks its own `R` with
   `RestW L w` carrying `⌜mhist (αw w) = []⌝`, `ProtoP (.image _) := False`, `ProtoX := False`, and optionally a trivial
   `KV` (which makes B2-B6 free).
2. B7-B11 and A1-A7: the maps, then the pure laws.
3. C1 and D1 (the store interfaces), then C6-C8, D6-D8, F1-F5, E1, E2, E4, E6, E9.
4. C2-C5, D2-D5, then G1 and G2.

**Milestone 2 (theorem A, received snapshots included):** B2-B6 for real; C9-C12, D9-D14 (D11 at 3200-6300 lines, fix S, E 2026-12-11) (D14: SaveDBFrom, Release, the
live install, with `renStartPre`'s I-N side; D10's crash law with received images, a rename in flight and the live install); E3, E5, E7, E8; G3; check
G4's composition with the new keep; first fix risk 1. (E, #92, 2026-12-11, option (a): received snapshots are reachable in
theorem A's runs, risk 7; until then milestone 2 was "without install" and D14 milestone 3.)

**Milestone 3:** nothing of D9-D14 (2026-12-11: the I-N side of `renStartPre`, the received `j` above every backend held
by raft's `restore`, moved to milestone 2: the live install needs it, coordinator).

## Risky rows

1. **`FreshSpecs.crashR`, `FreshSpecs.rh` (C6, E6) and `imgR_freshCrash` returning `.fresh`, for theorem A.** A fresh-booted
   generation goes on to `Start` and Saves (raft.go:264-296), but the fresh keep holds only the unborn store, with no live
   representation. A crash after a Save is neither `made md [] 0` nor `raftState init`. Fine for milestone 1. For theorem A,
   `keepFresh` must take over `walKeep` at Create/StartNode, with its crash reaching `diskI` at an image: expect a K2
   statement change. Our design gap (design §3's handover at Create's return is not in the skel), not an etcd bug.
   The same holds of the data conjunct: `dataCrashP` (every backend a boot stage or held) is false once the first apply
   commits at ci > 0 (raft.go:240, F-R2).
   **Fixed (`d4-skel-keep`).** `keepFresh` holds a handover cell, `freshCell` (K/FacadeImage), with three arms:
   - pre-handover: `PreW ∗ PreD ∗ token γp`;
   - live: the WAL's keep `WK` and the data store `DS`, with their tokens and crash laws, the receipt of index 0, and the
     code's `γh`;
   - crashed.
   `fresh_handover` (K/FacadeFresh, proved over C14 and D15) moves the cell to live, at `EtcdServer.Start` since `d4-skel-fix` (see "Vacuity audit"; it was at `Create`'s return). `imgR_freshCrash`
   opens the cell. If it is pre-handover, the crash is the old one (C6, D6 with the pre-handover parts). If it is live, the
   crash is `ImgR.runCrash.law` (E11): `member_crash`, `recover_ok`, `protoCrash`, `restTransfer`, to `diskI` at `.fresh`
   if no Save ran and at an image otherwise. No `Save` or apply is possible before the handover: both run on the live
   representations, which law (4) must establish in that order (G1, G2).
2. **`ImgOpenLaws` → `ImgR.Specs` (F6).** Nothing false, but it blocks milestone 1 from being a fresh-path-only proof.
   Resolved (`978f67b8bd`): `ImgOpenLaws` asks `ImgR.BootHyps`, the boot-only realization discharges the image side.
3. **`ImgR.Specs.protoCrash` (E3).** `m` is quantified independently of `w`; provable only if `RecRel (.image x) m` ignores
   σ/D or `ProtoP` at an image doesn't tie raft's `S` to the WAL's read-back. Fix: take `recover (αw w) (αd d') = some m`.
   Fixed (`978f67b8bd`): the field takes `d` and `recover R.K.P (αw w) (αd d) = some m`.
4. **One `RH` family for both boot paths (E5/E6).** `raftOpen` mints `RH` at a restart with `S ≠ init`, but `fr.rh` turns
   any `RH L` into `raftState init`, contradicting `raftState_excl` unless `RH` is indexed by path or WAL state. Same root as
   risk 1. Unverified.
   **Fixed (`d4-skel-keep`).** `fr.rh` is removed, so no law claims `RH ⇒ raftState init`. The fresh member invariant
   holds `RHf L γp = RH L ∗ token γp`. Before the handover, the cell holds `γp`, which refutes `RHf`. `StartNode` therefore
   comes after the WAL's handover (`fresh_startNode`, E9), as in Go. After the handover, raft's state crosses the crash by
   `protoCrash` (E3) at `recover`'s `m`, as on a restart.
5. **`P.kvEq_apply` and `bootStage`'s `kv ≈ kv0` (B1-B3).** The congruence of apply under compaction freedom is a skeleton
   assumption; Compact entries applied at different finished revisions need ≈ to cover the scheduled/finished meta keys
   (unverified). The index-0 boot data must be ≈ `kv0`: Finalize's `SetBackend` (bootstrap.go:588) and the constructors'
   `ForceCommit`s write buckets at ci 0.
6. **`bootCert.law` (D5).** It relies on the hooks writing nothing that leaves bootStage while ci = 0. `OnPreCommitUnsafe`
   (hooks.go:45) calls `UnsafeUpdateConsistentIndex` (schema cindex.go:97-101) on every commit; whether index 0 is skipped,
   and whether no ConfState is set before the first apply, is unverified.
7. **D9/D13.** `dataOpen`'s docstring excludes RecoverSnapshotBackend, but `recover` picks `<j>.snap.db` when `db.ci <
   snapIdx` (storage/backend.go:113, bootstrap.go:525-583). So the restart's rename goes through arm R in G3.
   **Resolved (coordinator, 2026-12-11): D13 is milestone 3, with D14.** Without a received `<j>.snap.db` the rename is
   unreachable: the server's own snapshot commits the backend durably before the WAL's record (`server.go:2142`,
   `KV().Commit()` before `SaveSnap`), so I-S's `dbOK d j` with `snaps` empty gives `ci ≥ j` at every durable backend,
   and `RecoverSnapshotBackend` returns the old backend. At M2, `dataOpen` derives `ci ≥ snapIdx` from `MOk`/`dbOK`
   (the developer argument). It takes no "no received snapshot" premise.
   **That resolution is withdrawn (2026-12-11): its antecedent fails in theorem A's runs.** The dist deployment passes a
   finite `SnapCount` and `CatchUp` (`examples/etcd/dist/server/server.go:166-167`); after each disk snapshot etcd compacts
   raft storage at `snapi - SnapshotCatchUpEntries` (etcd `server.go:2187-2191`); raft's `maybeSendAppend` falls back to
   `maybeSendSnapshot` when the entries are compacted (raft `raft.go:626, :646`). A follower lagging more than `CatchUp`
   entries (a crashed and restarted one) receives `MsgSnap`: `SaveDBFrom` writes `<j>.snap.db` (D14) and `applySnapshot`
   installs it. A crash after the WAL's snapshot record and before the install's rename restarts with `db.ci < snapIdx`,
   so `RecoverSnapshotBackend`'s rename (D13) is reachable. Nothing in the deployment or theorem A excludes it (V31's
   argument is `MainBootOnly`'s). **E chose (a) (#92, 2026-12-11): M2 covers received snapshots, D13 and D14's crash
   sides included.** The
   `ci ≥ snapIdx` derivation still holds when `snaps` is empty.
8. **D10-D11 (I-L).** The earlier certificate attempt (IcSaveF1) failed on the request commit path. Per-session I-L rests
   on the LeaseCheckpoint one-checkpoint premise (design §8) and on CHECK §5's unchecked conf-change arms.
9. **E8/C12.** The I-W and I-CU carriers (T-b′, `walBootSaved`, `BrHist`) exist only on scratch branches; port them before
   milestone 2 rests on `lean`.

## Skeleton findings recorded during K1/K2 (all our design or shape gaps; none an etcd bug)

- Discard's nested update needs code's ¼ of `dataAbs` ("Discard runs only after removeBackendDurably succeeded",
  bootstrap.go:91-96); split ½ store / ¼ memberInv / ¼ code, code's ¼ deposited at Create's commit.
- Data shape S2 (dataAbs frozen at the open), with three amendments: `snaps` always tracked (S2-a); code's share moved into
  memberInv (S2-b); a refreeze at the own snapshot's ForceCommit and at `Close` (S2-c, server.go:2134-2142).
- I-F revised (design §2's table was false of Go): at `w = none` every held backend is bootStage (ci = 0); at an unsaved WAL
  any `Img`, with no `ci ≤ |bootLog|` bound (F-R2/F1: raft rawnode.go:144/:443 hands out committed unstable entries;
  raft.go:1815, log.go:129; the fork applies before Save, raft.go:240 vs :264). No K1 invariant then needs I-N.
- `wal.Create` writes an index-0 snapshot record, so Create's commit mints receipt 0.
- Iris ghost values stay concrete and countable, mapped into K1 by αw/αd; the committed log enters through a persistent
  lower bound `Clb`; K1 exports per-operation slices (`Model/Slices.lean`) rather than `step_inv` being applied per op.
- The fresh boot window had no crash law in `ImgR.I`; fixed by `keepI := keepImg ∨ keepFresh` with K1's `armU_nodeInv`.

## Vacuity audit (skeleton FIX helper, `d4-skel-fix/2026-12-11`, 2026-12-11)

**Why.** `ImgR.bootOnly` (`9a900a975e`..`74aaceec11`) set `CodeW`/`CodeD`/`CodeR`/`ProtoX := False`, so `walHandover`,
`dataHandover`, `fresh_handover` and `raftStart` were unprovable at it, yet Go reaches `wal.Create` and `StartNode` in the
boot-only program (`bootstrap.go:894`, `:677`): the skeleton had closed vacuously on a reachable path. Found by the WAL
(C14), data (D15) and facade (E9) helpers. **Fix (`d4-skel-fix`, lead's decision "handover moves to Start"):** the fresh
keep hands over at `EtcdServer.Start` (`server.go:531`), not at `Create`'s return. Every `Save` and apply runs in the
goroutine `Start` starts (`server.go:601` `go s.run()` → `:805` `s.r.start(rh)` → `raft.go:182`; apply `raft.go:252`,
`SaveSnap :269`, `Save :276`), so before `Start` every crash recovers `fresh` (I-F). `NewServer` (`Create`, `StartNode`,
the constructors' boot-stage commits) is wholly pre-handover in both theorems; `StartNode` is served from the pre-handover
arm (`PreR`, `raftCrashPre`, `fresh_startNode`). The boot-only program, `MainBootOnly`
(`examples/etcd/dist/server/server.go:107-128`), returns after `NewServer` (`:124`) and never calls `Start`: that is
the Go evidence for every (a) below marked **[no Start]**. Rejected alternatives (DECISIONS.md, 2026-12-11): live
families in boot-only with the handover at `Create` (needs the run-time data crash law, M2); a "no `Save`" fact on the
live WAL keep (does not exclude apply commits at ci > 0: the fork applies before `Save`, `raft.go:252` vs `:276`, F-R2).

**Verdicts.** (a) vacuous, because Go cannot reach it on that path (evidence given); (b) a gap (fix given; **fixed** if
done here). Kinds: V = vacuous instance (`False`, a premise never met); L = lost exclusive resource (consumed, not
returned, on a path that needs it later); D = duplicable capability that should be linear; C = realization constraint.
`K/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/skel/`. Lines at `d4-skel-fix`'s head.

| # | file:line | item | instance | path | kind | verdict | evidence / fix |
|---|---|---|---|---|---|---|---|
| V1 | K/FacadeBootOnly:63-65 | `ProtoP L (.image _)` | `False` | boot-only | V | (a) | an image is read only from a WAL with a `Save` (K1 `recover`, `hist_ne_of_image`); no `Save` runs [no Start] |
| V2 | K/FacadeBootOnly:66 | `ProtoX` | `False` | boot-only | V | (a) | raft's crashed live-WAL state exists only in the cell's live arm or `keepImg`; the live arm is entered at `Start`'s handover [no Start]; `keepImg` only at an image (V1) |
| V3 | K/FacadeBootOnly:68-69 | `CodeW`, `CodeD` | `False` | boot-only | V | (a) | the restart's code handles (`walOpen`/`dataOpen`, `bootstrap.go:847-891`, `:322-345` at a restart) need an image (V1) |
| V4 | K/FacadeBootOnly:70-72 | `CodeR` | `.fresh ↦ R.CodeR L .fresh`, `.image ↦ False` | boot-only | V | (a) at `.image` (`RestartNode`, `bootstrap.go:675`, needs a WAL with a `Save`); **(b) fixed** at `.fresh`: was `False`, but `StartNode` runs in `NewServer` (`bootstrap.go:677`, from `server.go:321`) and `raftStart.spec` gives `CodeR L .fresh` | now `R`'s |
| V5 | K/FacadeBootOnly:73-74 | `CodeWF`, `CodeDF` (new) | `False` | boot-only | V | (a) | the code's live handles exist only after `fresh_handover` at `Start` [no Start]; `walHandover`/`dataHandover`/`fresh_handover` are therefore never needed at `ImgR.bootOnly` |
| V6 | K/FacadeBootOnly:67 | `RecRel` | `ds = .fresh ∧ m = .fresh` | boot-only | V | (a) | K1 `recover` is `fresh` at `mhist (αw w) = []` (`recover_ok`), which the boot-only `RestW` carries (V7) |
| V7 | K/FacadeBootOnly:62 | `RestW` | `⌜mhist (αw w) = []⌝ ∗ R.RestW L w` | boot-only | V | (a) (a true invariant, not vacuous) | no `Save` [no Start]; `first`, `crashU`, `crashR`, `restTransfer` must give it (B7: unborn ↦ unborn) |
| V8 | K/FacadeBootOnly:116-143 | `bootOnly_specs`: `protoCrash`, `dataOpen`, `walOpen`, `raftOpen` | premise refuted (`ProtoX`, `mhist ≠ []`, `ProtoP (.image _)`) | boot-only | V | (a) | V1, V2, V7 |
| V9 | K/FacadeBootOnly:121-128 | `protoRest` at `.image` | `False` premise | boot-only | V | (a) | V1 |
| V10 | K/FacadeBootOnly:147-156 | `bootOnly_runCrash` (`ImgR.runCrash.law`) | `ProtoX := False` | boot-only | V | (a) | the fresh keep's live arm is entered only at `Start` [no Start] |
| V11 | K/FacadeBootOnly:162-178 | `bootOnly_crash`, `keepImg` branch | `ProtoX := False` | boot-only | V | (a) | `keepImg` is made only by `imgR_bootImage` at an image (V1) |
| V12 | K/FacadeImage:188-200 | `freshCell`'s live arm at `ImgR.bootOnly` | `walKeep_crash.spec … ProtoX` over `False` | boot-only | V | (a) | [no Start] |
| V13 | K/FacadeImage:220-243 | `codeImg` at `.fresh`; `codeI` | `codeImg L .fresh := False`; `codeI` by `ds` (new) | both | V | (a) | only `imgR_bootImage` makes `codeImg`, at an image. Was `codeImg ds ∨ codeFresh` for every `ds`: (4) at `.fresh` had a spurious restart disjunct and at `.image` a spurious first-start one; now `codeI (.fresh) = codeFresh`, `codeI (.image x) = codeImg (.image x)` |
| V14 | K/FacadeBootOnly:205 | `BootHyps.newServer` at `ds = .image x` | `code = codeImg (.image x)`, `False` at `bootOnly` | boot-only | V | (a) | V3 |
| V15 | K/FacadeFresh:525-546 | `walHandover.spec`, `dataHandover.spec` at `ImgR.bootOnly` | post `CodeWF`/`CodeDF = False` | boot-only | V | (a) | not hypotheses of `BootHyps`; used only by `fresh_handover` at `Start` [no Start]. In theorem A they are real (M2) |
| V16 | K/FacadeFresh:553-560 | `raftStart.spec` | was `memberRaftU ={E}=∗ RH ∗ False` at `bootOnly` | both | V | **(b) fixed** | now `memberRaftU ={E}=∗ R.RH L ∗ R.PreR L ∗ R.CodeR L .fresh`, all real at `bootOnly` (V4); `fresh_startNode` runs it pre-handover |
| V17 | K/FacadeFresh:272-275 | `raftCrashPre` (new) | real | both (crash after `StartNode`, before `Start`) | V | real obligation | reachable in boot-only: `StartNode` is in `NewServer` (`bootstrap.go:677`); raft's `rnDurK_crash_fresh` (`D/crash/MemberFirstFT:41`) |
| V18 | K/Model (`d4-m1-maps` @ `abfe920f60`, `skelP`) | K1 `Params` for M1: `KV := Unit`, `Conf := Unit`, `kvEq`, `kvEq_apply`, `sessions_zero`, `compactStep_eq`, `createMeta_eq` trivial | trivial | boot-only | V | (a) | rows B2-B6 are about applied entries; apply runs only in `raftNode.start`'s goroutine (`raft.go:252`) [no Start]. I-F keeps its content (ci is the meta bucket's real `consistent_index`). **Theorem A must use a real `Params` (M2)** |
| V19 | K/FacadeImage:271-299 | `ImgR.Specs` (theorem A) | real, image fields premised on an image (F6) | theorem A | V | real (M2) | `walOpen`/`dataOpen` at `mhist ≠ []`, `raftOpen` at `.image`, `protoCrash` at `recover = some m`: premises met on a restart |
| V20 | K/FacadeBootOnly:91-101 | `BootRest.restTransfer` at `mhist = []`, `protoRest` at `.fresh` | real, restricted | boot-only | V | real | the only states a boot-only disk reaches (V7); crash at rest is reachable (`restCrash`) |
| V21 | K/BootOnlyImgLinked:48-57 | `ImgOpenLaws`'s new premises `d.WellFormed`, the class, `receiptBound ≤ etcdSteps` | met | boot-only | V | real (premises met) | `etcd_bootonly_robust_img` calls it only on `Hgood` (`:116-119`); outside the class `MainBootOnly` returns at once (`server.go:108-117`, `bootOnlyBadWp`) |
| V22 | K/BootOnlyImgLinked:57 | `StartOk → BootHyps` | met | both | V | real | `StartOk` is the start's (`clusterStartDCC`) |
| V23 | K/Specs/BootOps:117-127 | `walU.Unsaved.spec` post `b = true` | real only on an unborn store | both | V | (a) for the other answer | the unborn store is allocated only at a `.fresh` disk (`FreshSpecs.alloc` from `RestW` at `.fresh`, `mhist = []`), so `Unsaved` is `true` (`unsaved.go`); a WAL with a `Save` is read on the restart path (G3, M2), not through `FW` |
| V24 | K/Specs/BootOps | `Exist`, `Unsaved`, `removeBackendDurably`, `bootstrapBackend` with no error arm; `Discard`, `Create`, `touchData`, `touchMember` with error arms since batch 3 (WAL r2 finding, option (b); coordinator's F-D4-1) | premise F3 (`FsNoErrAt` on the member's directories) for the four without | both | V | real (deployment premise) | `BootFirstComp`'s F3; carried by the stores' handles. The error arms keep the store's invariant; `bootstrap` returns the error and `MainBootOnly` returns on `NewServer`'s error without panicking (`examples/etcd/dist/server/server.go:107-128`) |
| V25 | K/FacadeImage:155-162 | `memberInvU`'s parameters in `keepImg`: `RH := R.RH L`, `WH := R.WH L γw` | real | theorem A | V | real (M2) | `raftOpen`, `walOpen` |
| V26 | K/FacadeImage:207-213 | `memberInvU`'s parameters in `keepFresh`/`codeFresh`: `RH := RHf R L γp`, `WH := R.WH L γw`; receipts `snapAvailR γa` | real | both | V | real | `whEq` (`FW.walHandedU = WH`, deposited at `Create`'s commit, `walCreate_member`); `RHf` from `fresh_startNode`; receipt 0 minted at `Create`'s commit (`wal.go:181`) |
| V27 | K/MemberU:89-97 | `SkelK` (`P`, `αw`, `αd`, `Clb`) | real (`P` trivial at M1: V18) | both | V | real | B7-B9 |
| V28 | K/Specs/BootOps:56-82 | `WalUI`, `DataUI` (opaque) | real | both | V | real | Tasks 1-2 realize them; new field `walHistLendU` (G2) |
| V29 | K/FacadeFresh:264-269 | `FreshSpecs.alloc` | real | both | V | real | C7/D7 |
| V30 | K/FacadeFresh:247-255 | `FreshSpecs.first` | real; drops the share's per-run copies | both | V | **(b) fixed** (facade F3) | the share's key-0 entry, `idWaitTokAt`, `newServerStoreFreshA`, `cok`/`rev`/`reg` maps cannot be given back after a crash; now each generation's boot allocates the per-run parts (`Run`, `runAlloc`, K/FacadeFresh:299-303); `idPfxTok`, the snapshot directory's receipts' authority go to `RestD` (`facade_restFirst.law`, K/FacadeFresh:313) |
| L1 | K/Specs/BootOps `dataU.bootstrapBackend.spec` | post had `backendU` but not the store's handle | both | L | **(b) fixed** (F4; batch 3 item 5) | the post returns the opened store `isDataStoreO γd` (D2 finding: one `isDataStoreU` cannot serve both sides of the open; `removeBackendDurably` runs only before it, `bootstrap.go:89-96` vs `:102`); `Finalize`, `backendClose`, `dataHandover`, `fresh_handover` take `isDataStoreO`; `bootstrapBackend_member` follows. Batch 3 item 8 (G2's F-Lk): `backendU γd bk Lk Ir` and `finU γd bk be Lk Ir` are indexed by the open's link and row, which `bootstrapBackend` returns at and `Finalize`/`backendClose`/`dataHandover`/`fresh_handover`/`builtI` thread |
| L2 | K/Specs/BootOps:109-145 | `Exist`/`Unsaved`/`Discard` | — | both | L | ok | `Exist`'s `false` returns `isWalStoreU`; `true` gives `walSeenU`, `Discard` gives `isWalStoreU` back, which `Create` takes; no other path needs the handle (`Unsaved` `false`: restart, M2) |
| L3 | K/Specs/BootOps `walU.Create.spec` | `isWalStoreU` → `walHandleU γw h`; error arms (batch 3): before the rename `isWalStoreU` and the update back, after it the update back | both | L | ok | `walHandover` takes `walHandleU`; the error arms are the walk's exits (`bootstrap` returns the error) |
| L4 | K/Specs/BootOps `removeBackendDurably`, `bootstrapSnapshot` | return `isDataStoreU` (pre-open); `removeBackendDurably` takes and returns `snapU γd ss` (batch 3 item 6) | both | L | ok | |
| L5 | K/Specs/BootOps `touchData`, `touchMember` (pre-open, `isDataStoreU`, also on their error arms, batch 3 item 4), `Finalize`, `backendClose`, `snapIs` (post-open, `isDataStoreO`) | return the store's handle (and `backendU`, `snapU`) | both | L | ok | `backendClose` consumes `backendU` on `bootstrap`'s error arms only (`bootstrap.go:113`, `:120`, `:127`), after which `NewServer` returns an error and no handover follows |
| L6 | G2's `walU.serverRows.law` (draft, `NewServerFresh.lean` @ `6faa76077b`) | `walHandleU γw h ⊢ ∃ hw, … ∗ walHistLendU γw hw` | consumes `walHandleU` | theorem A | L | **(b), for G2** | `walHandover` at `Start` takes `walHandleU γw h`: the law must return it (or its residue that `walHandover` takes instead) |
| L7 | G2's `dataU.serverRows.law` (draft) | `isDataStoreU ∗ backendU ∗ snapU ={⊤}=∗ rows ∗ isDataStoreU` | consumes `backendU` | theorem A | L | **(b), for G2** | `dataHandover` at `Start` takes `backendU γd bk`: return it |
| L8 | K/FacadeImage `builtI`; `robust/NewServerFacade.lean` (4), (6) | `codeFresh`'s `token γh`, cell, handles | carried to `NewServer`, not out of it | theorem A | L | **(b) fixed** (batch 3, `d4-skel-b3`) | law (4)'s post is now `MainLogger.nsStepB` at the interface's built row `MemberDiskI.built` (field `builtO`, default `none` = plain `memberBuiltLK true …`, so `I_slot`/`I_comp` are unedited); `ImgR.IB`'s row at `.fresh` (`builtI`) is the crash-aware rows `R.BuiltC` ∗ the Start kit (`freshCell`, `token γh`, `snapAvailR γa 0`, `Clb C` with `WOk C (αw w) [0]`, `walHandleHoU`, `walAbsU ½ w`, `isDataStoreO`, `backendU`: exactly `fresh_handover`'s inputs); law (6) `start.law` consumes it at `Start` (`MainLogger.wp_runB`); boot-only takes `LawsB` (no (6); its post is dropped: `MainBootOnly` returns after `NewServer`) |
| D1 | K/Specs/BootOps:109-115 | `walSeenU` | was returned beside `isWalStoreU` | both | D | **(b) fixed** (F5) | `Exist, Exist, Discard(seen1), Unsaved(seen2)` gave `(true, nil)`; Go answers `(false, ENOENT)` (`unsaved.go`'s `readWALNames` after `Discard`'s rename). Now `walSeenU` replaces `isWalStoreU` (linear) |
| D2 | K/Specs/BootOps:264 | `bootCert.law : ⊢ D.openCertU γd` | duplicable | both | D | ok | a fact of the server's hooks at boot (ci 0 writes no index), not a capability |
| D3 | K/MemberU:172; K/MemberU:93 | `snapAvailR` (receipts), `Clb` | persistent | both | D | ok | receipts and committed-log bounds are facts by design (I-S, I-R) |
| D4 | K/FacadeFresh:242 | `rows` | persistent | both | D | ok | `rowsP`; directories and bootstrap facts are fixed (`config.go:300-352`) |
| C1 | K/FacadeFresh:553 | `raftStart.spec`'s realization | lend-shaped `CodeR L .fresh` | both | C | constraint | `StartNode` reads raft's state (`bootstrap.go:677`) and the durability is allocated later (`:679-692`); a crash in between must keep `raftState … init`: `CodeR L .fresh` realized as `rnFreshLendK` (`InvNodeStart.lean:306`, `newRaftNode`'s `RNLend`), its `Qr`/`Qa` reachable from `RH L ∗ PreR L` (G2's finding) |
| C2 | K/FacadeFresh:299 | `runAlloc` | `Run` realized as the four per-run parts | both | C | constraint | G2: `key ↪[cnt] ([], none) ∗ idWaitTokAt wn key ∗ idKeyFactAt fs key slog ∗ monoListAuthOwn slog 1 [[],[]]` |
| C3 | K/FacadeFresh:270-271 | `preT`, `preRT` | `PreW`, `PreD`, `PreR` timeless | both | C | constraint | the crash opens the cell with no credit in its pre-handover arm |

**Counts.** 46 items: 21 verdict (a) (V1-V3, V4 at `.image`, V5-V15, V18, V23, and the ok rows L2-L5, D2-D4); 13 real
obligations or met premises (V17, V19-V22, V24-V29); 9 verdict (b): fixed here V4 (`CodeR .fresh`), V16 (`raftStart`),
V30 (`first`/per-run parts), L1 (F4), D1 (F5); open, outside this branch's files: L6, L7 (G2's draft laws must return
`walHandleU`/`backendU`), L8 (law (4)'s post must carry the Start kit, theorem A only; **fixed in batch 3**, see its
row); 3 realization constraints (C1-C3). Batch 3 (`d4-skel-b3`) adds V32 (the new K3 row (6) `start` at `ImgR.IB`),
V33 (its default, proved) and C4 (`BuiltC`).

Addendum (lead, from the data group, `d4-m1-data` @ `998b770163`, `DataURest.lean`'s `clImgU`):

| # | file:line | item | instance | path | kind | verdict | evidence / fix |
|---|---|---|---|---|---|---|---|
| V31 | `d4-m1-data` `DataURest.lean` (`clImgU`) | a `DataCl` carrier with `imgC := False`, to reuse `dataIdleFresh`/`dataMemberIdle` at rest (`robust/DataRep.lean:2717-2745`), which read only `cl.imgC` as `snapDirRaw`'s image predicate (`SnapDirRaw.lean:111-113`: `img i D` for every `<i>.snap.db`) | `False`: "no `.snap.db` file" | boot-only | V | (a); **flag: overlay carrier still imported (`DataCl`), replace with a `DataCl`-free at-rest predicate before M1 lands**; M2 needs the real certificate | only `Snapshotter.SaveDBFrom` writes one (`api/snap/db.go:39-80`); its only caller is rafthttp's snapshot handler (`api/rafthttp/http.go:279`), mounted only by the peer server; `MainBootOnly` (`server.go:107-128`) calls only `NewServer`, whose `tr.Start`/`AddPeer` start outgoing streams only; the first generation's directory is empty and crashes keep files |
