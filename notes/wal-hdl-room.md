# The WAL's layer-1 handle room: how far `wal.Reopen.specSrv.law` is from a theorem (scope probe, 2026-12-06)

## START HERE (WHR-15, 2026-12-06: step 5 DONE: `bootstrap.walHandleStepK.law` proved)

- **The proof**: `bootstrap.walHandleStepK.law_holds` (`Proof/.../etcdserver/WalHandleStepLawHolds.lean`, defs tier;
  `import all` of `WalApi`, `WalRecsH` to unseal `wal.restartOkL`, `walHistH`). Step 4's assembly at any mask `E`:
  `walOpenWFI` + `a.satM` is `walHdl`'s covered arm, `walOpenWS_alloc` at `E` and `iw`; `walHistH` from `walFilesK … true`'s
  `d` as it is (already at `walRestartHist Hs`: no drop-record step), fresh `mono_list_own_alloc`, `h.md := d.metadata`;
  `walLenLb_mono` to `0`; the synced bound is the premise's; `walRead Hs = some σ` by `walRead_restartHist`. The half
  call permission, path share and reservation are returned untouched (the law lends them; `srvHdl_shoot` is not
  needed here: the law's statement names no `srvHdl`, the consumer `walHandleStepLent` shoots). No statement changed.
- **Not linked**: no `Link` entry names `walHandleStepK` yet; its consumer `walHandleStepLent` (`RestartWalBootLent.lean`)
  takes it as the hypothesis `hStep`, so wiring is the consumer's linking step (pass `bootstrap.walHandleStepK.law_holds`).

### Earlier START HERE (WHR-14, 2026-12-06: step 4 DONE: `wal.Reopen.specSrv.law` proved, `h_walReopenSrv` gone)

- **The proof**: `wal.Reopen.specSrv.law_holds` (`Proof/.../etcdserver/WalReopenLawHolds.lean`, defs tier: no linked
  result; `import all` of `WalApi`, `WalRecsH` to unseal `wal.restartOk`, `walHistH`). Assembly as planned:
  `walReopened`'s `walOpenWFI` + `a.satM` is `walHdl`'s covered arm, `walOpenWS_alloc` at `⊤`; `walHistH` from `d'`
  with a fresh `mono_list_own_alloc`, `h.md := d'.metadata`; `walSrvHist_dropOps`/`walEntsSized_dropOps`/
  `walPendDrop_srvHist` (`RestartWalDropLent.lean`) for the history; `walLenLb_mono` to `0`, `walSyncedLb_mono` to
  `|walRestartHist Hs|`; `walAreaHeld a qp` with `PathFits a.dir` from `a.fits`. No statement changed.
- **Link**: `etc/link-lean-first-server.txt`'s `?(h_walReopenSrv …)` removed, the four restart entries pass
  `=wal.Reopen.specSrv.law_holds`; `etc/gen-link.py` imports the module (`EXTRA_IMPORTS["--server"]`); `Link.lean`
  regenerated (0 mentions of `h_walReopenSrv`). `bootstrapRestartBranch.lean`/`BootRestartCore.lean` unchanged (`hReo`).
- **Docstrings**: `WalReopenLaw.lean` header, `OpenWalDefs.lean` header, `WAL__Save.lean` (spec header and the
  room sentence of `Save`'s docstring) rewritten to the room-free `walHdl`.
- **Full build green** (`/shared/tmp/whr14-b3.log`, 74555 jobs); `tier-check`, `bounds-check`, `copy-part`, `gen-init`
  `--check` OK.
- **Next (step 5, on `b4r-wire`)**: `bootstrap.walHandleStepK.law` (`CrashCoreLaws.lean`, `6a42801f7f`) is the same
  assembly at any mask `E` (both allocations are mask-free) from `walFilesK … true` in place of `walReopened`
  (its `walDiskAtI`/`walNamed`/`walFilesFactsC` at `walRestartHist Hs`: the history needs no drop-record step, the
  length bound is already at `|walRestartHist Hs|`), plus `srvHdl_shoot`; it returns `walHistH` separately and
  `restartOkL` (no area share). The half call permission is consumed with no use (WHR-9's remark).

### Earlier START HERE (WHR-13, 2026-12-06: layer 1 done, FULL build GREEN, cheap checks OK; nomention scan NOT run)

- **Done** (`75548a20fc`): `walHdl`'s covered arm is `⌜Nonempty (FsStepSat (NoFileMax Sio))⌝ ∗ walOpenWFI …`
  (`HandleShared.lean`); `walHdl_open` gives, and `walHdl_close` takes, `walCov Sio → Nonempty (FsStepSat (NoFileMax Sio))`
  in place of the room. `Save` (and `save_post`), `SaveSnapshot`, `Sync`, `Close`, `ReleaseLockTo` pass it to the
  `walCov_*` lemmas, `wp_syncNE`, `wp_cut`; `Save`'s loop invariant lost its room conjunct, its state join lost the
  room. `save_room_small`, `walOpenWFR` (and its laws) and `walFreshRoom` removed; `HandleRoom.lean` STAYS (its pure
  `cutHdrs_room`/`createStream_room` are used by `cut`, `Create`), header rewritten. `wal.Create.specSrv` docstring
  item 2 rewritten (no longer a gap: the area's `a.satM`).
- **Full build green**: `/shared/tmp/whr13-b1.log`, 74553 jobs. `etc/tier-check.py`, `bounds-check.py`,
  `copy-part.py`, `gen-raft-tla.py`, `gen-init.py` `--check`: all OK.
- **Next**: (1) the nomention scan (task 5 of WHR-12's list: `/shared/tmp/whr-nomention.txt`, `roots .`, `axioms ^$`,
  `nomention` lines for the eight changed spec names plus `walHdl`, `WalA`; `etc/tcb-report.py --collection`, under the
  flock and MemoryMax), recorded in the ledger entry. (2) Stale docstrings that still name `walOpenWFR … walFreshRoom`
  (left: law/defs text, not decided): `etcdserver/WalReopenLaw.lean:13-19`, `etcdserver/OpenWalDefs.lean:19`,
  `Spec/.../wal/WAL__Save.lean:10,100`: step 4 rewrites them when it proves the law. (3) Step 4.

### Earlier START HERE (WHR-12, 2026-12-06: layer 0 swapped and GREEN; layer 1 STOPPED on a `walHdl` ruling)

- **Done, built green** (`/shared/tmp/whr12-b1.log`, 6467 jobs: targets `encoder__encodeTailNoErr`, `WAL__saveEntryNoErr`,
  `WAL__encodeStateNoErr`, `WAL__saveStateNoErr`, `WAL__syncNoErr`, `WAL__syncCut`, `WAL__cut`, `CalleeCov`; NOT a full build).
  Spec swaps, as in WHR-11's table: `specTailNoErr`, `saveEntry`/`encodeState`/`saveState.specNoErr` now take
  `Nonempty (FsStepSat (NoFileMax Sio)) →`; `sync.specNoErr`/`specCNoErr` `h.rest = 0 → Nonempty (FsStepSat (NoFileMax Sio)) →`;
  `sync.specCut`, `cut.spec` `(walCov Sio → Nonempty (FsStepSat (NoFileMax Sio))) →`. The docstrings that described the old
  premise now name `NoFileMax Sio` (and `cut.spec`'s post line no longer names `walFreshRoom`). Proofs: the bricks keep
  their disjunction (`wal.tailWriterWE` still uses `Or.inl`), and the NoErr proofs pass `Or.inr hsatM`. `encodeTailNoErr`'s
  `< 2 ^ 62` bound comes from `hosz`, `hsz` (`≤ 0xffffffff000`), `hpl` (pending `≤ 262144`) and `hfr` (frame `< 2^48`). No new
  premise. In `cut`: the truncate's `maxBytes` arm is refuted by the flush post (`≤ 0xffffffff000`). `wp_coreCutNE` lost its unused room
  parameter. `CalleeCov`'s `walCov_*` lemmas take `hsatM : walCov Sio → Nonempty (FsStepSat (NoFileMax Sio))`.
- **STOP: layer 1 has no source for `NoFileMax`.** `Save`/`SaveSnapshot`/`Sync`/`Close` (and `save_post`) range over
  `{Sio} [NoIoErr] [NoMapLockErr]` with no `WalA` in scope. Their only per-handle fact is `walHdl` (via `walShInv`), so
  "pass `a.satM`" is impossible there. Proposed (needs a ruling), `HandleShared.lean`:
  before `iprop((⌜¬ walCov Sio⌝ ∗ walOpenWFI P Mr w dir i) ∨ walOpenWFR P Mr w dir walFreshRoom i)`;
  after `iprop((⌜¬ walCov Sio⌝ ∗ walOpenWFI P Mr w dir i) ∨ (⌜Nonempty (FsStepSat (NoFileMax Sio))⌝ ∗ walOpenWFI P Mr w dir i))`
  (`walOpenWS_alloc` has no caller yet; step 4's caller supplies it from `a.satM`). The alternative is a premise or instance on
  the four layer-1 specs, which is a spec-text change. Then: `walHdl_open`/`walHdl_close` carry it in place of the room, the four
  proofs pass it to the `walCov_*` lemmas, `save_room_small` and `HandleRoom.lean` go, and so does `wal.Create.specSrv` item 2.
  Then the full build, the checks, and the nomention scan (none run yet).

### Earlier START HERE (WHR-11, 2026-12-06: `WalA.satM` in, full build GREEN; the spec drops STOPPED for a ruling)

- **Done (task 1).** `WalA.satM : Nonempty (Fs.FsStepSat (Fs.NoFileMax Sio) (S := ext))` beside `cov`
  (`storage/WalRecs.lean`); `etcdFsExts_satM` (`lib/etcdstart/FsExts.lean`, `fsStepSat_and_right etcdSQ (NoFileMax
  allIo)` over `etcdFsSemStall`); `etcdWalArea`/`walAreasFresh_boot`/`wp_walAreas` (`WalAreas.lean`) and `walAreas_upd`
  (`crash/MemberFirstShare.lean`) take `hsatM` after `hsatL`; the five callers pass `etcdFsExts_satM`; the positional
  destructurings in `crash/MemberBoot.lean` and `crash/MemberFirstF0.lean` name `satM`. No other `WalA` builder (parts
  have none). Ledger entry (last) updated: "an area field, not a premise of each spec", plus the open point below.
  Full build GREEN (74553 jobs, `/shared/tmp/whr11-build2.log`); tier ok (191), bounds ok (380), copy-part 0 differ.
- **STOP (task 2), needs a ruling.** The layer-0 writer specs take **no area**: each ranges over `{Sio}` with the
  section instance `[FsStepSat (NoIoErr Sio)]` (and `cut.spec` `[FsStepSat (NoMapLockErr Sio)]`) and takes coverage
  as a premise (`∀ st i, Sio.ino st i` / `walCov Sio → …`), which layer 1 supplies from `a.cov`. So "use `a.satM` as
  they use `a.cov`" means a per-spec premise, which the brief forbids. Same for the bricks
  (`wp_tailPWriteFinishWNE`/`wp_tailWriteWNE`: no area; their disjunction stays). Exact change needed, each spec:
  - `encoder.encode.specTailNoErr`: `o0 + (out ++ pend ++ frame (walRecEnc ⟨t, hash.crc32.crc32c c d, d⟩)).length ≤
    maxBytes →` becomes `Nonempty (FsStepSat (NoFileMax Sio)) →`.
  - `WAL.saveEntry.specNoErr`: `h.o0 + h.out.length + h.pend.length + ((Mr.encEntry e).length + 64) ≤ maxBytes →`
    becomes `Nonempty (FsStepSat (NoFileMax Sio)) →`; `encodeState`/`saveState.specNoErr` the same for their
    `((Mr.encState hs).length + 64) ≤ maxBytes →`.
  - `WAL.sync.specNoErr`/`specCNoErr`: `h.rest = 0 → h.o0 + h.out.length + h.pend.length ≤ maxBytes →` becomes
    `h.rest = 0 → Nonempty (FsStepSat (NoFileMax Sio)) →`.
  - `WAL.sync.specCut`, `WAL.cut.spec`: `(walCov Sio → h.o0 + h.out.length + h.pend.length ≤ maxBytes) →` becomes
    `(walCov Sio → Nonempty (FsStepSat (NoFileMax Sio))) →` (or the unconditional premise).
  Layer 1 (`CalleeCov`, `Save`, `SaveSnapshot`, `syncCut`) then passes `a.satM`; the alternative is the instance as a
  section `variable` beside `NoIoErr` (also per spec). Either way the posts and every top-level text are unchanged
  and `NoFileMax` is already in the statements.
- **Then (unchanged from WHR-10):** `encodeTailNoErr`'s `< 2 ^ 62` (`tailOkW`) needs a source other than the room
  (`sz ≤ 0xffffffff000`, `hrs`, the encoder's pending bound); `walHdl := walOpenWFI` (`HandleRoom.lean` retires);
  `wal.Create.specSrv`'s docstring item 2; then step 4.

### Earlier START HERE (WHR-10, 2026-12-06: merge of `lean` + ledger + step 3's first brick, full build GREEN)

- **Done.** `13609ff3b3` merges `lean` (103 commits, no conflicts; `status-history.md` 20967 lines = lean's; lean's new
  files name the old `etcdFsSem`/`etcdNetExtsSemantics` only in comments). `6f8b17d981`: the step-3 ledger entry
  (`notes/specs-only/ledger.md`, last entry). `98f04d54bf` (step 3, first brick): `TailWriterWNE.lean`'s
  `wp_tailPWriteFinishWNE` takes `hoffM : fl.off < maxBytes ∨ Nonempty (FsStepSat (NoFileMax Sio))` (at or past
  `maxBytes`: `wp_ext_postS` with `Ψ := False`, `e0 := stallLoop`, the peek as accessor, the reducibility from
  `wp_tailPWriteFinishW`); `wp_tailWriteWNE`'s `hmaxb` the same disjunction; `tailOkWNE` takes a first argument `M`
  (`tailOkW ∧ (o0 + |ys| ≤ maxBytes ∨ M)`) and `wal.tailWriterWNE`'s guard is `tailOkWNE (Nonempty (FsStepSat
  (NoFileMax Sio)))`; its callers (`encodeTailNoErr`, `syncNoErr`, `cut`, `tailWriterWE`) pass `Or.inl` of their
  bound, so **no Spec text changed yet**.
- **Full build GREEN** after all three (74553 jobs, `/shared/tmp/whr10-merge-build.log`); `tier-check --check` ok
  (191), `bounds-check --check` ok (380). `tcb-report --check` not rerun.
- **Open question for etcd-grove-03 (before the Spec texts change):** dropping the room needs the instance
  `[FsStepSat (NoFileMax Sio)]` on the WAL writers' specs (`encode.specTailNoErr`, `saveEntry`/`encodeState`/
  `saveState.specNoErr`, `sync.specNoErr`/`specCut`, `cut.spec`, `Save`/`SaveSnapshot`/`Close` through `walHdl`) and a
  field `satM : FsStepSat (NoFileMax Sio)` in `WalA` (`storage/WalRecs.lean`), discharged in `etcdWalArea`
  (`lib/etcdstart/WalAreas.lean`) by `fsStepSat_and_right etcdSQ (NoFileMax allIo)` at `etcdFsSemStall`. That is an
  added (typeclass) premise, the form the 12-05 `NoFileMax` decision takes; the brief forbids added premises, so it
  waits for a ruling. Alternative without an instance on the specs: each room premise becomes `walCov Sio →
  Nonempty (FsStepSat (NoFileMax Sio)) ∨ room` (weaker, but clumsy).
- **Next, once ruled:** the specs' `hroom`s go (the bricks above take the instance's disjunct); one thing to watch is
  that `encodeTailNoErr`'s `< 2 ^ 62` (`tailOkW`) was derived from `hroom`: it needs another source (`sz ≤
  0xffffffff000`, `hrs`, the encoder's pending bound). Then `CalleeCov`, `Save`, `SaveSnapshot`, `syncCut`, and
  `walHdl := walOpenWFI` (`HandleShared.lean`; `HandleRoom.lean` retires), then step 4 (the law through
  `walOpenWS_alloc`, see WHR-9's task-0 notes below).

### Earlier START HERE (WHR-9, 2026-12-06: step 2 WRITTEN, build RED at its first file; task 0 OK)

- **Task 0 (`bootstrap.walHandleStepK.law`, `b4r-r18` `6a42801f7f`, `CrashCoreLaws.lean:46`): OK for `walOpenWS_alloc`.**
  Mask: any `E`, no later; `walOpenWS_alloc` allocates its invariant at any `E` (its `inext` is the allocation's own).
  Inputs: once step 3 makes `walHdl`'s covered arm `walOpenWFI`, the law's `walOpenWFI` gives `walHdl a.Sio`; `walFilesK … true`
  gives `walDiskAtI`/`walNamed` and (`walFilesFactsC` at `walRestartHist Hs`) metadata, `sized`, `walEntsSized`, `walRead`, so
  `walHistH h (walRestartHist Hs) true` with a fresh `γh` (`monoListAuth` allocated); `walPurgeW` is `walPurgeRight`; the synced
  bound at `|walRestartHist Hs|` is `restartOkL`'s; `walLenLb … 0` from the length bound (`walLenLb_mono`); `walAreaOk` is
  persistent and goes into `storage.walOpen`. One remark, not a blocker: the **half call permission** is consumed and nothing in
  the post uses it (`restartOkL` has no call permission; `walAreaHeld`, which `wal.restartOkL_bundle` needs, does). Either give it
  back in the post beside the path share and `walAreaRes`, or drop it from the inputs.
- **Step 2, commit `7fc0624583` (WIP), UNBUILT past its first file.** Written: `FsExts.lean` defines `etcdFsSemStall`
  (`Fs.fsSemStall (etcdSQ ∧ NoFileMax allIo) etcdCQ`) and `etcdFsExtsStall` in place of `etcdFsSem`/`etcdFsExtsSemantics`;
  `etcdFsSemOk` from `Fs.fsSemStall_ok` + `Fs.stepKeepsNS_noFileMax` (new, `Stall.lean`); new `etcdFsSQSat` (from `fsSemStall_sat`
  by `fsStepSat_and_left`) feeds `etcdFsNoErr`/`etcdFsExts_sat{,L}` (names kept). `NetExts.lean`: `etcdNetExtsStall` in place of
  `etcdNetExtsSemantics`. `EnvTransfer.lean`: only the stall transfers (the duplicate defs, `etcdNetExts_robust`/`etcdFsExts_robust`
  and their helpers are gone). `FilteredSem.fs_crash_interpS` generalized in place: `(S) (Q) (hc : S.crash → OsCrash ∧ Q)`;
  callers `AdequacyS`, `NetFs/EnvTransfer`, `NetExtsCrash` (at `etcdFsSemStall`) pass `fun _ _ h => h`. 48 Proof files were
  renamed mechanically (`etcdFsSem`→`etcdFsSemStall`, `etcd{Net,Fs}ExtsSemantics`→`…Stall`, `…_robust`→`…_robust_stall`).
  `TopLevelDefs.lean` files: only their `attribute [local instance]` lines (no definition there takes `GooseSemantics`; `HeapGS`
  depends on `GooseExts`/`GooseInterp` only, so this changes no meaning); their docstrings, and those of the trusted defs in
  `FsExts`/`NetExts` (`etcdSQ`, `etcdCQ`, `etcdEnvAssumption`, `etcdNetExtsReal`), are left alone (stale names in comments).
  The approved k8s/all Spec change is applied: `Hprem₁`/`Hprem₂` `letI := etcdNetExtsStall;`, the import of `EnvTransfer`, the
  comments at 59/62 and 141 (62: `Fs.fsSemWithS etcdSQ etcdCQ` → `etcdFsSemStall`, the same header sentence).
- **Full build: RED at its first changed file**: `GooseLang/Ext/Fs/Stall.lean:84:17` Unknown constant
  `Perennial.Fs.StepAssumption.and` (and `:88:8` follows from it). Fix: add `public import GooseLang.Ext.Fs.NoMapLockErr`
  to `Stall.lean` (and `GooseLang.Ext.Fs.FilteredSem` if `StepKeeps` is also missing). Nothing downstream of `Stall` was
  checked: every other edit is unverified. Then the full build again, `tier-check`/`bounds-check`/`tcb-report --check`.
- **What step 3 needs first:** a green step 2. Then the ledger entry (`notes/specs-only/ledger.md`) for dropping the room premises,
  before editing the WAL Spec files.

### Earlier START HERE (WHR-8, 2026-12-06: plan step 1 COMPLETE, full build GREEN)

- **Step 1 done.** Full `lake build` green (74537 jobs, after `e59c15df18`); `etc/tier-check.py --check` ok (191 known),
  `etc/bounds-check.py --check` ok (380). Fixes: `ed8e7e937d` (TailWriter/W/WNE: the commit arm's `Hclose` takes
  `segResF F' g'`, so `unfold segResF` before `rw [F' !! g'.ino = none]`; WHR-7's edit had replaced
  `wp_tailPWriteStartW`'s body and `wp_tailPWriteFinishW`'s header in `TailWriterW.lean` with the finish body: restored
  from `1600692aec~1`), `e59c15df18` (`NoErrSpecsRename.lean`: `wp_logStepSQ` takes the `hn : ¬ StallOp op` autoParam,
  passed to `wp_logStepSWQ`). `lib/durable/Write.lean` (both) needed nothing.
- **Step 2 survey (no edits).** The statements are already over the real semantics (`RobustWithAssumption
  etcdEnvAssumption`, `etcdNetExtsReal`/`etcdFsExtsReal`); the six proofs closing with `etcdNetExts_robust`/
  `etcdFsExts_robust` switch to `…_robust_stall`: `Proof/…/examples/{etcd/all,k8s/all,mvccfull,etcd/dist/putget,
  etcd/dist/putgetk,etcd/dist/kvremote}/TopLevelRobustness.lean` (untrusted proofs). Their adequacy/instance plumbing
  (`etcdNetExtsSemantics`/`etcdFsExtsSemantics`/`etcdFsSem`/`etcdFsSemOk`/`etcdFsExts_sat{,L}`) moves to
  `etcdNetExtsStall`/`etcdFsExtsStall`: `lib/etcdstart/{FsExts,NetExts,NetExtsCrash,AdequacyMembers}.lean`, and
  `etcd/all/{Adequacy,Disjoint,Results,TopLevelDefs}`, `k8s/all/{Adequacy,Disjoint,Results,TopLevelDefs}`,
  `mvccfull/{Adequacy,Results,TopLevelDefs,TopLevelWitness}`, `etcd/dist/{AdequacyClient,BootBad,BootFactsSat,BootSkel,
  PremiseWitness,TopLevelDefs,TopLevelWitness}`, `etcd/dist/crash/{ClusterStartCC,EtcdBootCOff,MemberCrashBoot,
  MemberFirstShare}`, `etcd/dist/{kvremote,putget,putgetk}/{AdequacyClient,AdequacyMember,Start,TopLevelDefs,
  TopLevelWitness}` (those that exist), `etcd/dist/server/AdequacyMember`, `k8s/dist/{BootBadLinked,BootLinked,BootSkel,
  LocalDummy,TopLevelWitness}`, `bbolt/{etcdapi,netscw}/TopLevelDefs` (about 50 files; `grep -rln
  'etcdFsSem\b\|etcdFsSemOk\|etcdNetExtsSemantics\|etcdFsExtsSemantics'`). New obligations: `FsSemOk`/`FsStepSat`
  instances for `etcdFsSemStall` (step 1's generalization admits the stall step).
  **One trusted text changes:** `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/all/TopLevelRobustness.lean`
  states its Iris premises over the restricted, stall-free semantics (lines 141-147):
  before `letI := etcdNetExtsSemantics;` (twice: `Hprem₁`, `Hprem₂`; comment at 141 and header at 59 name it), after
  `letI := etcdNetExtsStall;` (and the comments: "the file extension restricted by the environment assumptions, with the
  proof-only stall, `etcdNetExtsStall`"), importing `lib/etcdstart/EnvTransfer` (a defs module). Unless those premises can
  be transported from `etcdNetExtsSemantics` to `etcdNetExtsStall` (they contain WPs; no such transfer exists), k8s/all
  cannot move without this change: needs approval. The other Spec `TopLevelRobustness` files name `etcdFsSem` only in
  comments (etcd/all:43, etcd/dist:71, putget:63, k8s/all:52, k8s/dist:78), stale but harmless; `Premises.lean`,
  `Robustness/`, `TrustedCode/` name neither.

### Earlier START HERE (WHR-7, 2026-12-06: KNE and the three WAL finishes written, UNBUILT; build RED upstream of them)

- **Commit `1600692aec` (WIP, not built green):** `wp_osPWriteFinishKNE` (`NoIoErrSpecs.lean`) takes `W`, a persistent
  peek `□ (W -∗ notCrashed -∗ |={E,Ei}=> notCrashed ∗ pwTok ∗ (pwTok ={Ei,E}=∗ W))` and the K accessor from `W`; its commit
  is over every `e` and closes `W`, then `⌜e = 0⌝ -∗ Φ` (the errno is only known after the fupd). `TailWriter.lean`
  (`wp_osPWriteFinishK false`, `rw [pwPostK_false]`; `hzf0`/`hgl`/`hT`/`hex0` moved before the split), `TailWriterW.lean`
  (`K true`), `TailWriterWNE.lean` (`KNE`, peek proved as `#Hpeek`) now open `walInv` as the accessor, no `wp_atomic_nc`;
  the stall closes `Hclose` with `g0, lay.wr, F` (`walsOk_self`/`tailLay_self`; for `walInvBody_tail` the pure part
  written inline, no new helper). New: `pwTok_facts` (`Write.lean`), `segResF_flW` (`TailWriter.lean`); `tailLay_self`
  moved `TruncSupPure` → `TailStepPure`; `TailWriterW` imports `TruncSupPure`.
- **Build (targets `NoIoErrSpecs`, `TailWriterWNE`, `TruncSup`): RED before reaching them**, first error in a file not
  touched this session: `GooseLang/Ext/Fs/NoErrSpecsOpenFile.lean:51:52` (`⟨...⟩`: expected `StallOp "Open" → False`),
  `:51:11` rcases, `:57:40` (`hc : MapLockCovers …` where `autoParam (¬StallOp "Open") FsStepSat.sat._auto_1` is
  expected), `:57:43`, `:57:76`: `FsStepSat.sat`'s arguments gained a `¬StallOp` premise; the call sites there pass the
  old argument order. Fix that first (pass the `¬StallOp "Open"` proof, then shift), then rebuild the targets above;
  every edit of `1600692aec` is unverified.
- `lib/durable/Write.lean`: main tree's is over `durableExt` (`wp_atomic_nc`, no fs stall), WalTester's uses
  `wp_notCrashed_acc`; neither touched; whether either is red is unknown until a full build.
- **Left:** green the above, then the FULL build, `etc/tier-check.py --check`, `etc/bounds-check.py --check`. Plan step 1
  is NOT complete.

### Earlier START HERE (WHR-6, 2026-12-06: `Proof/os` green; item 2 done but `KNE`; WAL sites left)

- **Green (local builds, commit `0150b75f5b`):** `Fs.{World,Write,Truncate,TruncateBig,Falloc,WpPost,NoIoErrSpecs,
  NoIoErrResize,NoErrSpecsOpen}`, `Proof/os/{CrashOps,CrashStOps,CrashStILLong,WriteChunks,File__WriteAt,
  File__Truncate,ResizeAu,CrashStIL,CrashStILG}`. `etc/tier-check.py --check` ok. Importer leaves of `Write.lean`
  are most of the repository: not built (the WAL sites below are known red).
- **Item 2's design (done):** `wp_ext_postS` generalized in place: the resource `P` the no-error fact is read from
  is opened by an accessor `notCrashed -∗ |={E,Ei}=> notCrashed ∗ P ∗ (P ={Ei,E}=∗ Q)` inside the step's
  `wp.pre` (state interpretation in hand), the fact read, the accessor closed with `P` unchanged ("peek"), and
  `Q` goes to the spec's proof, which then opens the same thing again as the fs spec's accessor (commit/abort).
  `acc_self` (`WpPost.lean`) is the accessor for a held `P` (`Ei = E`, `Q = P`). Peeks: `osAUnc_acc_peek`
  (`ResizeAu.lean`, with `osAUnc_acc`), `csAcc_peek` (`CrashStIL.lean`, `W = I ∗ Tok st`; `wp_post_condS`
  unchanged). The `⌜P → Ψ⌝` of `wp_post_condS` now comes after the commit's fupd: `iintro %hne` moved after the
  last `imodintro` of each commit.
- **Left:**
  1. `wp_osPWriteFinishKNE` (`NoIoErrSpecs.lean`) still takes the token (old form, via `acc_self`); generalize it
     to take `W`, a persistent peek `□ (W -∗ notCrashed -∗ |={E,Ei}=> notCrashed ∗ pwTok ∗ (pwTok ={Ei,E}=∗ W))`
     and the K accessor from `W`; then `TailWriterWNE.lean:102`.
  2. `TailWriter.lean:263` (`wp_atomic_nc` + `wp_osPWriteFinish`): switch to `wp_osPWriteFinishK false fl.t i …`
     (args known before opening: `i`, `fl.*`), `rw [pwPostK_false]`, the opening (`walInv_open`,
     `walInvBody_tail`) as the accessor, post `%k %e %zs %hke %- %- Hm Hrg -`. The abort must close
     `walInvBody_tail`'s `Hclose` with `g0, lay.wr, F` (needs `SegExact g0`: `hex0`'s proof, from `hom`/`hgl`/`hT`,
     moved before the split; `tailLay_self hs`; there is no `walInvBody_tail_same`, model it on `TruncSup`'s
     `walInvBody_tailW_same`), then `Hcl`. Drop the identity `Hid`.
  3. `TailWriterW.lean:335` (same, with `walInvBody_tailW_same`) and `lib/durable/Write.lean`.
  4. Then importer leaves of the touched files and `etc/tier-check.py --check`.

### Earlier START HERE (WHR-5, 2026-12-06: plan item 1 written, sites partly moved; build RED at `Write.lean:1386`)

- **Build (b0: `World`, `Write`, `Truncate`, `TruncateBig`, `Falloc`):** only one error, at
  `GooseLang/Ext/Fs/Write.lean:1386:15`: "`unfold` failed to unfold `pwTokG`" in the stall arm of
  `wp_osPWriteFinishKG` (the abort's side goal; the earlier `unfold pwTokG osTok` had already unfolded the
  abort's premise, so `Ht` is a bare `gElem …`). Fix: write `try unfold pwTokG osTok` there, as in the
  resize specs' stall arms. `World` (WHR-4's `wp_extStepNC`, the generalized `wp_os_stepXS/S`, and the new
  `acc_trivial` and `wp_value_acc`) compiled; whether `Truncate`/`TruncateBig`/`Falloc` compiled is not
  confirmed (their output is not in the filtered log). The second build (b1: `NoIoErrSpecs`, `NoIoErrResize`,
  `Proof/os/{WriteChunks,CrashOps,CrashStOps,CrashStILLong,File__WriteAt,File__Truncate}`) was stopped
  before it finished: **everything below except `World` is unverified.**
- **Written (WHR-5, commit after 6dab4dd270):**
  - `World.lean`: `acc_trivial` (`P -∗ Q -∗` the accessor that opens nothing, `Ei = E`); `wp_value_acc`
    (`|={Ei,E}=> Φ v ⊢ |={Ei,E}=> WP v`, for the value arms).
  - Generalized in place: `wp_osPWriteFinishKG`, `wp_osPWriteFinishK`, `wp_osFtruncateFinishK`,
    `wp_osFtruncateFinishBig` and `wp_osFallocFinishK` take `{Ei} (hE : ↑osN ⊆ Ei)` and the accessor
    `notCrashed -∗ |={E,Ei}=> notCrashed ∗ tok ∗ ((tok ={Ei,E}=∗ True) ∧ (∀ r, post ={Ei,E}=∗ Φ r))`.
    The stall arm aborts (and rebuilds `tok` from `Ht` and its pure facts); the value arms use
    `wp_value_acc` and then `icases HΦ with ⟨-, HΦ⟩`.
  - The plain wrappers keep the old form, proved through `acc_trivial`: `wp_osPWriteFinish`,
    `wp_osFtruncateFinish`, `wp_osFallocFinish`, `WriteChunks`' `wp_osPWriteFinishG`, and `NoIoErrSpecs`'
    `wp_osPWriteFinishKNE`. Their callers are non-atomic (`wp_apply … as`), so their signatures are
    unchanged. The atomic sites call the `K` forms directly (`K false`, with `rw [pwPostK_false]` or
    `rw [rsDoneK_false, rsUndoneK_false]`).
  - Call sites moved off `wp_atomic`, with the opening as the accessor and the abort closing it with the
    unchanged state: `CrashOps.wp_osPWriteFinish_cf` (`cf_open`), `CrashStOps`' `PWriteFinish` and
    `FtruncateFinish` sites (`hacc`/`CsAcc`), and `CrashStILLong`'s `FtruncateFinishBig` site.
- **Left:** `CrashStIL` ×2 and `CrashStILG` (they go through `wp_post_condS`/`wp_ext_postS`, which need the
  token before the step: they wait for item 2, the no-error fact moved into the step, like `ResizeAu`);
  `ResizeAu` ×2 (item 2); the WAL's `TailWriter:263` (`wp_osPWriteFinish` inside `walInv`: switch it to
  `K false` with `inv_nc_acc` as the accessor), `TailWriterW:335`, `TailWriterWNE` (through
  `wp_osPWriteFinishKNE`, which also needs item 2) and `lib/durable/Write.lean`.

### Earlier START HERE (WHR-4, 2026-12-06: decision (a) foundation in `World.lean`; call sites not yet moved; build RED in `Proof/os`)

- **Why `wp_aunc_step` cannot be generalized at the WP level (WHR-4).** Its inner obligation is
  `α -∗ WP op @ Ei {{ … }}`: the inner WP consumes `α` (the token) before the step, so on a stall
  (`stallLoop`, not a value) the outer lemma has no `α` to abort with, and it cannot get from `Ei`
  back to `⊤` (`WP stallLoop @ Ei` doesn't help: the masks must close inside the step). No
  WP-level rule (any `Atomic`-like instance, a self-step, `∧` tricks) gets around this. The abort has
  to be done by the step's own proof, which still holds the token on the stall arm (the `osTok` fragment
  is only looked up, `gAuth_lookup`). So decision (a) works at the step level, as below.
- **Done (WHR-4):** `World.lean`: `wp_extStepNC` (Perennial's `wp_extStep` whose update before the step
  also gets `notCrashed` and gives it back: built from `wp_lift_base_step` and the bstate split, as
  `goose_wp_lift_base_step`); `wp_os_stepXS`/`wp_os_stepS` generalized in place: an accessor
  `notCrashed -∗ |={E, Ei}=> notCrashed ∗ A` is opened before `osInv` (`hE : ↑osN ⊆ Ei`), `A` goes to the
  continuation, and the continuation closes it after the step (`|={Ei, E}=> WP e' @ E`). Its four users
  (`Write.lean`'s `wp_osPWriteFinishKG`, `Truncate.lean`'s `wp_osFtruncateFinishK`, `TruncateBig.lean`'s
  `wp_osFtruncateFinishBig`, `Falloc.lean`'s `wp_osFallocFinishK`) pass the trivial accessor (`Ei = E`,
  `A = True`, `imodintro` before `wp_value'`/`wp_stallLoop`): their statements are unchanged.
- **Next (the plan for decision (a)):**
  1. Generalize those four fs specs in place: they take `Ei`, `hE : ↑osN ⊆ Ei`, and replace `tok -∗ (∀ r, post r -∗ Φ r)`
     with an accessor `notCrashed -∗ |={E, Ei}=> notCrashed ∗ tok ∗ ((tok ={Ei, E}=∗ True) ∧ (∀ r, post r ={Ei, E}=∗ Φ r))`
     passed to `wp_os_stepS` as `A`. The stall arm aborts (`tok`, still held), and each `wp_value'` arm commits. Old-form
     callers (`WriteChunks.lean:278`, the `…K false` wrappers `Write.lean:1870`,
     `Truncate.lean:1448`, `Falloc.lean:223`, `CrashStILLong.lean:161`) pass `Ei = E` and the trivial accessor.
     Thread the accessor through the wrapper layers the crash sites call (`wp_osPWriteFinishK`, `wp_osPWriteFinish`, …):
     each layer rewrites the post inside its commit closer.
  2. The `osAUnc` opening as an accessor: `osAUnc_unfold`, framed from `osAuMask, ∅` to `⊤, ⊤ \ osAuMask`
     (`fupd_open_au`/`fupd_close_au`). The abort gives back `osAUnc` (dropped on a stall). That replaces `wp_aunc_step` for the
     three finish ops in `ResizeAu.lean` (`wp_osFtruncateFinish_au`, `wp_osFallocFinish_au`). Note that their `wp_ext_postS`
     wrapper (the no-error fact read off the step) needs `rsTok` *before* the step, which only the accessor
     holds now. Move that fact into the step: use `wp_os_stepXS`'s `ExtSemantics.step` premise, or put an
     `FsStepSat` conclusion in the fs spec's commit.
  3. `cfInv` sites (`CrashOps:324`, `CrashStIL` ×2, `CrashStILG`, `CrashStILLong`, `CrashStOps` ×2): the accessor is
     `cf_open` (`⊤ → ⊤ \ ↑N`, `hN : ↑osN ⊆ ⊤ \ ↑N`). Abort closes with the unchanged contents; commit is the rest of the
     current proof. WAL `TailWriter{,W,WNE}` and `lib/durable/Write.lean`: the same with `walInv` opened by `notCrashed`
     (`inv_nc_acc`).
- **Build state at the stop (WHR-4):** `lake build GooseLang.Ext.Fs.World` GREEN (2179 jobs) with the WHR-4 edits
  (`wp_extStepNC`, `wp_os_stepXS`/`S` generalized). The four users (`Write`, `Truncate`, `TruncateBig`, `Falloc`) with the
  trivial accessor are NOT built yet: build them first next.
- WHR-3's findings below still hold (soundness of the target; the stall arms).

### Earlier START HERE (WHR-3)
#### (WHR-3, 2026-12-06, step 1 BLOCKED on a design question; WIP commit, build RED in `Proof/os`)

- **Soundness of the `stallLoop` target (WHR-3, task 0): fine.** No trusted text has a stall for
  `PWriteFinish`/`FtruncateFinish`/`FallocFinish` (`Impl.lean`'s self-steps are only `LockStep`'s blocking
  wait and `MmapStall`); the stall is only in the untrusted `fsSemStall` (`Stall.lean`). The statements
  (`etcd_robust.spec` etc.) are `RobustWithAssumption etcdEnvAssumption` over the real semantics
  (`etcdNetExtsReal`/`etcdFsExtsReal`, `Fs.fs_semantics`); `etcdNetExts_robust_stall`/`etcdFsExts_robust_stall`
  (`etcdstart/EnvTransfer.lean`) get them from `Robust` over `etcdNetExtsStall`/`etcdFsExtsStall` by
  `RobustWithAssumption.of_filtered_ex`, which uses of a filtered step only that the real semantics has a step
  from the same state (`fsSemStall_step_ex`); a covered run never contains a stall. The target is irrelevant.
- **Done (WHR-3, checked with `lean-check -a`):** the stall arm in `Write.lean` (`wp_osPWriteFinishKG`),
  `TruncateBig.lean`, `Truncate.lean` (`FtruncateFinish`; `wp_osResizeStart` got the autoParam `hn`), `Falloc.lean`;
  `hn` threaded through `TreeSharedLog.lean`'s seven `wp_logStep*` wrappers and `TreeSharedOut.lean`'s `wp_fs_stepO`;
  `wp_ext_postS` generalized in place (`e0`, `He0`; `hΨ` concludes `… ∨ e' = e0`; callers pass `stallLoop` and
  `wp_stallLoop _`); `fsStepSat_or_stall` (`NoIoErrSpecs.lean`); `pwFinish_noErr`/`ftFinish_noErr`/
  `fallocFinish_noErr` conclude `… ∨ e' = stallLoop`; `wp_ext_stallS`'s proof fixed (`subst`, it never compiled);
  `CrashFile.lean`'s `FsRetOp` has `ne_stall` and no `StallOp` instances. Green: `Write`, `TruncateBig`, `Truncate`,
  `Falloc`, `TreeSharedLog`, `WpPost`, `NoIoErrSpecs`, `NoIoErrResize`, `NoErrSpecsOpen`, `CrashFile`.
- **BLOCKER: a `StallOp` call is no longer atomic, and the crash proofs open invariants around them.**
  `wp_atomic`/`wp_atomic_nc` (through `fsOp_atomic`) and `wp_aunc_step` (`SharedAu.lean`, needs `[FsRetOp op]`) are
  used on `PWriteFinish`/`FtruncateFinish` in `Proof/os/{CrashOps (wp_osPWriteFinish_cf), CrashStIL
  (wp_osPWriteFinish_L, wp_osFtruncateFinish_L), CrashStILG, CrashStILLong, CrashStOps, ResizeAu (×2)}` and the WAL's
  `TailWriter{,W,WNE}.lean` (`wp_tailPWriteFinish*`), `lib/durable/Write.lean`. First errors: `ResizeAu.lean:170,243`,
  `CrashOps.lean:324`. No `Atomic` instance can hold (the stall steps to a non-value; a self-step would not either),
  and the stall arm cannot close an opened invariant from inside the inner WP (it is at the inner mask). Options for the
  coordinator: (a) stall-aware logically atomic specs: re-prove these finish specs over `wp_os_stepS` with the
  caller's invariant/AU opened inside the step, committing on a value and **aborting on the stall** (the stall
  leaves the state unchanged, so the precondition, `pwTok`/`rsTok`/`cfOwn`, is intact and closes the invariant);
  a `wp_aunc_stepS` for `osAUnc` (abort arm) and a `wp_atomic`-replacement `wp_os_stepS`-based rule for `cfInv`;
  (b) keep the stall out of the program logic and keep the `EFBIG` case in the WAL's proof (the plan's step 3 changes).
  Not started: needs a decision.

### Earlier START HERE (WHR-2)


- **Task 0 answered: the os model's `Write` loop retries** (`models/os/model.go:313-353`, `(*File).Write`):
  `pwrite`s at `off + nn` until all of `b` is written or one fails; no `io.ErrShortWrite` (Go's is
  always overridden by the errno, the model's comment cites `internal/poll/fd_unix.go:391-404`). A
  crossing write lands its prefix (errno 0), and the retry starts at `maxBytes`, where it only stalls
  under `NoFileMax`. Step 3's plan stands.
- **Design change from the plan: the stall steps to `stallLoop`, not to itself.** `stallLoop`
  (`SemOk.lean`) is `(rec f _ := f #()) #()`, which only steps to itself; `wp_stallLoop` (`World.lean`)
  holds of any postcondition with no resource. Why: a self-step forces each caller's continuation to
  rebuild its own precondition for a Löb IH after it has already split its resources; with the loop the
  stall arm only gives the files' world back unchanged and `iapply wp_stallLoop`. `fsSemStall`
  (`Stall.lean`, untrusted) changed accordingly; `fsExts_robust_stall` and `EnvTransfer` need only
  `fsSemStall_step_ex` (the stall's target is irrelevant to them).
- **Done (built green: `GooseLang.Ext.Fs.World`, `.Stall`):** `StallOp` moved to `SemOk.lean`;
  `FsSelfStep o v h st e' h' st' := StallOp o ∧ e' = stallLoop ∧ h' = h ∧ st' = st`; `FsSemOk`'s field is
  now `step_or_self` (FsStep ∨ FsSelfStep), with `FsSemOk.step_sub` a theorem of the old shape plus an
  autoParam `hn : ¬ StallOp o` (so the 27 call sites with a literal non-stall op compile unchanged);
  `FsStepSat`'s field `sat_or_self`, `FsStepSat.sat` the same way; `fsStepSat_and_left/right`,
  `HandleShared`'s two instances, `noIoErr_step`/`noIoErr_pathErrno`/`noMapLockErr_step` (autoParam
  `hn`); `fsSemStall_ok` (from `StepKeepsNS SQ`: keeps every non-`StallOp` step) and `fsSemStall_sat`;
  the lifting lemmas `wp_os_stepXF/X/step/LX/L`, `wp_fs_stepMX/M` take `hn` (autoParam), and the stall
  forms `wp_os_stepXS`/`wp_os_stepS` (continuation gets `FsStepV ∨ FsSelfStep`); `wp_ext_stallS`
  (`WpPost.lean`: a call every step of which goes to `e0` has `e0`'s WP); the payoff rule
  `wp_pwFinish_stall` (`NoErrSpecsOpen.lean`, not yet compiled: under `FsStepSat (NoFileMax Sio)` a
  covered `PWriteFinish` of a write at `off ≥ maxBytes` has WP of anything). Generic callers given `hn`:
  `Locks.lean` (`wp_osLockStepP`, `wp_osLockStep`), `TreeSharedStep.lean` (`wp_callEndS`),
  `TreeSharedLog.lean` (the `wp_fs_stepMX op` caller).
- **Users of `FsSemOk.step_sub`: 27 call sites in 11 files** besides `SemOk.lean` (`World` 4,
  `NoIoErrSpecs` 4, `NoMapLockErrSpecs` 5, `NoErrRemoveSteps` 3, `NoIoErrResize` 2, `NoErrSpecsOpen` 2,
  `Specs` 1, `TreeSharedOut` 1, `Proof/os/{OpenAbsentNE 1, RemoveAllNE 3, CrashFile 1}`); all but the
  `StallOp` ones and the generic ones compile unchanged through the autoParam.
- **Next (in order):** (1) `Write.lean:1265` `wp_osPWriteFinishKG`: switch to `wp_os_stepS`; right after
  `iintro %e' %h' %st' %Hst`, `rcases Hst with Hst | ⟨-, rfl, rfl, rfl⟩`, and in the stall arm give the
  world back: re-join `Htok` with `(BigSepM.bigSepM_delete … Hti).2` from `Hm Hbs Htok` (split at line
  1292; `htm`/`htlo` rewrote their types), frame `HAb HAm HAf HAt Hcells Hσ`, `⌜⟨hwf, hcoh⟩⟩`, then
  `iapply wp_stallLoop` (drop `Ht`). Same for the `FtruncateFinish` callers (`TruncateBig.lean:40`,
  `Truncate.lean:1348`) and `FallocFinish` (`Falloc.lean:114`). (2) `Proof/os/CrashFile.lean`'s
  `FsRetOp`/`fsOp_atomic`: a `StallOp` is no longer atomic (its stall steps to a non-value): add a field
  `ne_stall : ¬ StallOp o` (pass it to `step_sub`) and drop the three `StallOp` instances; see what used
  their atomicity. (3) The `*_noErr` lemmas on `StallOp`s (`pwFinish_noErr`, `ftFinish_noErr`,
  `fallocFinish_noErr`): conclude `(∃ r, e' = Val r ∧ …) ∨ e' = stallLoop`, and their WP wrappers
  (`wp_pwFinish_postNE`, `NoIoErrSpecs.lean:218/258`, `NoIoErrResize.lean:117`, `Proof/os/ResizeAu`,
  `CrashStIL`, `CrashStILG`) need a `wp_ext_postS` that admits that arm (in its proof, the `stallLoop`
  case is `wp_stallLoop`; `WpPost` must not import the fs files: take `e0` and its WP as arguments, as
  `wp_ext_stallS`). (4) Build `GooseLang.Ext.Fs` + `Proof/os` + importers' leaves
  (`etc/importers.py --leaves`), `etc/tier-check.py --check`. Step 2 (`etcdFsExtsStall`) not started;
  `fsSemStall_ok` needs `StepKeepsNS (etcdSQ ∧ NoFileMax allIo)`: `noIoErr_noMapLockErr_keeps` plus
  "`NoFileMax` holds of every non-`StallOp` step" (its two clauses are about `StallOp`s only).

Scope probe WHR-1 (etcd-grove-03), read only, no Lean changed. Branch `wal-hdl-room/2026-12-06` off `lean`
`6bab3b55d2`; the lent rows read on `b4r-wire/2026-12-06` (`52e22dfe9b`).

## (1) What the "room" is, and the exact missing step

- `wal.Reopen.specSrv.law` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/WalReopenLaw.lean`): `walReopened a … ∗
  (the area's path share and `walAreaRes`) ⊢ |={⊤}=> wal.restartOk cfg id cid w σ Hs`. `walReopened`
  (`OpenWalDefs.lean:381`) holds the reopened WAL as `walOpenWFI walSrvP walSrvMr w a.dir i` (a quiescent handle,
  **no size bound**), plus the disk, name, synced and length marks, the area's `walAreaOk` and half call permission, and
  the files' facts. `wal.restartOk` (`WalApi.lean`) needs `storage.walOpen h 1`, i.e. `walOpenWS h.Sio … h.γ 1`.
- `walOpenWS` is made only by `walOpenWS_alloc` (`storage/wal/HandleShared.lean:280`), which takes
  `walHdl Sio P Mr w dir i := (⌜¬ walCov Sio⌝ ∗ walOpenWFI …) ∨ walOpenWFR … walFreshRoom i`.
- **`walHdl` is not a ghost resource**: it is the handle plus a pure bound. `walOpenWFR … k` (`HandleRoom.lean`,
  sealed) is `walOpenWF` with `o0 + |out| + |pend| + k ≤ maxBytes`; `walFreshRoom := maxBytes - 2^43`. Every server
  WAL handle has `cov : walCov h.Sio` (`WalH`, `storage/WalRecs.lean:146`), so the first arm is refuted and the server
  needs the room arm: the reopened tail's stream must end at or below `2^43` bytes.
- **The missing step**: `walOpenWFI → walOpenWFR … walFreshRoom` for the reopened tail. Nothing gives it (not
  `ReadAll.spec`, not `RecordSnapshotDrop.spec`), and **it is unprovable in today's model**: the reopened tail is
  unbounded (`notes/wal-units/noioerr.md`, "Decision (2026-12-04)", "Why no bound holds": a crash between
  `SaveSnapshot`'s sync and its size check/`cut` leaves a durable snapshot record past `SegmentSizeBytes`, the
  restart's `RecordSnapshotDrop` appends to it, repeat; `Robust` quantifies over all step bounds). Everything else
  `wal.restartOk` needs is in `walReopened` (history `walRestartHist Hs` from `d'.H`, synced mark, metadata, purge
  right, `walRead Hs = some σ` from `walFilesFactsC`, the area's share): assembly only.

## (2) Existing invariants, or a new protocol?

Neither a ghost protocol nor a size invariant. The design was settled on 2026-12-05 (`notes/wal-units/stuck.md`,
"Retired", Upamanyu's choice (a), #50 7436803699): `EFBIG` at `maxBytes` is excluded by the environment assumption
`etcdEnvAssumption`'s `NoFileMax allIo` (`etcdstart/FsExts.lean`; on `lean`, in the 13 statements), so **the WAL room
laws retire** rather than being proved. What is not done is the proof side of that decision:
`etcdstart/EnvTransfer.lean` and `GooseLang/Ext/Fs/Stall.lean` say it plainly: "No proof is over [the stall
semantics] yet: the WAL's, which would drop the `EFBIG` case, need the program logic to admit the stall."

So the route to a theorem is:
1. **Fs program logic over `fsSemStall`** (`GooseLang/Ext/Fs`, proof device, untrusted). `FsSemOk.step_sub`
   (`SemOk.lean:22`) says every step is an `FsStep`; the stall (a `StallOp`'s second step stepping to itself) is not.
   Generalize it to `FsStep ∨ FsStallStep` (`step_ex` already holds), handle the stall arm in the lifting lemmas
   that use `step_sub` (8 files under `GooseLang/Ext/Fs`; impossible for non-`StallOp`s, a Löb loop for
   `pwrite`/`ftruncate`/`fallocate`), and state the payoff rule: under `NoIoErr` + `NoFileMax`, a `pwrite` that
   starts at or past `maxBytes` has WP of anything (it only stalls), and one crossing it lands a short prefix.
   `FsStepSat` (the `WalA.sat`/`satL` fields) must also admit the stall step.
2. **Switch the etcd deployments' proofs to the stall semantics**: `etcdFsExtsStall` in place of
   `etcdFsExtsSemantics`, closing with `etcdFsExts_robust_stall` (already proved in `EnvTransfer.lean`); about 45
   files name `etcdFsSem`/`etcdFsSemOk`, mostly instance plumbing.
3. **Drop the room from the WAL's writers**: the tail writer's error-free `pwrite` brick (`TailWriterWNE.lean`,
   now "at an offset below `maxBytes`") without the offset premise; the `os.File.Write` loop on a short write (it
   retries at `maxBytes`, which stalls: check the os model's loop); then remove the `hroom`/`walOpenWFR` premises
   and bookkeeping from `encodeTailNoErr`, `saveEntryNoErr`, `encodeStateNoErr`, `cut`, `syncNoErr`/`syncCut`,
   `Save`, `SaveSnapshot`, `Close`, `CalleeCov`; `walHdl`'s covered arm becomes `walOpenWFI` (`HandleRoom.lean`
   retires). About 15 files, with Spec statement changes (ledger entry first, `notes/specs-only/ledger.md`).
4. **Prove the law**: `wal.Reopen.specSrv.law_holds` in `WalApi`'s package (unseal `wal.restartOk` there):
   `walReopened`'s handle → `walHdl` → `walOpenWS_alloc` (fancy update, as the law states), the other conjuncts
   from `walReopened`'s marks and facts, and `walAreaHeld h.toWalA qp` from the lent area pieces.
5. **The lent form** (on `b4r-wire`): `Wt ⟨.files true, o⟩ ∗ srvFilesLent … ⇛ ∃ h, wal.restartOkL … h … ∗ tie h ∗
   Wt ⟨.handle, o⟩`, by `srvWalRow_filesHandle` (W12) then `srvHdl_shoot` (`srvHdlPending B.γhw ⊢ |==> srvHdlShot
   B.γhw h`, a plain one-shot ghost variable, already allocated with the rows) inside `openWALFromSnapshot`'s commit,
   and `walOpenWS_alloc` for the `storage.walOpen h 1` of `restartOkL`. The one-shot needs nothing new; the only
   new obligation is that the invariant allocation (`inv_alloc walShN E`) runs inside the lent opening's mask,
   which it can (any `E`). Step 4's assembly is reused; the graceful law is `wal.restartOkL_bundle` of it.

The alternatives were all ruled out on #50: a room law from the files (false, above), a third `walHdl` arm with no
room (`walCov ∗ walOpenWFI`, the writer may hit `EFBIG`), and the stuck handle (`wal-stuck`, two blockers:
`Fdatasync` on a stuck tail breaks `TailBound`; the apply goroutine's `SaveSnapshot` error `Panic`s,
`nonissues/etcd-apply-snapshot-wal-error-panics.md`).

## (3) Users of `h_walReopenSrv`

- `etc/link-lean-first-server.txt:1242` declares `?(h_walReopenSrv : wal.Reopen.specSrv.law …)` and passes
  `=h_walReopenSrv` to the four `etcdserver_bootstrap+Restart{Branch,Recover}{,T}` entries (lines 1255-1268).
- `Proof/.../etcdserver/Link.lean:4490` (generated): the section variable, `include`d with the other `?`
  hypotheses, so every Link theorem of that section takes it (17 mentions): the `bootstrap.wp_proofRestart{Branch,
  Recover}{,T}`, `wp_proofCrashContract`, `wp_proofRestartContract` chains, and through the `include` the
  `wp_bootstrapRaft…`/`wp_bootstrapStorage`/`wp_bootstrapBackend`/... wrappers.
- Proof users taking it as `hReo`: `bootstrapRestartBranch.lean` (six theorems, lines 186, 671, 1157, 1201, 1245,
  1289) and `BootRestartCore.lean:159`.
- On `b4r-wire`: the lent form replaces it for the crash-restart contract (`bootstrapCrashContractK`).

When it is a theorem: the list's `?` line goes, the four entries pass `=wal.Reopen.specSrv.law_holds` (a
law-holds callee, as `ClientCallLaws`), `etc/gen-link.py --server` drops the variable from 17 places; the proof files
are unchanged (they keep the hypothesis). No TCB change: the law is a Link hypothesis, not an axiom, and `bootstrap`'s
restart is not linked to a top-level result (the top-level theorems go through `axiom bootstrap.wp_proof_dist`, B4).
It is one of the hypotheses that axiom's replacement by a proof needs; `wal.Create.specSrv`'s room item (STATUS,
"Hypotheses left") disappears by the same step 3.

## (4) Estimate (~150k-token agent sessions)

| step | what | sessions |
|---|---|---|
| 1 | `FsSemOk` with the stall arm, lifting lemmas, the no-`EFBIG` `pwrite` rule, `FsStepSat` | 1-1.5 |
| 2 | etcd deployments onto `etcdFsExtsStall` / `etcdFsExts_robust_stall` | 0.5 |
| 3 | WAL writers without room (ledger, Spec changes, ~15 proofs, `walHdl`) | 1.5-2.5 |
| 4 | `wal.Reopen.specSrv.law_holds`, Link list | 0.5 |
| 5 | the lent form on `b4r-wire` (after its contract switch) | 0.5-1 |

Total **4-6 sessions**; steps 1-3 are sequential and are the critical path; 4 needs 3; 5 needs 4's assembly and
`b4r-wire`'s `bootstrapCrashContractK` switch. Step 4 alone, without 1-3, cannot be done in the current model.

## (5) Risks

- **Statement changes, no trust change.** Step 3 changes the WAL's Spec files (room premises dropped: weaker
  premises, the same posts) and `walHdl`; ledger entries first. The trust base is unchanged: `NoFileMax` is already
  in the statements; the stall semantics and `EnvTransfer` are untrusted proof devices. No axiom is touched;
  `axiom bootstrap.wp_proof_dist` stays until the restart path is linked.
- **The stall in the program logic** is the novel part: a self-loop step must be admitted by the lifting lemmas (Löb
  on the WP of the same expression) and by `FsStepSat`, without weakening any other fs rule. If `FsSemOk`'s consumers
  are more than the 8 files, step 1 grows.
- **The os `Write` loop on a crossing write**: the room-free rule needs the short write followed by a retry at
  `maxBytes` (which stalls). If the os model returns `io.ErrShortWrite` instead, a covered writer gets an error with
  bytes landed, and the error arms come back (check before step 3).
- **WalTester** (`¬ walCov`) and other `fsExt` clients over `fs_semantics` keep the room-free `¬ walCov` arm; they
  must not be switched to the stall semantics (their statements have no `NoFileMax`).
- **Interaction with `b4r-wire`**: the lent form should be written after the contract switch it waits for
  (`notes/STATUS.md` on that branch: "the switch waits for `bootstrapCrashContractK`'s proof").
- **No existing owner**: no note or session row claims the stall program logic or the room retirement
  (`stuck.md` retired the unit; step 5 of its plan was the law, now superseded by this route).

### Decision on WHR-3's blocker (etcd-grove-03, 2026-12-06): (a), abort on stall
- **The choice:** the finish calls that can stall (`PWriteFinish`, `FtruncateFinish`, `FallocFinish`) are re-proved over `wp_os_stepS`. The caller's invariant or atomic update is opened inside the step: it commits when the call returns a value, and aborts on the stall. The state is unchanged on a stall, so the precondition (`pwTok`/`rsTok`/`cfOwn`) closes the invariant again.
- **What it needs:** a `wp_aunc_step` with an abort case (generalized in place, no twin), and a replacement for the `wp_atomic` uses on `cfInv`. Then the call sites follow.
- **Why not (b):** keeping `EFBIG` in the WAL proofs keeps the room premises, and with them the unprovable 2^43 tail bound, which is the reason for this branch.
- **Soundness (WHR-3, task 0):** the stall exists only in the untrusted `fsSemStall`. The statements stay over the real semantics, transferred by `etcdFsExts_robust_stall` / `etcdNetExts_robust_stall` (`RobustWithAssumption.of_filtered_ex`). Where the stall steps to doesn't matter.

### Approved (Frans, 2026-12-06): k8s/all's `Hprem₁`/`Hprem₂` over `etcdNetExtsStall`
- **The text change:** in `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/all/TopLevelRobustness.lean` (lines 141–147), `letI := etcdNetExtsSemantics;` becomes `letI := etcdNetExtsStall;`, twice. The comments at lines 59 and 141 are updated, and an import of `lib/etcdstart/EnvTransfer` is added.
- **What stays:** the conclusion stays over the real semantics, and nothing else changes.
- **Why:** this is step 2 of the plan. Once the WAL writers drop their room premises (step 3), their specs hold only over the stall semantics.
- **Upamanyu signed off** (coordinator-E, #50 7461262404, 2026-12-06 17:03Z).

### Decision on WHR-10's question (etcd-grove-03, 2026-12-06): `NoFileMax`'s step guarantee as a `WalA` field, beside `cov`
- **The field:** `WalA` gains `satM : Nonempty (FsStepSat (NoFileMax Sio))`, next to `cov : WalFs.walCov Sio`, which every server area already carries.
- **The specs:** the WAL writers' specs take no instance premise of their own. They use `a.satM`, as they use `a.cov`.
- **The producer:** `etcdWalArea` (`lib/etcdstart/WalAreas.lean`) supplies it from `fsStepSat_and_right etcdSQ (NoFileMax allIo)` over `etcdFsSemStall`.
- **Why:** the area is where the semantics' restrictions already live (`cov`, `semOk`, `has`). That keeps the spec texts free of a new typeclass binder, and adds no trust (`NoFileMax` is already in the statements).
- **Not the alternative:** `walCov Sio → Nonempty … ∨ room` per spec would be weaker but awkward.
- **The ledger entry** should say "an area field, not a premise of each spec".

### Decision on WHR-11's question (etcd-grove-03, 2026-12-06): swap each room premise for `Nonempty (FsStepSat (NoFileMax Sio))`
- **The swap:** the layer-0 writer specs have no `WalA` in scope, so they take the guarantee as a premise in place of their room premise, exactly as in WHR-11's table. Where the old premise was guarded by `walCov Sio → …`, keep the guard (`(walCov Sio → Nonempty (FsStepSat (NoFileMax Sio))) →`).
- **Layer 1** passes `a.satM`, as it passes `a.cov`.
- **Why it's acceptable:** it replaces a numeric room bound, which is false for the reopened tail, with a fact of the semantics that every server area carries. These are proved internal specs, not trust, and the posts and every top-level text are unchanged.
- **Before landing:** a nomention scan of the changed spec names (no axiom may mention them), recorded in the ledger entry.

### Decision on WHR-12's question (etcd-grove-03, 2026-12-06): `walHdl`'s covered arm carries the guarantee
- **The change** (`HandleShared.lean`): `walHdl`'s covered arm becomes `⌜Nonempty (FsStepSat (NoFileMax Sio))⌝ ∗ walOpenWFI P Mr w dir i`, in place of `walOpenWFR … walFreshRoom i`.
- **Why:** it's the per-handle fact layer 1 has, so the four layer-1 specs keep their texts. `walOpenWS_alloc`'s caller (step 4) supplies it from `a.satM`.
- **The docstring edits** of the seven layer-0 spec files, describing the new premise: accepted.

### Approved (Frans, 2026-12-06): step 3, which reaches six axioms
- **The approval:** Frans approved step 3 after the non-author review (`notes/axiom-review/wal-hdl-room-step3.md`, same-or-less for all six).
- **The six:** `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`, `etcd_dist.NewPeerHandler_dist.wp_proof`, `etcd_dist.Serve_dist.wp_proof`.
- **Upamanyu signed off** (coordinator-E, #50 7463314344, 2026-12-06 19:21Z).
