# #92 scaffolding: what is proved, what is `sorry`

**Prototype branch `robust-scaffold/2026-12-09`, not for landing** until coordinator-E (and Frans, through 03) have
ruled on its texts: the branch is how the M0 texts are produced (E's "texts before Lean" still holds for `lean`). Plan:
`notes/etcd-robust-plan.md` (issue #92). No module here is reached by a `Link`/`Results`, so no tcb root reaches it. No
`axiom`; every `sorry` is listed below with what it claims and why it is believable.

## Corrections to the plan found while building

- **R1 (n4b, 2026-12-09; adopted by the coordinator):** a component's operation spec takes the caller's update in
  `osAUnc` shape (the token lent at each opening and returned before the step), not the plan §2.3's
  `notCrashed -∗ AU … COMM notCrashed ∗ Q` (which holds the exclusive token across the step and so cannot be opened
  inside an `os` step's `osAUnc`). With that shape two-deep nesting (component invariant inside the caller's) works:
  `walStore_nest` (toy: `logs/h7/n4b/r1-R1.lean`, no `sorry`). Conditions: the component invariant's content timeless
  (or `£`), its namespace disjoint from `walN`/`osN`/`osShN`. `wal.Create`'s and `wal.Discard`'s rename updates
  (`walCreateU`, Discard's AU₁), plain today, are reshaped to `osAUnc` form.
- **The coupling revision adopted** (`/shared/tmp/zeldovich-proving-3/etcd-robust-coupling.md`, coordinator
  2026-12-09): contents are coupled by resources (each component's persistent certificates and lower bounds, kept as
  opaque payloads in its own crash invariant: WAL `walFresh`/`walSaved`/history; data `dataFresh`/`dataBorn`/
  `dbIdxLb`/`snapOk`), and only the pure lifecycle `phaseOk` stays in the member invariant until the birth (the first
  durable `Save`). `imageOk` is derived once at restart (`imageOk_of_certs`). The plan's `couple`/`couple_crash` are
  gone; `osAUnc` is for lifecycle operations only.
- **Risk (a) (n4b): a whole unsynced `Save`, the first included, may survive a crash** (`GooseLang/Ext/AbsDisk/
  Impl.lean:115-119,197-200`; per-byte `GooseLang/Ext/Fs/Impl.lean:184-201`; `WalRecsH.lean:173-182`). So `WalAbs`
  is op-granular (`made md H m`: a crash keeps a prefix `j`, `m ≤ j ≤ |H|`), and a fresh WAL can be **born by the
  crash** (`walAbsCrash_unborn`). Consequence for the design: the birth is not one sync-time transition; the fresh
  WAL's crash law gives `walFresh ∨ born at a prefix`, and the member invariant's not-born arm must be ready to be born
  from the first `Save`'s write on (a pending birth). Reported to the coordinator; **adopted as a design finding**
  (2026-12-09): `WalFresh.pending md` (a first `Save` written, none synced), `phaseOk (.pending _) b := ∃ D, b = .stage D`
  (a backend the image restarts from), `walAbsCrash_pending` (pending crashes to unsaved or born), `walAbsCrash_born`;
  `MemberInv.lean`'s `memberInvR` holds, at a pending birth, the born state's data-side certificates (`bornCerts`).
- **Risk (b) (n2os): no joiners in the dist example (`server.go:119`, `NewCluster: true`), but an initial member can
  receive an image before its first durable `Save`** (the peer handler runs beside the first Ready), and a fresh
  restart leaves the `.snap.db` file unread (`bootstrap.go:251-275,288-306,330-335`). The data component's rep admits
  uncertified `.snap.db` files while fresh. Today's first-start leftovers shape (`dataLeftP`/`snapLeft`,
  `SrvKeep.lean:264`, `BootLeft.lean:85`) allows only `.touch` and `db` in `member/snap`: reported as a finding.
- **Risk (e) (n2os): every image deletion passes the durable index floor** (`snapshotter.go:63-66`; `server.go:2142-
  2164`, `:1123` after `backend.go:71,74`; `purgeFile` spares `.snap.db`), so `snapOk` is stable.
- **Risk (d):** `rnDurK_save_law_holds` (`InvWalCrashSteps.lean:171`) and `walSaveH_law_holds` (`:979`) are proved;
  `kbStep.law`/`kbSync.law` are realized by the proved `srvKB_step`/`srvKB_sync` (`BackendKeep.lean:134,162`).
- **P4 (n2os), decided:** a component invariant's body holds only timeless content; persistent handles (invariants such
  as `cmtInvKc`, `snapDirKeep`, `osSharedInv`) sit in the component's persistent handle beside the invariant, pinned by
  one-shot or saved-pred names where the body refers to them (R1's nesting needs the body timeless).
- **Facade deviations from the plan §2.5** (n4's map of theorem A's proof, `logs/m0/thmA-map.md`; accepted by the
  coordinator for the scaffold, 2026-12-09):
  - **F1: (2) `boot` consumes `proto` with `disk`; (3) `crash` and (5) `restCrash` give both back.** Reason: today the
    keep slot receives raft's durable state and vacancy (and, at a first start, the snapshot map and the storage
    registry) at boot, so a boot from `disk` alone cannot be realized. `proto` stays strictly protocol-level:
    `raftState`, `nodeVacant`, the snapshot map, the registry (ghost or protocol resources); nothing file-level and no
    component ghost name. Anything file-level found riding along with it is a finding, reported, not absorbed.
  - **F2: a fifth law, (5) `restCrash`: a disk at rest crosses a crash** (a crash before (2) ran). Reason: the plan's
    four laws cover no crash before boot; today `hR`'s unbooted arm of the generation slot does, and the slot cannot be
    allocated at time 0 (it needs later credits and `notCrashed`, available only at a program step). SpecPlan's
    `disk_crash` (from `diskIdle`) has the same shape.
  - **F3: one `NewServer` law over `MemberDur`** (R7 resolved): realized as a match of today's two arms (`hNSF`,
    `hNSC`); `code` carries the custody's names (`γph`, `γt`, `kr`, the one-shots) privately.

## `Abs.lean` (pure): no `sorry`

## `Facade.lean` (statements only): no `sorry`; law (1) `first` and (4) `newServer` are n4's (`NewServerFacade.lean`, `ThmA.lean`)

## `MemberInv.lean` (statements only): no `sorry`

`memberInvR`: the member invariant of the coupling revision §4.1 with the pending birth, generic over the components'
exports `CompExports` (realized by `WalStore`/`DataRep`).

## `NewServerFacade.lean`, `ThmA.lean` (n4): no `sorry`

Theorem A restated over the facade, **proved with no `sorry` above it**: `etcdBootCOff_R` (`#print axioms`: theorem
A's trust-boundary set, 106 entries, no `sorryAx`; `logs/m0/thma-axioms.log`). Its hypotheses: for every protocol
registry, bootstrap log, names and member, a realization `I` of `MemberDiskI` with `Laws` (1)-(5), and `hServe` (as
theorem A's). `hF0e`, `hR`, `hNSF`, `hNSC`, `hBK`, `hCrashC`, `wp_MarshalBoot` and the `KeepB`/`KeepBc` binders are gone
from the statement: the realization of (2)/(4) discharges what they did (NewServer's `specCase` rows: `bootContract`,
`srvReqIds`, `memberSliceK`, the lessor's and auth's allocation, `bootMarshal`). `member_crash_boot_R` and
`clusterStartDCC_R` are the restated per-member and cluster compositions; theorem A on `lean` is untouched.

- Law (4) `newServer`: `I.code γm L ds` (with the run's persistent start facts) gives `MainLogger.nsStepC`, the
  NewServer step obligation `member_crash_boot` discharges.
- Facade changes found by the composition: (2) `boot` takes `£ 4` (of the run's 6: one strips the slot's later at the
  NewServer step, one goes into the booted arm); (5) `restCrash` takes `▷ (∃ γm ds, disk ∗ proto)` at the statement's
  context (the generation slot holds `memberGenR` from the start, when no credit is available) and returns `∃ γm ds'`.
- Risk for the realization (not yet tried): today's `memberSliceK` carries component ghost names (store names, `cok`,
  `rev`, the idWait token). Under the rule that `proto` is protocol-level, they must be allocated by (2) or live in
  `disk`/`code`; if they must persist across crashes, they travel in `disk` (a finding if so).

## Data component (n2os, branch `robust-scaffold-data/2026-12-09`): `DataRep`, `DataLent`, `ImageOk`

`DataRep.lean` (the §3.2 exports, the rows, the body, the handles, the store, the crash law's statement),
`DataLent.lean` (the B2 lemma), `ImageOk.lean` (§4.3). None reached by a `Link`/`Results`; no `axiom`. Built on the
VM over `1501b1dde9` (logs/m0/data-b15.log).

**Exports (§3.2, for MemberInv's `CompExports`):** `dataFresh γf q b` (a one-shot over `Option DbFresh`, in halves:
the member invariant's and the body's), `dataBorn γf` (the one-shot discarded at `none`; persistent),
`dbIdxLb γix i` (`monoNatLbOwn`; the body keeps the authority below `cl.idx` of the durable backend), `snapOk γd γix j
:= snapSaved γd j ∨ dbIdxLb γix j`, `dataBornCertsAt γd γix j := snapOk γd γix j` (the first `Save`'s snapshot index
`j` is the WAL side's). `DataAbs` stays internal (`freshTie` ties the lifecycle to it while fresh; `run` is born).

**Route (A), uncertified `.snap.db` while fresh:** the snapshot directory's invariant exists from the first start's
`Mkdir` of `member/snap` on (`dataSnapsB … true`), in every sub-state; the fresh rows claim of `member/snap` only `db`
(`dataSubRowA`, `.only ["db"]`, nothing after the backend's move), and their crash shape `dataLeftHA`/`dataLeftPA`
drops `dataLeftP`'s clauses on the snapshot directory's other names (`dataLeftPA_of_dataLeftP` proved). Received
images carry only the sender's certificate (`cl.imgC`), not the member's floor. Consequence outside the component,
not done here: `bootResLeftD`/`snapLeft` widen the same way, so the interim axiom `bootstrap.wp_proof_dist`'s
precondition widens (a trust change to review; Go: a first start removes and reads no `.snap.db`, and `SaveDBFrom`'s
`os.Link` keeps an existing file; `logs/h7/n2os/riskb-classification.txt`).

**P4 (the lead's decision, 2026-12-09):** `isDataStore c cl g γt := inv dataN (dataRep ∨ crashed ∗ token γt) ∗
dataH c cl g`. The body (`dataBodyAt`) is timeless (`dataBodyAt_timeless`, proved from the row instances, one
`sorry` below). The handles `dataH` = `osSharedInv R` and the registry `inv dataHN (dataHB …)`: three pinned slots
(`pinSlot`: a one-shot half pending, or set at `x` with the handle at `x`), the snapshot directory's invariant pinned at
its token's name (`γps`), the crash-mode open's record at `(i0, D)` with token `g.γo` (`γpr`), the commit invariant at
`(γt, i0)` (`γpk`). The body holds the pins' other halves and the tokens. The registry is opened only to read a set
handle (a later credit), never inside an `osAUnc`-shaped update. Per-generation names in `DataG`.

Sorries:
- `dataDbFirst_timeless`, the `js` case (DataRep): `dbKeepF`'s body is timeless. Believable: ghost variables,
  `metaRes`/`invBytes` (file-extension points-to), `dbStOk`'s `□ ∀ … dbGoodI` and `dbIdle`, all under matches on the
  file state `s` that instance search does not split; the other two cases are proved.
- `dataBody_crash` (DataRep): the body's crash law, a crash outcome `d'` of `d` at rest (`dataIdle`), the lifecycle
  and the floor carried (`dataCarry`). Discharged per sub-state by `dbKeepF_crash` (DbKeep.lean), `bkRecTok_crash`
  (InvNew.lean, the record from `recHandle`), the backend keeps' first phase (BackendKeep.lean, the commit invariant
  from `bkHandle`), `fileHoldsMDurS_crash` (FileDur.lean), `snapDir_crash_law_holds` (from `snapHandle`).
  **Strengthenings to review:** (i) `dbKeepF_crash` concludes `dbLeftK i blank`, which forgets the data; `dataIdle`
  needs the file at `d.db`'s data (believable: `dbIdle` ties an idle state to `durSt m bs` with `boltImage bs D`, and
  `durSt_crashed` makes the crash file `bs`); (ii) the settled form at every `D` (`dbLeftK` gives it only at
  `blank = false`; believable by `bbolt.fileHoldsMDurS_crash`); (iii) the images while fresh: today's
  `snapDir_crash_law_holds` at the component's certificate, unchanged by route (A).
- `dataSnapLent_rebuild` (DataLent, private): B2 from the lent `bootstrapSnapshot`'s post at `sn = none`. Believable:
  `bootSnap.snapDir_carve` (BootSnapCarve.lean:321) gives `fileFree`/`snapFreeAll` and the remainder that
  `bootstrapSnapshot.lean`'s fresh arm turns into `snapDirOwn`; sizing `logs/h7/n2os/carve-sketch.md`.

`ImageOk.lean`: no sorry (`imageOk_of_snapDur`, `imageOk_of_certs`; the latter takes etcdserver's `Assumptions`).

Design points: P1, P2 (adopted in `Abs.lean`), P3 (`blank`/`γc` to the coupling), P4 above; F1-F4 of `ImageOk.lean`'s
header. `freshTie`'s `stage D` is a crash outcome (`dbOut D`): at a pending commit the lifecycle's stage and the crash's
backend may differ, which `phaseOk`'s `preCreate` at `.none` must tolerate (to check with the coupling).
