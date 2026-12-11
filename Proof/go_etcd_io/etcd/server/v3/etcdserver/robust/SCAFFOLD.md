# #92 scaffolding: what is proved, what is `sorry`

**Prototype branch `robust-scaffold/2026-12-09`, not for landing** until coordinator-E (and Frans, through 03) have
ruled on its texts: the branch is how the M0 texts are produced (E's "texts before Lean" still holds for `lean`). Plan:
`notes/etcd-robust-plan.md` (issue #92). No module here is reached by a `Link`/`Results`, so no tcb root reaches it. No
`axiom`; every `sorry` is listed below with what it claims and why it is believable.

## Corrections to the plan found while building

- **Live-install phase gap (H7/n2os, 2026-12-09; coordinator: placed in M2):** the data store has no phase for a
  run-time reopen. `applySnapshot` (live install in `run true`) renames first, opens the new backend, then the old
  backend's `Close` commits (`srvICF`'s `srvRetired` arm). So D12′'s one-`γdb`-per-generation holds for bootstrap
  recovery only, and F11 (ii)'s tied update must not step `d` in the retired arm. Crash cases to cover: after the
  rename before the old `Close`; after it. Plan: `notes/etcd-robust-plan.md`, M2. **Design (finding 10, #92
  7587397882, E's OK 7589517631):** `/shared/tmp/ps2/m6/finding10-design-d4.md`, ledger 2026-12-10 "D12′ per open"; Go
  witnesses `notes/liveinst-test/`. Stage A done (branch `robust-liveinst/2026-12-10`): T2, the payload names per open
  (`DataO`, `dataKB o cl`, pins keyed by the open; `run`'s open is per-open, a restart's opens are the generation's
  `g.o`), and T3, the retired arm (`dataRetired o`/`dataLive o`; the mode's certificate and output `dataICw`/`dataOutw`).
  T1 done (branch `robust-liveinst-t1/2026-12-10`): `DataPh.live j dur m`, the live take and its mark, the crash
  cases, `dataLive_ren`/`_dur`/`_open` (`DataLive.lean`). Left: the callers (M6's apply thread supplies `cl.KBc Ds Ds`
  and carries the boot's `dataTakeFree g x0`; the bound `x0 ≤ σ.commit` is open with M6, #92 7593284628).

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
- **Risk (b) (n2os), settled on `lean` 3cacfd5ce8: evidence for the redesign** (`logs/h7/n2os/riskb-classification.txt`).
  No false axiom or premise. An initial member of the dist example (no joiners: `server.go:119`, `NewCluster: true`)
  cannot receive a `MsgSnap` before its first durable `Save`, but only by causality across machines: a leader sends
  one only once the member's `Next-1` is compacted (`raft.go:637-685`), only the member's own messages lower `Next` or
  unpause its probe (`progress.go:175-181,211,252`; `raft.go:835,1627`), and a non-leader sends only after its Ready's
  `Save` (etcd `raft.go:276,314-341`); the thresholds give no protection (`deploy.go:131-132`: both may be 1). On the
  Lean side the proved first-start crash laws exclude a `.snap.db` by ownership: `srvFirstPend` (`SrvKeep.lean:336`)
  holds member/snap's names until `γi` (`dataSubClaims`, `dataLeftP`), and the receiver writes only through
  `SaveDBFrom`, whose `snapDirInvH` comes from `snapDir_init` (`rafthttp/Net.lean:763`), which consumes them. So
  **`hNSF` is true of Go but unprovable in the keep-slot vocabulary**: today's pre-`γi` ownership of the snapshot
  names conflicts with handing `snapDirInvH` to `Transport.Start` at `NewServer` (the solo first start does,
  `NewServer.lean:1410-1417`). **The data component's rep admits uncertified `.snap.db` files while fresh**, which
  sidesteps it (a fresh restart leaves them unread: `bootstrap.go:251-275,288-306,330-335`).
  - Side observation (unverified): `srvDirRun (gen)` (`MemberDir.lean:186-191`) puts the slot at `.restart true true`
    (`γi` shot) at `NewServer`'s return, but a first start has done no `Save` then and `srvFirstPend` keeps `γi`
    pending until it: `hNSF`'s fresh post looks stale (since hF0e). Retired under #92; check it before anyone proves
    `hNSF`.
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
- **Coordinator's rulings on the M0 packet (2026-12-09; posted to E with the packet, E may revise):**
  - **F4** ((3) returns `∃ γm'`), **F5** ((5) takes `clusterFacts` unlatered), **F6** (laws only under `StartOk`):
    accepted.
  - **R1-slot: option (a).** `MemberDur.image` carries raft's durable state `S` and the snapshot map;
    `proto γm L (.image w) := raftState γ.cl id w.S ∗ nodeVacant ∗ the snapshot map at w ∗ the registry`; disk and proto
    agree through the abstract value. `raftState` leaves `I_slot`'s disk at an image.
  - **R2:** `md`/`snaps` stay in the image; the components fill them, `I_slot` may leave them free.
  - **R3:** (2) `boot` takes a persistent `isPkgInit` premise.
- **Facade changes C3 forces (batched for E; n4b, `robust-scaffold-ns/2026-12-09`):**
  - **F8: `StartOk` gains `BootFacts d boot`** (`NewServerFacade.lean`; `clusterStartDCC_R`'s two tuples
    `⟨Hcok, Hγb, Hbf⟩`). A persistent, protocol-level premise the caller already holds: `clusterStartDCC_R` takes it, and
    A's `BootPremises` gives it at the start's log. Sound: like F6, it only restricts the names the laws are asked at
    to the ones the start returns, and it says nothing about any resource. (4) `newServer` reads it at the law's `boot`:
    the first start's `bootstrap` contract (`bootPremiseDistK_of_firstK`'s log, `hblen`) and the restart's deployment
    facts (`crashLawFacts_dist`).
- **E approved M0 (#84 7554249665)**: F1-F6, P4, R1-slot (a), R2, R3, and theorem A' (`etcdBootCOff_R`) as the
  statement theorem A moves to; next to Frans via 03. Conditions:
  - **C1:** `Facade.lean`'s docstring says why (3)'s unconstrained `∃ γm' ds'` is sound (`proto` holds the member's
    exclusive `raftState` fragment, `init` at `.fresh`, `w.S` at `.image`: a member past `init` cannot come back fresh),
    with a lemma if cheap, and names any cluster guarantee that needs more in `proto`.
  - **C2 (M1/M2 exit criterion):** `walSaved md` ties the image's `w.md`, and `snapOk` ties `w.snaps`; otherwise the
    fields go from `DiskImage`. Until then `I_slot` leaves them free (R2).
    **Resolved (C2, approved 2026-12-09): the fields go.** `DiskImage := {σ, D, S}`; `absOf` passes neither `md` nor
    `d.snaps`. `md` stays in `WalAbs` (`walRep`, `walSaved`): the member id is pinned by the image's files row, the
    cluster id is no protocol fact. `snaps` stays in `DataAbs` (`dataSnapsB`, `dataIdle`): a restart reads the one
    image it opens through `snapOk`/`imageOk_of_certs`; its `GMap w64 backend.Data` against the snapshot map's
    `GMap w64 Unit` is domain inclusion by `snapSaved` fragments (`dataSnapsB`), not a clash. Plan:
    `/shared/tmp/zeldovich-coordinator/nomode-n3/logs/m0/c2-plan.md`.
  - **C3:** `SlotRealize`'s two `sorry`s (`I_slot_boot`, `I_slot_newServer`) are closed before the scaffold lands; then
    `etcdBootCOff_viaSlot` proves theorem A word for word through the facade.
  - Before any landing: the indirect-reach walk for the `wal.Create`/`wal.Discard` reshape (not a grep), the full
    `etc/gates.sh` and `tcb-report --check`.
- **Indirect-reach walk of the `wal.Create`/`wal.Discard` reshape (E's condition; n2os 2026-12-09,
  `logs/m0/tcb-reshape-delta.md`): the reshape moves no axiom.** Full `tcb-report --check` at H7's merge onto the lean
  base (`77f6acaeca`) and at the scaffold (`c052d1d38e`): the same 37 CHANGED axioms and `http.urlHostOk` gone in both
  (H7's E-approved set, `notes/n3/h7-moved-axioms.md`), with identical after-fingerprints; all 315 axioms' deep
  fingerprints equal across the two runs' `tcb.json`. The `bootstrap.wp_proof*` axioms do not reach the reshaped
  definitions (`wp_proof_dist` 5529443738525021954 in both). The reshape changes statements only of the specs
  `wal.Create.spec`/`specSrv`/`wal.Discard.spec` (and `createUs`, `bootstrapNewWAL.spec`, `bootstrapStorage.spec`),
  which no axiom or top-level statement reaches. Re-measuring the 37 against current lean is for the landing packet.
- **F-C1 (ii), approved by E (#84, 2026-12-09):** `NewServer.specCaseComp`, beside `specCase`, as a **transitional
  variant** of `NewServer`'s case spec at the component custody (so theorem A's text, which reaches `specCase`, is
  untouched). Exception to "one canonical spec per function", by E's ruling. **M5 exit criterion: `specCaseComp` is
  retired** (theorem A moves to the component custody and `specCase` is replaced or becomes it). Its exact text goes to
  E with M4's next merge request, before it is proved.
- **`specCaseComp` revised, approved by E (#84, 2026-12-09), merged with proving-2's M4 (`d7ee77528d`, via `227f065310`):**
  it is over `K : CompCustody` (`dir`/`boot`/`run`/`err`/`keeps`), with `specCase_iff_specCaseComp : specCase κ ds ↔
  specCaseComp (CompCustody.ofSrv κ) ds := Iff.rfl` (RestartComp.lean). E counts this as an **in-place generalization of
  `specCase`, not a second spec**, against the one-spec criterion below. The `Iff.rfl` lemma form stays for now:
  `specCase` is NOT redefined as `specCaseComp (ofSrv κ)` yet, because `specCase` is under theorem A, which #92's pause
  freezes. **M5 step:** redefine `specCase` as `specCaseComp (ofSrv κ)` (or retire it), then drop the lemma.
- **M5 exit criterion: one canonical `NewServer` spec** (E, #84, approved by Upamanyu, 2026-12-09). At M5,
  `NewServer.spec` over the components is the only spec, and `specCaseComp` is its case form. Every caller uses it:
  dist, restart(N), auth, leaseN, putgetN, txnlinfaultsN, the k8s starts and `etcdstart`'s `Alloc*`. The 9 forms of
  today (`spec`/`specCase`, `specG`, `specGAt`, `specGAtA`, `specR`, `specRAt`, `specC`, `specG_dist`) are deleted or
  kept only as derived corollaries, and no new form goes in between.
  - **The caller checklist** is `NEWSERVER-CALLERS.md`, beside this file (f2n7, read-only, at `2fca7d3a12`). It has 26
    Lean files (25 without SpecPlan) and the Link list, one box each.
  - restartN, leaseN, putgetN, txnlinfaultsN and the k8s starts reach `NewServer` only through `etcdstart`'s
    `newServerMode`, so porting that file moves them all.
  - **The two composition laws fold into it** (F12 (d), E #84 7578014135, 7578369718): `newServerR.law` (RestartComp)
    and `newServerF.law` (its `.fresh` twin, `I_comp_newServer_fresh`'s hypothesis), both undischarged hypotheses of
    `I_comp_laws`, become cases of the one `NewServer` spec (`specCaseComp` at `compK`), not separate laws. With F12's
    `hNSF` post (#84 7578604630, pending): at `(gen, fresh)` the run's phase is `.first true true true` (`srvRunPh`).
  - **Forms that cannot move as stated:**
    - `specGAtA`, `specGAt`, `specG`, `specG_dist`: their post is the first start's `srvBuiltG ∗ srvBuildGap` at
      `at₀ = 0` with `lease.srvInv`, while `specCase` gives `srvBuiltS` (`at₀` existential) with `srvInvAt`; the
      conversions go one way. `GAtA` stays as the core lemma behind `wp_proof_fresh`. `G`, `GAt` and `G_dist` can go
      once their callers consume `specCase (solo, fresh)`.
    - `specRAt`: its pre takes only `bootstrapAtR`, weaker than `specCase`'s contract, so it is strictly stronger. It
      stays as the core lemma behind `wp_proof_stopped`, made internal.
  - **Movable:** `specR` is a corollary of `specCase (solo, stopped)`. `specC` has no user and can be deleted.
  - **`specCaseComp`** is not a corollary of `NewServer.spec`. Its route is a custody constructor
    (`SrvCustody.comp K`), so that it becomes `specCase (.comp K) ds`.
  - **M5's crux (coordinator, 2026-12-09: not before M5).** Theorem A (`EtcdBootCOff` :91/:98) and `clusterStartDCC`
    (`ClusterStartCC` :134/:139) name `NewServer.arm.law` (that is, `specCase`) at `.gen`. That custody retires, together
    with `hNSF`/`hNSC`, in the M5 step "theorem A moves to A′ over `I_comp`", which E approved in principle at M0. Until
    M5 nobody touches it.
- **M5 item: `compSrvCrash.law` stays a hypothesis of `I_comp_laws`** until `specCaseComp (compK)` is proved (M5/F-C1;
  proving-2's P-C2 rev. 2).
  - Gap 1 (coordinator-approved 2026-12-09): its arm (i) carries `⌜h.toWalA = n.a⌝ ∗ walHdlS n.γhw h` (arm (ii)'s
    shape). `walHdlS` is persistent; the custody moves it from `compK.run` into the slot's durable arm when it writes
    the slot at `newRaftNode` (moved, not duplicated). **Note for proving-2:** its `SW'` write right surrenders
    `walHdlS` there.
- **M5 item: `compSrvBorn.law`** (gap 2, ruled (b) 2026-12-09), beside `compSrvCrash.law`, owned by the slot's owner:
  `compSrvCrash.law` without arm (iii), under the generation's birth mark (placeholder premise `Born L n`, the WAL
  helper's `walBornG n`). Its docstring gives the discharge argument (born before the run: arm (ii) written first;
  born in the run: `Save` only after `newRaftNode`). Not yet a hypothesis of `I_comp_crash` (its premise's name is
  pending).
- **M5 item: `dataBootR.law`'s `RP.Dc` carries `dataTakeFree g`** (gap (L), H7-restcrash, approved by the H7 lead
  2026-12-09: the law's text unchanged). `dataBoot_born` hands the generation's one-shot take token to code in its post;
  the M5 discharge of `dataBootR.law` must put it in its `Dc` instance (not drop it), since the revival's take
  (`dataRevTake`/`dataSnapTake`) spends it to mark the take (`dataTakeMark`).
- **M5/first-start item: the first generation's take token** ((β′), H7-restcrash 2026-12-09, accepted by the H7 lead).
  The born arms' floor (`dataFloorT`) holds the body's half of `γtk` at `(none, x0)` with `x ≤ x0`. A restart's
  `dataBoot_born` allocates it at the carry's floor; the first generation's `DataG` comes from the first boot
  (`dataBootF`/`bootFirstS`, abstract), so its `γtk` must be allocated at `(none, 0)` (both halves) and the body's half
  put in at the `moved → run` birth; code's half is then unused (a first start takes no snapshot).
  **Birth proved (H7-birth 2026-12-09, ledger "#92 H7-birth", coordinator-approved):** the pre-birth arms (`first`,
  `opened`, `moved`) hold the token whole at `(none, 0)` inside their floor conjunct (`dataFloorA c x ∗ dataTakeFree g 0
  ∗ dataTakeFree g 0`; a pre-birth crash drops it). `DataBirth.lean`: `dataBody_moved_run` (the body step: `dataFresh`
  halves to `dataBorn`, `dataFloorA_T` at `x = x0 = 0`, code's half out), `dataStore_viewStepU`, `dataStore_birth`
  (the store step at `E ⊇ dataN`, out `dataBorn ∗ ∃ γo, dataRunC … ∗ dataTakeFree g 0`), `dataTakeFirst_alloc`. The
  birth point is the member's at the first synced non-blank `Save` (F12's proposal to E, #92 7562627096; the
  member-level step that opens `memberInvR` at `.pending md`, fires `walFresh_birth` and `dataStore_birth`, is
  unwritten). **Done (#92 item 4, 2026-12-10): `dataBootF`** (the `.first` allocator, `I_comp_boot_fresh`'s) allocates the
  first generation's `γtk` at `(none, 0)`, both halves (`dataTakeFirst_alloc`), into the `.first` body; the unwritten
  steps `first → opened → moved` carry it unchanged (the first open's glue, `btfOpenGlue`, does; dataB's `dataFirstOpenGlue` was deleted by C6). Non-vacuity of the new arm
  conjunct: `dataTakeFirst_alloc`. Not in theorem A's, `clusterStartDCC`'s, `member_crash_boot_R`'s TCB nor in the
  etcd `TopLevelRobustness` statement cones.
- **M5 item: the recover case's take marks the token** ((β′), H7-restcrash 2026-12-09, the H7 lead). `bootRestartS.recover`
  receives the WAL snapshot's file already held (`snapHeld … Ds R'` in its pre): the member-level take that produces it
  must be the data store's `dataSnapTake` (DataRestartOpen), spending code's `dataTakeFree g x0` and marking the take
  (`dataTakeMark g j`), so that the store's removal counter, not a member-side one, records the removal.
- **M5/Bt-REV follow-up (deferred by the H7 lead 2026-12-09): narrow gap (L) to the window.** Raise the floor to `j` at
  the durable rename (`dataRen_done`, `ren j → run`, with `idx Ds = j` and the take's mark; a `dataFloorT_raise` in
  DataRep's floorG), and split `dataFloorT_crash`'s marked case on `j ≤ x`, so that `gapL_revLost` is used only for a
  crash between the take and the rename. Needs the mark threaded to `dataRen_done` (the torn path's `dataRevTake`; the
  recover case's upstream take, the M5 item above).
- **M5 item: the first `Save` establishes phaseOk's pending `D ≠ ∅`.** n2os's 2′, pending only. This is the
  server-side proof's obligation, from mvcc.New's and NewAuthStore's `ForceCommit` before raft.go:276, beside
  `compKBRows.law`. The other producer is `I_comp_first`'s boot path.
- **M5 known blocker: finding 9's second half, "not born × slot arm (i)"** (coordinator-E #84 7582834083; it blocks
  M5's code proof). Go reaches the state: a first start's `newRaftNode` (`bootstrap.go:647`) runs before raft's first
  `Save` (`raft.go:276`), so `newRaftNode`'s slot write, (iii′) → (i), cannot be proved while the member invariant
  keeps `raftState init`.
  - **(a) done** (branch `robust-s0-f9a/2026-12-10`; E #84 7583100036, 7584437000): the lendable `unborn`.
    `compX C id c g γrl`'s not-born arm holds `raftState init ∨ ghostVar γrl ½ true`; `CompRN` has the receipt's name
    `γrl`, allocated whole and `false` by both boots (`I_comp_boot_fresh`, `I_comp_boot_image_X`) and taken by
    `compSWAlloc.law`/`memBootFK.law` (arm (iii)) and `memBootR.law` (arm (ii)). Slot arms (ii), (iii), (iii′) hold
    `ghostVar n.γrl 1 false` (fix 1: it refutes a lent invariant at arm (ii) too); arm (i), in `compSrvCrash.law` and
    `compSrvBorn.law`, ends with `walBornG n.γbn ∨ ghostVar n.γrl ½ true`. `I_comp_crash`'s "not born × arm (i) at the
    half receipt, invariant lent" is the named law `compCrashLent.law` (hypothesis `hCL`, threaded to `CompPKLaws`),
    at every not-born phase, `.pending` included (fix 2), with an `∃ ds'` output. `compCrashCreated.law` and
    `compCrash_unbornF` take arm (iii′)'s/(iii)'s whole receipt (`compX_unborn_unlent`).
  - (b) done (`raftState_init_of_fresh`, RaftInitFresh.lean): the lemma `compCrashLent.law`'s discharge uses.
  - **What remains (M5):** the `newRaftNode` slot write itself ((iii′) → (i), (ii) → (i)): take `raftState init` from
    `compX.unborn` into `rnDurK_alloc_fresh`, set the receipt `true`, one half to the invariant, one to arm (i). And
    `srvDurKeep_unborn` (it still refutes "unlent × arm (i)", unreachable by the receipt) retires with it.
- **F10, approved by the coordinator and ratified by E (#84, 2026-12-09): (3) crash's pre gives `£ crashCredits` = 5,
  was `£ 1`.**
  - The demand is 5, the born case's: `dataBody_crash` 3, `rnDurK_crash.law` 1, and opening `memberInvR` 1. `k` is
    defined once, as `Facade.crashCredits`.
  - The adequacy's crash step gives £1 (`CrashBootWpGT`). Theorem A′'s proof deposits the rest in the generation
    slot's booted arm (`memberGenSlotR`: `£ crashCredits ∗ token γb ∗ keep`) at the `NewServer` step.
  - The deposit comes from the deployment literal's **proved** supply: `wp_deploymentLit_lc10` (`DeploymentLit.lean`)
    gives £10 for **every** `d`, from pure steps of the literal's fixed structure, not of its slices.
    `wp_deploymentLit_lc` (£6) is now its corollary.
  - The split is 1 (strips `memberGen`'s later) + 4 (2) `boot` + 5 the slot. The guard `crashCredits_supply :
    5 + crashCredits = 10 := rfl` fails if the demand changes without the supply following.
  - At the crash, the slot's £5 is 1 (strips the slot's later) + 4. With the handler's £1 that makes `£ crashCredits`
    for (3).
  - `I_slot_crash` drops the 4 extra.
  - (5) restCrash is unchanged.
  - Axioms unchanged: `etcdBootCOff_R` 107, `etcdBootOnly_R` 27, `etcdBootCOff_viaSlot` 107 + C3's `sorryAx`.
  - Theorem A's statement is untouched. The edits are in `DeploymentLit` (a new lemma), `Facade`, `NewServerFacade`,
    `ThmA`, `BootOnlyRobust` and `SlotRealize`.
- **Decision (d), approved by the coordinator (2026-12-09):** an image's rows are not in `memberInvR`'s born arm. The
  plan's `memberInv.imageFacts` had the same flaw. The rows are persistent, but they are about the crash's outcome
  (`D′`, `σ′`, `S′`) and the crashed generation's names (`ρo`, `γm`), not the birth's. They come per resource:
  - `compRestI` splits (`compRestI_split`, `CompRealize.lean`) into `compRestD` (the data rows) and `wal.crashImageR`;
  - the data rows ride the data store's client payload: `compKBRows.law P` (`CompLaws.lean`) is
    `P.cl.KBc Dl Dc ⊢ □ ∃ γm, compRestD C id γm Dc`, used at the `KBc D D` that `dataCarry` keeps across the crash (D1);
  - the S/σ row is `rnDurK_crash.law`'s post, through (c);
  - `memberInvR` is unchanged.

  `I_comp_crash` is assembled from D1 and (c) once both land.
  **M5 exit criterion: `compKBRows.law` is discharged.** That is the running server's obligation: it keeps `KBc`'s image
  facts true at each backend commit, as `srvKBF` in `srvKeepInv` does today. It is owned by whoever instantiates
  `CompP.cl`.
  **M5 exit criterion (T6 premise, coordinator-E #84 7583160309, text 7583283154): `compKBRowsPre.law` is discharged**
  (`CompLaws.lean`, beside `compKBRows.law`; a hypothesis of `I_comp_crash`/`I_comp_laws`, passed to
  `compCrashPreRaft.law`): while the slot is at arm (ii) (`compArmII`, before `newRaftNode`), the payload's committed
  data are an image's rows `compRestD`. Go: in that window the backend commits only `CreateMetaBucket`, a defrag,
  `RecoverSnapshotBackend`'s swapped-in db and the consistent index with `SetRaftTerm`; no apply runs (so finding 10,
  which makes `compKBRows.law` false, does not arise). Owner M5 (the boot's keep).
  **M5 exit criterion (gap 3, coordinator-approved 2026-12-09): `compWalA_crash.law` is discharged** (a hypothesis of
  `I_comp_crash`/`I_comp_laws`; at `compPK` both `compWalA_crash.law` and `compWalA_first.law` are theorems,
  `compWalA_crash_holds`, `compWalA_first_holds`, S0b accepted #84 7587499186): the area `a` at the crash's new WAL names `W'` on the same roots is the member's area at
  the next generation. Owned by whoever instantiates `CompP`.
  **M5 exit criterion (the H7 lead, 2026-12-09): `hRB : receiptBound etcdDistGF ≤ 2 ^ 62`** (a pure hypothesis of
  `I_comp_crash`/`I_comp_laws`, for `memberWal_crashBoot`'s receipt bound): discharged by A′'s caller from
  `Hrb : receiptBound ≤ etcdSteps` (`ThmA.lean:348`). Not on the facade.
  **G1-G5 (`compGeo`, the H7 lead's approval 2026-12-09)**: the member's geometry (data directory not the WAL root, the
  WAL root a root, `r/wal`, the data directory clean and absolute, the snapshot files' paths fit), a pure conjunct of
  `compDiskF`, `compDiskI`, `compKeep` and `compKeepX`, for `compCrash_tree`. Passed through by `I_comp_boot_image_X`
  (proved) and `I_comp_boot_fresh` (noted), kept by `I_comp_crash` and `I_comp_restCrash`; **discharged at `I_comp_first`**
  from the slot's facts (`hrne`, `hrR`, `hdir`'s `InArea`, `hsd`'s `cleanAbsPath`, `hfit`), via `memberDistFacts` and
  `configRepr`.
  **M5 exit criterion (D1b, 2026-12-09; D7: `dbLive`): the pending phase's `dbLive D` is established.** `phaseOk C
  (.pending md) b` is now `∃ D, b = .stage D ∧ dbLive D` (Abs.lean; D1b had `D ≠ ∅`). Producers: the first `Save`'s write (`unsaved → pending`,
  `raft.go:276`), from `mvcc.New`'s committed buckets (`NewStore`'s `ForceCommit`, `mvcc/kvstore.go:119-125`, and
  `NewAuthStore`'s, `auth/store.go:1007`, both before `Start`, `server.go:367-531`): a server-side obligation, as
  `compKBRows.law`; and I_comp_first's boot path. Only "WAL unsaved, backend `∅`" is real (`CreateMetaBucket` is
  batched, `bootstrap.go:319`, `batch_tx.go:328-359`), so `unsaved` keeps any stage. Ledger "#92 M4-B data rep D1-D6", D1b.
- **Decision (c), approved by the coordinator (2026-12-09): the WAL's history is lent to its client** (coupling note
  §3.1; this supersedes "walRep alone owns walHistH"). During a run the WAL store's born arm holds the pure facts,
  `walSyncedLb` and a lent marker, while raft's `rnDurInvK` (unchanged, so theorem A's cone is untouched) owns
  `walHistH`.
  - A crash gets the history back through `rnDurK_crash.law`'s callback. `w′` is recomputed from its prefix `Hc`, with
    `walAbsCrash w w′` a lemma in `WalBornCrash.lean` (n4, after n4b's closed-arm commit).
  - n4's check: nothing reads the store's `H` during a run beyond `walFresh`/`walSaved`.
  - The flip also removes a double spend at a restart. `walStoreR_handle` folded `walHandleStepK.law`'s `walHistH`
    into the born arm, while theorem A's restart chain routes the same resource to the server's `.handle` row
    (`InvCrashImage.lean:873`, `srvWalRow_filesHandle`). Under the flip, `walStoreR_handle` returns it to its caller.
  - **Done (walarm step 2, 2026-12-09).** `walRep h`'s born arm is `walLentAt h md m ∨ closed`. The lent arm,
    `walLentAt`, is the lent marker: `walSyncedLb … m` and `h.md = md ∧ ∃ id cid, md = walMetaEnc id cid`, with no
    `walHistH` and no claim on the current history. `WalStore`'s docstring states finding A: while the history is lent,
    the store's `w` keeps the value it had when it lent it. `walRep_crash` hands a lent arm back, with the crash view
    and the next generation's tokens, as its second disjunct; `walRepR_born_crash` (`WalBornCrash.lean`) crashes it.
    `walStoreR_handle` now returns `walHistH h (walRestartHist o.Hs) true` in its post, as does `walOpenPost`
    (`WalRestartBootOps`), and builds the lent arm. `rnDurInvK` and theorem A's cone are unchanged: the WAL store
    modules' importers are the robust prototype modules only (`etc/importers.py`).
  - **Step 3 (walarm, 2026-12-09): both crash lemmas proved, no `sorry`** (`WalBornCrash.lean`).
    - `walRepR_born_crash h W' md m E`: from `walRep_crash`'s lent residue (`walCrashWal h.W W' ∗ walLentAt h md m ∗
      walUnlockedTok W' ∗ osCallPerm ½`), the callback `rnDurK_crash.law` takes, at
      `Φ Hc _ := walBornC h W' md m Hc` (`walRepC {h.toWalA with W := W'} (walAbsOfHist md Hc |Hc|) ∗ ⌜m ≤ |Hc|⌝`). The
      prefix is kept at least `max n m` (raft's mark and the store's). Non-vacuity: `walRepR_born_rnDurK` feeds it to
      `rnDurK_crash.law` and gets `walBornC … Hc ∗ ⌜walRead Hc = some σ⌝ ∨ rnTakenK`.
    - `walRepR_closed_crash a W' iw Hs dr ic w`: `walCrashWal a.W W' ∗ walClosedK a iw Hs dr ic w ∗ walUnlockedTok W' ∗
      osCallPerm ½ ⊢ ∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC {a with W := W'} w'`. Its crash view has no source in the keep
      today: the closed arm holds no `walCrashTok`, and nothing holds `walInv a.W`. That is the (A) ruling, next.
  - **Ruling (A), WAL side (walarm, 2026-12-09)**: `walClosedK` holds the area's exclusive `walCrashTok a.W`; the
    persistent `walAreaInv a` (`walInv a.W ∗ osSharedInv a.R`, `WalRestart.lean`) is beside the store, not in it (the
    store's content is timeless). `walStoreR_alloc`/`walClosedC_split` take the token beside `walClosedC`;
    `walStoreR_handle` takes `walAreaInv a` and moves the token into the run's `srvWalKeep h` in its post
    (`srvWalKeep_of_area`; the open arm `walRep h` holds no token). `walRepR_closed_crashA` (`WalBornCrash.lean`) crashes the
    closed arm with `walInv_crash` itself: no crash view as premise; `walRepR_closed_crash` (view as premise) stays, over
    the shared core `walClosed_crash_core`.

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

**`hServe` (2026-12-10, hServe lead; coordinator-E #92 7587361108, 7587499593):** theorem A's `hServe` is
`Serve_dist.specCanonOffNone`, `Serve_dist.specCanon`'s instance at auth off, lease mode `.none` and no workload, with
`grpcRepliesFit` and `leasePeersOk` premised (theorem A passes `Henv.repliesFit`/`Henv.leasePeers`). It is proved over
`Serve_dist.kvNR.law` (`Serve_dist.specCanonOffNone_of_kvNR`, `dist/ServeDistOffLinked.lean`); `kvNR.law` is the hServe
lead's H4 (G1-G4 texts approved, edits after `lease-s4lease` lands). `specCanon` premises `leasePeersOk` (false of Go
without it): **it, not today's `Serve_dist.spec`, is what (b)'s axiom swap targets** (`notes/p2-serve.md` §8).

- Law (4) `newServer`: `I.code γm L ds` (with the run's persistent start facts) gives `MainLogger.nsStepC`, the
  NewServer step obligation `member_crash_boot` discharges.
- Facade changes found by the composition: (2) `boot` takes `£ 4` (of the run's 6: one strips the slot's later at the
  NewServer step, one goes into the booted arm); (5) `restCrash` takes `▷ (∃ γm ds, disk ∗ proto)` at the statement's
  context (the generation slot holds `memberGenR` from the start, when no credit is available) and returns `∃ γm ds'`.
- Risk for the realization (not yet tried): today's `memberSliceK` carries component ghost names (store names, `cok`,
  `rev`, the idWait token). Under the rule that `proto` is protocol-level, they must be allocated by (2) or live in
  `disk`/`code`; if they must persist across crashes, they travel in `disk` (a finding if so).

## SCAFFOLD-wal (n4b, branch `robust-scaffold-wal/2026-12-09`): the WAL component, M1's first pieces

**No `sorry`, no `axiom`** in what this section lists; nothing here is reached by a `Link`/`Results` beyond the reshaped
specs' existing proofs (which stay proved).

- **R1 correction applied (ledger 2026-12-09, "#92 R1 correction").** `Proof/os/SharedAuX.lean` (new): `osAUncX`, `osAUnc`
  with a binder chosen at the opening (an `AU`'s `∃∃`): `osAUncX_unfold`, `osAUncX_coiter`, `osAUncX_mask_weaken`,
  `au_osAUncX`/`au_osAUncX2`/`au_osAUncXPre2` (a plain `AU` is one), `osAUncX_au` (with the token, a plain `AU` whose
  commit returns it). Reshaped to it, with their proofs:
  - `wal.Discard.spec`'s `AU₁` (pre and `RemoveAll`'s error arm): `discAU₁` (`DiscardR.lean`) opens it at the
    rename's opening with the lent token; `walInv_discardU` (`DiscardSteps.lean`, U') peeks at it with the token its
    own `walInv_open` returns (it used to abort a plain `AU` inside `walInv_step`).
  - `wal.Create.spec`: `walCreateX` (the rename's update over `(i, o)`) and `walCreateU … U` (its accessor, the abort
    giving `U` back, so the error arms still return `U` as given). `walCreate_osAUnc` (`CreateAu.lean`) now opens the
    client's update at the rename's opening (it opened it at the commit, after the token was returned); its abort and
    the no-effect commit close it to `U`.
  - `wal.Create.specSrv`'s inline `AU` → `walCreateX`; `wal.createUs` the same; its two producers convert their plain
    `AU`s by `walCreateX_of_au` (`createUs_plain`, `bootFirstK_createUs`).
- **Nesting, generic and n-deep.**
  - `walStore_nest` (`robust/WalStore.lean`): the store `inv Nc ((∃ w, ghostVar γw ½ w ∗ Rep w) ∨ crashed ∗ tok)` around
    a client's `osAUncX` over its abstract view (`wa`/`wb`) gives the `os` step's `osAUncX`, from a step of `Rep`. Proved.
  - Three deep (risk (c)): `osAUnc_layer` (one crash-guarded invariant around an `osAUnc` gives an `osAUnc`; applying it
    n times is the n-deep lemma), `osAUnc_three`, `ghost_layerStep` (a ghost-variable layer's step from its
    representation's). Proved, toy outside the tree (`logs/h7/n4b/r1-3deep-R1three.lean`, axioms: propext,
    Classical.choice, Quot.sound). Condition as R1: each body timeless.
- **The representation** `walRep h : WalAbs → IProp` over the handle `h`'s pieces, timeless (`walRep_timeless`):
  `none` ↦ `walNoSaveF0I h false` (no WAL, or one with nothing saved, named or not: before `Create`'s success, after
  `Discard`'s rename); `made md [] m` ↦ `walNoSaveF0I h true` at `some d` (closed) or `walNoSaveF1 h true` (open);
  `made md H m`, `H ≠ []` ↦ `walHistH h Hs true ∗ walSyncedLb … m` with `walHistAbs Hs H` (one abstract entry per
  operation, `H[j-1] = walRead (Hs.take j)`). `walHistAbs_crash`: the prefix `walHistH_crash` keeps (`m ≤ j ≤ |Hs|`) is
  `walAbsCrash`'s `made md (H.take j) j`, its history the prefix's. **(Superseded by the closed-arm commit, walarm
  2026-12-09, below: `walHistAbs`/`walHistOk` are gone.)**
- **The closed-arm commit (walarm, 2026-12-09; n4b's agreed design, finding B).** `walRep h`'s born arm
  `.made md (c :: H) m` is `open ∨ closed`:
  - open: `walHistH h Hs true ∗ walSyncedLb … m`, `c :: H = walReadsOf Hs` (finding B, replaces `walHistAbs`), and
    `walOkFrom m Hs` (`WalStore.lean`: the crash facts, read/commit-le/mono/idx, of the prefixes from the mark on,
    replacing `walHistOk`'s every prefix: raft guarantees no more, `CrashReadsHold`);
  - closed: `walFilesK h.toWalA id cid i σ Hs false` (at incarnation `i`: named, `walSyncedLb … i |Hs|`, `cut = pur = 0`,
    the files' facts with `walRead Hs = some σ`), `m = |Hs|`, `c :: H = walReadsOf Hs`. No lock token or call
    permission: the crash law takes the next generation's.
  - `walRepC`'s saved arm: `walFilesK a id cid i σ Hs false ∗ walFilesH a`, `m = |Hs|`, `c :: H = walReadsOf Hs`.
  - `walRepC_closed` (`WalRestart.lean`, proved): `walRepC a (made md (c::H) m) ⊢ walClosedC a …`; the law
    `walRepC_closed.law` is gone. `walClosedC`/`walClosedK` now carry `walSyncedLb … |Hs|` (the third gap, so the
    closed arm's crash needs no premise) and finding B's `c :: H = walReadsOf …` in place of `walHistAbs`/`walHistOk`.
  - `walRep_crash`'s closed case: the whole history survives (`walFilesK_crash` at the mark `|Hs|`), `w' = w`. Its open
    case now goes through `walHistH_crashK` (`WalStoreCrash.lean`: `walHistH_crash` at `walFilesK`, incarnation `0`,
    synced to the prefix), so the next generation is `walRepC`'s strengthened arm.
  - `walHistOk` was not kept in the closed forms (the lead's design had it): after the lent crash (step 3) the callback
    of `rnDurK_crash.law` gives the facts of the kept prefix only, not of its prefixes, so a `walRepC` demanding
    `walHistOk` could not be built there.
- **Masks:** `walStoreN` inside `WalFs.walAuMask` (disjoint from `osN`, `osShN`, `walN`), and disjoint from `walLentN`.
- **The lifecycle as exported** (coupling note §3.1): `walFresh γw q k` (halves of a `dghostVar` over `WalPhase`) and the
  persistent `walSaved γw md`; `walFresh_saved` (born refutes fresh), `walFresh_agree`, `walFresh_update` (Create,
  Discard), `walFresh_birth` (the halves persisted to `walSaved`), `walFresh_alloc`. The history resources are the
  existing `walHistH`/`walSyncedLb`/`walSnapRec`.

- **The store's crash law, proved** (`robust/WalStoreCrash.lean`, `walRep_crash`): from the crash view, `walRep h w` and
  the new generation's lock token and call permission's half, `∃ w', ⌜walAbsCrash w w'⌝ ∗ walRepC a' w'` at the next
  generation's area (`walRepC`: the closed forms, `walFilesC` for a saved WAL). A fresh WAL stays fresh; a pending birth
  (`made md (c :: H) 0`) is born or not by the crash; a saved WAL keeps a prefix at least its synced one. Built over
  `walAbsent_crash_keep`, `walDiskAt_crash_clean_keep0`/`_clean_named_keep`, `walHistH_crash_blank_clean`,
  `walHistH_crash`. `walRep`'s saved arm now also carries a server's metadata and the history's per-prefix commit facts
  (`walHistOk`, what `walHistH_crash`'s callback needs), its `made md []` arm `m = 0`.
- **The n-deep layer in the tree:** `osAUncX_layer` (`SharedAuX.lean`), the toy's `osAUnc_layer` with binders, proved.
- **The WAL tester's `Create` client** (`WalTester/.../wal/Boot.lean`, `create_fresh`) gives `walCreateU`'s accessor.
- **Top-level reach (checked 2026-12-09):** the reshaped texts are in the statements of `wal.Create.spec`,
  `wal.Discard.spec`, `wal.Create.specSrv`, and through `wal.createUs` of `bootstrapNewWAL.spec` and
  `bootstrapStorage.spec`; no top-level statement (theorem A's, `clusterStartDCC`'s, any `TopLevelRobustness`) names
  them: those take `bootstrap.specCrashContract`/`bootstrap.firstK.law`, whose statements do not. `specSrv` is an open
  premise (`h_wal_Create_Srv`) of the server Link's `links_pending` theorems (`wp_bootstrap*`), as before the reshape.

Not done (next): the lifecycle operations' component specs over `walFresh` (`osAUncX_layer` with the store as the
layer). Open design point: layer 1 fixes the incarnation outside the update (`wal.Discard.spec`'s `ic`; `Create`'s
`i` is in its `∃∃`), while `walRep`'s incarnation is existential, so the component must either export the incarnation
(a persistent or fractional fragment) or `wal.Discard.spec`'s `AU₁` bind `ic` in its `∃∃` (a second layer-1 change).
`walRep`'s `none` arm across `Discard` of a WAL with saves (today's `walNoSaveD` admits only `Discard` of a WAL with
nothing saved, which is all bootstrap does).

Design findings: (a) above (born by crash; adopted); `Create`'s client update used to be opened only at the commit,
after the rename's opening had returned the token, so R1's correction also moved where it is opened.

## Item 6: `SlotRealize.lean` (n4, n4b): today's slot realizes the facade; no `sorry` ((2) `boot` real2, (4) `newServer` ns)

`I_slot C cfg id KeepB KeepBc : MemberDiskI` from today's pieces:
- `disk`: `.fresh` = `memberFirstL` less proto's rows (`slotDiskF`); `.image w` = `memberRestart` less proto's rows, at
  the image's records `w.σ`, data `w.D` and raft state `w.S` (`slotDiskI`: the restart's facts and `srvCrashImageAt`'s
  other rows, `slotImgRest` at `w.S`);
- `proto`: `.fresh` = `raftState RaftState.init`, `nodeVacant`, the (empty) snapshot map, the (empty) registry at `γm`;
  `.image w` = `raftState w.S`, `nodeVacant` and the registry at `γm` (R1-slot ruling (a), real2; the snapshot map at an
  image stays in the disk: R1-slot's remaining half below);
- `keep`: the generation slot's booted arm (cluster's facts, `memberSlotIds`, `srvKeepInv` at a fresh registry, its
  crash token);
- `code`: `specCase`'s rows at the generation's custody (`srvMemberDir (.gen …) … dsd`, `srvRaftLogInv`, `srvReqIds`,
  `kvMember`, `slotDirOf C.ctxs ds dsd`, `memberNmOk`, `srvModeOk`, and (C3, n4b) `ρ.rd.raft = ⟨{C.γ with reg := r}, [],
  0⟩`, `ρ.rd.kv.au = false`). Realization-side, not facade. (4) reads all three additions: `slotDirOf`'s fresh case
  pins the contexts to the cluster's (`bootstrap`'s first-start contract is at `distCtxs d`); raft's names feed
  `cfgOk_intro`; auth off feeds `cfgOk` and the post (`srvModeOk` gives it only at `.crashed`). (2) gives them per arm:
  `memberBoot`'s and `memberRestartBoot`'s pure conjuncts (`hraft`, `au`) and the first start's `nodeBoot` at
  `C.ctxs`. `I_slot_newServer` also takes A's own `Hd`, `Hcls`, `Henv` (from `Hp`), `Hfips` and `hb`, threaded through
  `I_slot_laws`.

Proved (no `sorry`, axioms `propext`/`choice`/`Quot.sound` only, over their hypotheses):
- the splits, both ways: `memberFirstL_slot`/`slot_memberFirstL`, `srvCrashImageAt_slot`/`slot_srvCrashImageAt`,
  `memberRestart_slot`/`slot_memberRestart`, so `memberGen ⊣⊢ clusterFacts ∗ ∃ γm ds, disk ∗ proto`
  (`memberGen_slot`, `slot_memberGen`);
- (1) `I_slot_first` from `memberFirst_of_share.law`;
- (3) `I_slot_crash` from `memberKeepS_of_srvKeepInv` and A's `hcrash` (`memberGen_crash.law` at `memberKeepS`);
- (5) `I_slot_restCrash` from the same `hcrash` at `memberKeepS`'s pre-boot arm.
- (2) `I_slot_boot` (real2, C3, 2026-12-09; axioms `propext`/`choice`/`Quot.sound`): `slot_boot` at member `i`, by the
  abstract state's case, today's `member_crash_boot` NewServer step up to the slot's closing, with P3's boot inlined per
  arm (`memberBoot_of_sliceK` / `memberRestartFacts_alloc`: `memberGen_boot.law`'s post is an unindexed disjunction,
  and `code`'s `slotDirOf` needs the arm), then `srvKeepFirst_alloc` / `srvCrashImage_splitK` + `srvKeepRestart_alloc`,
  `idKeyFact_pfxOk`, the one-shots; the masks at `⊤ \ memberRobustN` through the components' namespaces
  (`walN_sub_robustMask`, `idClusterN_sub_robustMask`), so F9 (`memberRobustN := memberGenN`, approved) was not
  needed. The marshalling from `wp_MarshalBoot` and `BootFacts`' wire facts (F8's `StartOk`); `hboot` (P3's boot law)
  dropped from `I_slot_boot`, `I_slot_laws` and the bridge (ns).
- (4) `I_slot_newServer` (ns, C3, 2026-12-09, n4b): by `code`'s directory state (`slotDirOf`: `.fresh` at `C.ctxs`, or
  `.crashed w`), `slotNS_fresh` / `slotNS_crashed` (`SlotNewServer.lean`, linking: it uses `MemberCrashBoot`'s
  `lessorSlot_allocH`, `crashLawFacts_dist`): today's `member_crash_boot` NewServer step past the slot's closing,
  transplanted onto `code`'s rows (`srvMemberDir (.gen …)`, `srvRaftLogInv`, `srvReqIds`, `kvMember` go to the arm
  law's precondition as they are): `lessorSlot_allocH`, `auth.namesFresh_alloc`, `hBK` (`bootPremiseDistK_of_firstK`,
  at `code`'s key `kr`) / `hCrashC` (`crashLawFacts_dist`; `srvModeOk` from `code`), `hNSF`/`hNSC`, the post into
  `memberBuiltLK true`.
The bridge `etcdBootCOff_viaSlot`: theorem A's statement word for word (unchanged), proved by `etcdBootCOff_R` at
`I_slot` and `I_slot_laws` over A's own hypotheses (`hcrash` from `hF0e`/`hR` as A builds it;
`memberFirst_of_share_law_holds`, `wp_MarshalBootConfChange`; `hNSF`/`hNSC`/`hBK`/`hCrashC`; `Hd`, `Hcls`, `Hfips`,
`hb`, `Hp`'s `EtcdEnv`). AXIOMS_LINE

Facade changes this needed (all in `Facade.lean`/`NewServerFacade.lean`/`ThmA.lean`; ThmA still sorry-free):
- **(3) `crash` returns `∃ γm' ds'`** (was: the same `γm`). Today's boot takes a fresh registry each generation and the
  crash law (`memberGen`'s `memberRestart`, `∃ r`) does not relate the next image's registry to it.
- **(5) `restCrash` takes the cluster's facts unlatered** (`(C : MemberCl)`, premise `etcdstart.clusterFacts …`):
  today's crash law takes them outside the later (`memberKeepS`'s pre-boot arm), they are not timeless, and the handler
  has one credit, which the crash law needs.
- **The laws are asked only at the start's names** (`MemberDiskI.StartOk c d boot`: `memberClOk` and the bootstrap log
  and rule; `clusterStartDCC_R`/`etcdBootCOff_R`'s `hLaws` take it): today's boot and NewServer use them, and they hold
  only of the names `clusterStartDC` returns.

Findings:
- **R1 (proto at an image cannot hold raft's durable state).** In `srvCrashImageAt` raft's `raftState γ.cl id S` and the
  WAL's `wal.crashImageR γ.cl S σ` share `S`, and `S` is not a function of the disk (`StorageHoldsHF S σ` leaves
  `S.commit ≥ σ.commit` and `S`'s entries below `σ.base` free). Disk and proto meet only at `(γm, ds)`, and `DiskImage`
  has no raft state, so the split is lossy unless (a) `MemberDur.image` carries `S` (or its hard state), or (b) `γm` names
  an agreement on `S` (half in each). `I_slot` keeps `raftState` in the disk at an image (the plan's proto list says it
  should be in proto). Same for the snapshot map at an image: it is inside `snapDirKeep` (a file-level invariant).
- **R2 (the abstract image is not read off today's image).** `I_slot`'s disk at `.image w` is tied to `w.σ`, `w.D`; the
  WAL metadata `w.md` and received images `w.snaps` appear nowhere in `srvCrashImageAt` (`memberGen_slot` picks `[]`/`∅`).
- **R1-slot, done (real2).** `DiskImage` (`Abs.lean`) gained `S : RaftState`; `absOf` takes it as an argument (no
  component determines it; `absOf_fresh_of_noSave` for every `S`). `proto (.image w)` holds `raftState … w.S`,
  `slotImgRest` is taken at `w.S`, `memberRestart_slot` picks `w.S` from `srvCrashImageAt`'s `∃ S`.
  **Remaining half (the snapshot map at an image): not moved, STOP per the ruling's limit.** Its authority
  `ghostMapAuth γd 1 E` (`E : GMap w64 Unit`, the type `slotProtoF`'s empty map has) is inside `snapDirBody`, inside
  `snapDirInvK`'s invariant, which `snapDirKeep` (`rafthttp/Net.lean`, `@[no_expose]` bodies) owns, and A reaches all
  three. Moving it to proto would take: `snapDirBody` holding half the authority (`ghostMapAuth γd ½ E`), the other half
  outside the invariant (in the keep while running, in `srvCrashImageAt`'s snapshot row at rest), the receiver's
  insert opening both (agreement then update), and `srvCrashImageAt`'s row carrying `E` so that `w.snaps`'s type would
  be the map's `GMap w64 Unit` (today it is `GMap w64 backend.Data`: C2 decides whether it stays).
- **F7 (real2, post-approval, for E to ratify):** (2) `boot.law I C id` takes two more persistent premises,
  `etcdstart.clusterFacts C…` and `nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl`: today's boot consumes `memberGen`
  (the cluster's facts) and the keep holds `memberClusterFacts` and `memberSlotIds` (the boot fact), which an image's
  disk does not hold (nor can: `memberRestart` lacks them). `member_crash_boot_R` passes the slot's `memberGenR` facts
  and `memberDistFacts`' `nodeBootG`; `Laws.boot` is asked at `memberClD c d bl`, `memberIdD d i`.
- **R3, done (real2).** (2) `boot.law` takes `isPkgInit proto` (persistent, first premise); `member_crash_boot_R` gets it
  by `iPkgInit` at the NewServer step. Was:
- **R3 ((2) has no package-initialization premise).** Today's boot (`memberGen_boot.law`) takes `bootMarshal`, which
  needs `isPkgInit proto` (`bootMarshal_of_spec`); the generation has it at the NewServer step, but `boot.law` cannot
  name it. Fix: a persistent premise of `boot.law` (as `newServer.law`'s start facts), or the first start's
  marshalling moved into (4).
- **R4 (`memberSliceK`'s component names need not persist).** Today's first-start crash laws (F0, F0e, FTP:
  `newServerNames_alloc`, `idIncarnation_alloc`) allocate fresh store names `γs`, `cok`, `rev`, a fresh incarnation key
  (claims entry, key fact, wait token) for the next generation. So (2) can allocate them at boot, and disk at `.fresh`
  could shrink to the file-level leftovers (`wal.bootResLeftD0`), the prefix's `idPfxTok ∨ idPfxInv` and `nodeBootG`.
  `I_slot` keeps them in disk to match today's laws. T3's one-shots (`γc`, `γi`), the open's token `γo`, the file
  one-shot `γbk`, the rows' `γw`/`γdr` and the keep slot's `γph`/`γt` are allocated by (2) today
  (`srvKeepFirst_alloc`) and end with the generation. What does persist across crashes, all in disk: the image's
  writer's request names `ρo` (its KV names `ρo.rd.kv`, the ids' names: the image's KV invariant is stated at them), the
  snapshot directory's names, the WAL and backend files. **Nothing file-level or component-named has to sit in proto.**

Today's lemmas that become component internals (below the facade, behind (2)-(5)):
- H7 (`bootstrap.firstK.law`, the first start's crash-mode contract): `E/BootFirstK{Open,Parts,Rm,Wal}`, `SrvKeep*`
  (`SrvKeepFlip(E)`, `SrvKeepBlankOn`, `SrvKeepCreateEnd`, `SrvKeepDbOff`), `DataHalves`, `DataLeftCrash`, `DbKeep`,
  `BootWalK`, `FirstContractK`, `CrashContractK`, `WalAreaLeftParts`, `BootLeft(S)`, `KeepSlotRows`; and the slot's
  allocation `MemberSlotAlloc` (`srvKeepFirst_alloc`, `srvKeepRestart_alloc`, `srvCrashImage_splitK`,
  `wal_bootResLeftD_splitK`, `dataLeft0_splitK`, `snapLeft_*`, `touchLeft_touchP`): inside (2)/(4).
- hF0e (B4-F, `n = false`, backend open): `MemberFirstF0e` (`memberFirstCrashF0e_law_holds`, `memberBackendF0.law`,
  `dbStep_true`), `MemberBackendF0I` (`srvKBF_tie_dbLeft`, `srvKBF_openLeftLaw`, `keepBF_crash_left`,
  `memberBackendF0_law_*`), `MemberFirstF0` (`memberFirstCrashF0_law_holds`), `MemberFirstFT`
  (`memberFirstCrashFTP_law_holds`, `rnDurK_crash_fresh`, `walRow_fresh_crash`), `MemberKeepSlot`'s
  `memberFirstCrash{F,F0,FTP}.law`, `memberFirstCrash_firstT_law_holds`, `memberFirstCrash_split`, `MemberWalBoot`
  (`memberWal_crash*`, `memberData_crashLeft*`, `memberAreas_crashLeft*`): inside (3).
- B4-R (`memberFirstCrashR.law`, unproved) and the restart side of the crash law: `CrashImageK*`, `KBStep`, `RecPreK`,
  `TreeSplitK`, `BackendImage`, `BackendKeep` (`srvKB*`, `memberBackend_law_KeepB/Bc`), `SrvRowsFromImage`,
  `MemberCrash` (`memberDur_crash`, `memberWal_crash`, `osSpineDur*`, `osPathDur*`), `MemberBoot`'s
  `memberKeepR_crash_law_holds`/`memberGen(S)_crash_law_holds`, `MemberKeepSlot`'s `memberKeepS_of_srvKeepAt`,
  `memberKeepRK_of_firstT`: inside (3)/(5).
- Above the facade and replaced by `ThmA.lean`: `memberGen`, `memberGenSlot`, `memberKeepS_of_genSlot`,
  `member_crash_boot`, `clusterStartDCC`.

## I_comp (n2os, branch `robust-scaffold-icomp/2026-12-09`): `CompRealize.lean`, the facade over the components; 7 `sorry`s

**Update 2026-12-09 (H7: SlotDefs, P-C1, CompLaws; 5 `sorry`s).**
- `slotProto{F,I,}`, `slotDirOf` and the two robust-mask inclusions moved to the defs module `SlotDefs.lean`.
  `SlotRealize`, `RestartLaws`, `CompRealize` and `CompImgPieces` import it, and `compProto`/`compDirOf` are gone. This
  fixed the tier violation `RestartLaws -> SlotRealize`.
- P-C1 (coordinator-approved): `compKeep`/`compCode`'s WAL binder `(h : WalH)` became `(a : WalA) (γk γhw : GName)`,
  the store's representation `walRepR a γk γhw` (closed or open), and `P.walA L a`.
- `RestartComp.lean`'s `RestartP.Rw` takes the generation `L`. `walRepR` lives at the generation's heap, so an
  `L`-less `Rw` cannot be instantiated with it.
- The laws moved out of `CompRealize.lean` to `CompLaws.lean`, after `RestartComp`.
  - `I_comp_boot_image` and `I_comp_newServer_image` are `RestartComp`'s `_X` lemmas at
    `compRP Wc Dc := ⟨walRepR at L, Wc, Dc⟩`, and `compKeepX`/`compCodeX` are definitionally `compKeep`/`compCode` there.
  - `I_comp_laws Wc Dc … hW hD hM hNS` takes the four named restart laws (`walBootR`, `dataBootR`, `memBootR`,
    `newServerR`).
  - The `sorry`s left are `boot_fresh`, `crash`, `restCrash` and `newServer_fresh`.
- **Design decision (c), coordinator-approved: the WAL's history is lent to its client.** This supersedes "walRep
  alone owns walHistH". During a run the WAL store's born arm does not own `walHistH`: it keeps the pure facts,
  `walSyncedLb` and a lent marker, and raft's `rnDurInvK` (unchanged; theorem A's cone untouched) owns it. A crash gets
  it back through `rnDurK_crash.law`'s callback; `w′` is recomputed from its prefix `Hc`, and `walAbsCrash w w′` is a
  lemma (`WalBornCrash.lean`, n4, with n4b's born-arm change). This is the coupling note's §3.1.
- (d) `imageFacts` in `memberInvR`'s born arm: H7. D1-D6 (M4-B): n2os.
- **Decision (c), continued (n4, 2026-12-09; findings A and B coordinator-approved).** The lent history's pure part is
  `WalReads.lean`. `walReadsOf Hs` is the abstract history, one entry per op: what each prefix reads. `walAbsOfHist md Hs n`
  is the recomputed state. `walAbsOfHist_crash` is the crash step.
  - (A) While the history is lent, the store's `w` stays at its birth value. A crash's `w′` is recomputed from the
    history raft lends to `rnDurK_crash.law`'s callback. `walAbsCrash` holds against `walAbsOfHist md Hs n`, not against
    the store's `w` (correction to condition 3). The facade's crash leaves `ds′` free; the disk needs only `absOf w′`.
  - (B) `walRepC`'s saved arm and n4b's closed disjunct state `c :: H = walReadsOf Hs ∧ walRead Hs = some σ`, not
    `walHistAbs`. Raft guarantees reads only of prefixes at or above the synced mark (`CrashReadsHold`).
- **I_comp_crash's additions (n4, branch `robust-scaffold-crash/2026-12-09`, lead-approved):**
  - **`CompP.srvK L N γs`** is the run's keep slot, with its token at `n.γs` in `keep`. Raft's durability (`srvDurKeep`)
    and the WAL area's keep (`srvWalKeep`: `walInv` is allocated at `wal.Open`, inside `NewServer`) are allocated after
    (2) fixed `keep`, so `keep` holds them through this slot, as `I_slot`'s `srvKeepInv` does. Its crash law is
    `compSrvCrash.law` (`CompLaws.lean`), with three arms:
    - durable: `srvDurKeep ∗ srvWalKeep`;
    - before `newRaftNode`: `raftState S ∗ nodeCrashTok`;
    - unborn, raft never started: `nodeCrashTok`.

    The bare `nodeCrashTok` left `keep` for the slot's arms. In the non-durable arms the WAL store is closed or fresh,
    so its crash (`walRepR_closed_crash`) must not need `walInv`.
  - **`compWalLife γwf w`** wraps the WAL store's representation in `keep`/`code` (`walRepR … w ∗ compWalLife N.γwf w`):
    the store's half of `walFresh` at `w.fresh?`, or `walSaved` once born. n4b's fresh-side ops (Create, the first
    `Save`'s write, its sync) move it in the same store update.
  - **`compX.unborn`** gains the fresh snapshot map (`ghostMapAuth γd 1 ∅` at `C.γ.snapLoc id`), so `memberInvR`'s
    not-born arm holds it. A crash of a member not born gives `slotProtoF`'s map back from there.
  - **Credits.** The crash spends 5 (`dataBody_crash` 3, opening `memberInvR` 1, `rnDurK_crash.law` 1): the facade's
    `crash.law` pre gives `£ crashCredits` (F10).
  - **A birth by the crash.** A pending birth can crash into a birth: Go writes the first `Save`, does not sync it,
    crashes, and the restart reads WAL and backend as an image. Then the data crashes fresh while the WAL is born.
    `compDiskI` is unchanged. Instead the data side converts, under `dataBirthCrash.law` (n2os's to discharge): a
    PLACEHOLDER, not provable as stated, for two reasons.
    - The fresh carry has no `KBc`; D1b adds it.
    - A durably empty backend is reachable after the first `Save`: the meta bucket's commit is batched. n2os's option
      (A) is a `placed` stage of `DbFresh`.
  - **`I_comp_crash`'s hypotheses** (and `I_comp_laws`'): `compSrvCrash.law`, `compKBRows.law`, `rnDurK_crash.law`,
    `dataBirthCrash.law`.
- **P-C2 rev. 2 (proving-2's CompRN alignment, coordinator-approved; applied with the crash additions by n4).**
  - `CompRN` (now with `γs`) moved to `CompRealize.lean`.
  - `CompP.dirC` takes `n : CompRN`, and `compKeep`/`compCode`/`compKeepX`/`compCodeX` bind `n`.
  - `compPK` takes `srvK` (an explicit parameter until the custody supplies it).
  - Changes to proving-2's laws, **applied by n4** (proving-2 rebases onto them):
    - `walBootR.law` takes the member's lifecycle name `γwf`, the birth's `md` and `walSaved γwf md`. It returns the
      store with the `compWalLife` wrapper and code's restart phase `o`.
    - `memBootR.law` takes the stores' names `n`. It allocates the slot's name `γs` and returns
      `P.srvK L N γs ∗ token γs` in place of `nodeCrashTok`, and `P.dirC` at `{ n with γs }`.
  - **`γwf` is life-long** (`CompN.γwf`): its `walSaved γwf md` survives every later generation, so it never carries a
    per-run fact; that is why the per-generation birth mark exists: `CompRN.γbn`, allocated at every boot, with
    `walUnbornG γbn` (exclusive) in `compWalLife`'s not-born arm `compWalLifeU` and `walBornG γbn` (persistent) in its
    born arm; `walBornG_unborn`/`compWalLifeU_born` refute the pair. Minted only by `walStoreR_alloc` (image path) and
    `walFresh_birth` (which spends `walUnbornG`). `walBootR.law`'s post binds `γbn` (H7-walarm, 2026-12-09).
    (W1 rev., H7-d11 2026-12-09) `walBootR.law` and `dataBootR.law` also take the removal window's token name `γwt`
    (an input: `I_comp_boot_image_X` allocates it and drops the token), the store's payload at `compWalLife … γwt`,
    and `dataBootR.law`'s post gains `g.γwt = γwt`.
  - **`btfRmRows.law`, code's removal rows** (H7-d11, 2026-12-09; (P), the claim split (a)'s code half; ledger
    2026-12-09): named hypothesis of `dataRemoveF_holds` (`BtFDataDefs.lean`), on `S.Fx0 = btfFx0 R0` (code's rows `R0`
    at code's row state `x`) and `S.Fx = btfFx R`: `R0` gives exactly `removeBackendDurably.spec`'s pre (invariants,
    `member/snap`'s path and call permission, code's ½ of the `db` claim at the row's `(J, h)`) and, from the call's
    return with `db` gone, `R` at `{d with db := none}`. Non-vacuity: `btfRmRows_lit` at the literal rows `btfR0lit`/
    `btfRlit`. Producer of `R0`: hSS (`bootFirstG.snap.law`, the snapshot step, which makes `member/snap` and splits its
    `db` claim ½ body / ½ code) and `dataBootF` (a crash that left it). The open's real `R`: **witness with hSS** (its
    open rows are not defined yet). `btfFx`'s code side is `dataCodeFo` (no `dataJsTouchOnly`, (iii)). The literal `btfRlit` is
    `(∃ x, btfR0lit dc x d) ∨ removed rows`, witnessing this law and `btfKeep.law`.
    (H7-data2 2026-12-09; ledger "`btfRmRows.law` gains the spec's pure premises") the RHS also gives the spec's pure
    premises, `Fs.DirFits dc.dd` and `db` in the claim's `cur` nothing or a file (hSS owes both); `btfR0lit` with them.
    **Consumer proved**: `dataRemoveF_holds` (`dataRemoveF.law` at `Pm = memberInvX`, `Fx0 = btfFx0 R0`, `Fx = btfFx
    R`, over this law, `walUnsavedLensF.law`, `removeBackendDurably.spec` and `Fs.FsNoErr`; `dataRemoveF_holds_nf`: the
    last from `backend.FsNoErrAll`, `bootFirstS_holds'`'s `hnf`). Steps: the unlink's `osAUnc` over both stores
    (`dataRmAU`, lending the window: `dataFirst_rmLend`), the close at the sync's commit bound (`dataCloseRm`,
    `dataFirst_closeRm`, `dataFirstLife_closeAll`), `db` absent: the close at the bound `0` (`dataJsTouchOnly`).
  - **`btfKeep.law`, code's rows with no removal** (H7-d11, 2026-12-09; ledger 2026-12-09): named hypothesis of
    `hNoWal_none` (`BtFDataDefs.lean`): `R0 dc x d ⊢ R dc d`. Non-vacuity: `btfKeep_lit` at `btfR0lit`/`btfRlit`.
    Producer of `R0`: hSS (and `dataBootF`); the open's real `R`: **witness with hSS**.
  - (H7-data2 2026-12-09, H7's ruling) `btfRmRows.law` and `btfKeep.law` stay named laws: **owed by the author of the
    data side's snapshot step and open rows** (`bootFirstG.snap.law` has no instance; `S.Fsn`, `S.Fd` and the open's
    `R` under `hBEx`/`hPre`/`hOpen`/`hPath`/`hIc` are undefined). The wiring is `bootFirstS_holds_btf` (BtFDataDefs):
    `bootFirstS_holds` with `hRm := dataRemoveF_holds_nf`, taking these laws, `walUnsavedLensF.law` and
    `removeBackendDurably.spec` in `hRm`'s place.
  - ~~`hNoWalNamed.pending`~~ (H7-d11, 2026-12-09; GONE, H7-data2 2026-12-09): `hNoWal_none` is restated at
    `hNoWal`'s current text (`w'` either of `Exist`'s states, `ic.2 = 0`, the tie's WAL arm the store's named mark
    `∃ i, walNamedMark γnm i`) and refutes that arm with `walCheckedF_noMark` (`WalFreshOps.lean`, its `Timeless`
    binders on `Q`/`tok` dropped: the body is split under the later). No open hypothesis left on `hNoWal_none` but
    `btfKeep.law`.
  - **walRepR's fresh arm and `walBootF`** (H7-walarm, 2026-12-09, `WalRestart.lean`): a third arm `walFreshK a γk γhw w`
    (`w.fresh? = some k`, the WAL at rest `walRepC a w`, the store's half of the handle's one-shot unshot, the pins'
    name `γk` owned whole). Refuted by code's restart witness (`walFreshK_pins`, its γk half) and by a chosen handle
    (`walFreshK_shot`); its crash is `walRepC`'s at rest (`walFreshK_rest`). `walBootF a Q tok E w k hk : walRepC a w ∗
    Q w ⊢ |={E}=> ∃ γw γk γhw, walStore walStoreN γw (walRepR a γk γhw ∗ Q) tok ∗ ghostVar γw ½ w ∗ walHdlP γhw` (a
    theorem). Witness: the first start's boot (`compDiskF`'s `walRepC a w` at a fresh `w`, the first helper's
    `I_comp_boot_fresh`).
  - **The fresh arm's crash token and phases; `wal.Create`'s store step** (H7-walarm, 2026-12-09; P-C6 point 1 and H7's
    rulings (a)-(c) on the Create design; `WalRestart.lean`, `WalCreateOps.lean`). `walFreshK` holds the area's
    `walCrashTok a.W` (lent at `Create`'s end to `srvWalKeep h`; `walFreshK_rest` returns it at rest; `walBootF` takes it)
    and one of two phases matching code's witness `walRWF γw γk γhw w p` (pinned at 605e0dca0a): **unpinned** (`p = none`:
    `walRepC a w`, `γk` whole) or **pinned** (`p = some (i, b, ic)`: `γk` ½ + ¼ at `(i, [], b, ic)`, code's ¼, and
    `walFreshPin a i b ic w`: checked `b = true` at `none`, the directory at `i` with `wal.ExistFalseOk`; renamed
    `b = false` at `made md [] 0`, `walDurFresh md` at `i`, clean). Code's ¼ is its `ExistFalseOk` evidence (option (2)).
    `walFreshK_pins` keeps its statement (a restart half against `γk` whole or ¾). `walRep`'s `made md [] 0` case gains
    the lent arm `walLentAt h md 0` (ruling (a)): **the history is lent from `Create` on** (B3's `walHistH h [] true` is
    code's), so `walRep_crash`/`compCrash_walOpen`'s lent disjunct is `∃ H, w = made md H m` (was `c :: H`;
    `walRepR_born_crash` covers `[]`). Theorems: `walBootFC` (a checked first start), `walStoreF_rename` (the store
    serves `walCreateX … ExistFalseOk`, `Q1 i := walRWF … (made md [] 0) (some (i, false, (id, cid)))`), and
    `walStoreF_createEnd` (the end `AU` at `Q2 h := walCreatedF γw γhw h md`: `walHdlS γhw h`, `γw` ½, `srvWalKeep h`,
    B3 at `Hs = []`, `m0 = 0`). Witness: the first start's `bootstrapNewWAL` (the first helper's
    `I_comp_newServer_fresh`); the later fresh generations' checked phase is the follow-up (the fresh arm's
    `Exist`/`Unsaved`/`Discard` probes).
  - **(P) walPendG** (H7-walarm, 2026-12-09): the generation's pending mark at `CompRN.γpn` (fresh at every boot):
    `walNoPendG γpn` (exclusive) until the first `Save`'s write, `walPendG γpn` (persistent) after; minted ONLY by
    `walFresh_pend` (the lifecycle to `.pending`), kept by the birth (it coexists with `walBornG`). `compWalLifeU` holds
    `compPendK γpn k`; `walPendG_noPend`, `compWalLifeU_pend` refute the pair; `compWalLife_mark` reads
    `walBornG γbn ∨ walPendG γpn` off a pending or born store, `compSrvBorn.law`'s premise.
  - **(B3, P-C5) The lent history's custody** (H7-walarm, 2026-12-09): `compSrvCrash.law`/`compSrvBorn.law`'s arm (ii)
    with the WAL open carries `∃ Hs m0, walHistH h Hs true ∗ walSyncedLb h.dir h.γ.inc m0 ∗ ⌜walOkFrom m0 Hs⌝` (the pure
    tie: a crash keeps a prefix at least the synced mark, and the born arm rebuilds from its read facts). Producers:
    `bootRestartG.lens_storeR`'s `walRestartPostH` (`Hs := walRestartHist o.Hs`, `m0 := |o.Hs|`) and the fresh
    `wal.Create` path. At `newRaftNode` the transition (ii) → (i) moves it into `rnDurInvK` (inside `srvDurKeep`), never
    into both; proving-2's write right `SW'` surrenders it there.
  - **(B4) Arm (ii)'s raft state is the closed WAL's** (H7-walarm, 2026-12-09): arm (ii) carries
    `⌜∀ σ0, walRead n.o.Hs = some σ0 → StorageHoldsHF S σ0⌝` (no new `CompRN` field), under the discharge's named
    premises `ForceNewCluster' = false` and backend-not-ahead; the Go citations are in `compSrvCrash.law`'s docstring.
  - Ruling (A), **applied by H7-walarm** (2026-12-09; proving-2 rebases onto it):
    - `walBootR.law`'s pre also takes `walCrashTok a.W` and `walAreaInv a`; its post gains `walAreaInv a`.
      The proof passes the token to `walStoreR_alloc`, which keeps it in the closed arm `walClosedK`.
    - `compDiskI` holds `walCrashTok a.W ∗ walAreaInv a`; `compDiskF` holds `walAreaInv a` (no token: the closed arm
      is `False` at a fresh `w`).
    - `compKeep`/`compCode`/`compKeepX`/`compCodeX` hold `walAreaInv n.a` beside the WAL store; `compCrash_open`'s post
      exports it, for `walRepR_closed_crashA`.
    - The sources: `walInv_crash`'s `walCrashTok W'` (storage/wal/Crash.lean:301-318), `memberWal_crashBoot`
      (MemberWalBoot.lean:43) and its `walBootCrash` (line 81), whose `walAreaOk` contains `walAreaInv`.

`I_comp C cfg id P : MemberDiskI` (`Proof/github_com/.../dist/crash/robust/CompRealize.lean`, defs tier: it does not import
the linking `SlotRealize`, whose `slotProto`/`slotDirOf` it copies as `compProto`/`compDirOf`). Over the WAL store
(`walRepC` at rest, `walStore` over `walRep` running), the data store (`dataIdle`/`dataCarry` at rest, `isDataStore`
running) and `memberInvR` (at `compX`). Theorem A' and the facade are unchanged: `I_comp` is a new realization.

- **Definitions** (no `sorry`):
  - `disk`, by case: `compDiskF` (`.fresh`: `absOf … = .fresh`; the member's and the WAL's halves of `walFresh`; the
    member's `dataFresh` half; a `phaseOk` phase, no pending birth at rest; `compRestF` = `slotDiskF` less
    `wal.bootResLeftD0`) and `compDiskI` (`.image ws`: `absOf ws.S … = .image ws`; `walSaved`, `dataBorn`;
    `compRestI` = `slotImgRest` less `srvFilesCH`, `walDanglingValid` and the snapshot directory's rows).
  - `proto`: `compProto` = `slotProto`.
  - `keep`: `compKeep`: the cluster's facts, `isDataStore` and `walStore` with their crash tokens, `memberInvR` with its
    token, and `nodeCrashTok`.
  - `code`: `compCode`: `slotCode`'s shape, with the custody row a parameter `P.dirC`.
- **Parameters** (`CompP`): `cl : DataCl` (the client's payload and certificates), `walA` (the member's WAL area at a
  generation), `dirC` (the data directory's custody over the stores, which `NewServer` takes: a new `SrvCustody` mode,
  M3/M4). The instantiation of these parameters is M3's.
- **Provisional (to settle when the laws are proved):**
  - `compX.bornCerts` is `∃ j, dataBornCertsAt c.γd c.γix j`. The WAL side is to supply the `j` the first `Save`'s
    records name (n4b, with n2os).
  - ~~`walDanglingValid` left `compRestI`~~ (n4b, route (c), E OK #84 7618625159): `compDiskI`'s WAL at rest is
    `walRepCD a (walDanglingValid C.γ.cl (C.γ.snapLoc id)) w`, the row at the saved arm's history; minted at B-i by
    `compCrash_born` (rnDurK's row), kept by the rest crash, passed by `walBootR.law` (`Pd o.Hs`) and `memBootR.law`
    to `compK`'s `.crashed` dir. The B-ii carrier (`compArmII`) is open (`notes/hsc-laws.md`).
  - `keep` and `code` each name their stores by `∃`. M3 ties them with a pin at `γm` if (4) needs `keep`'s stores.
  - The components' cross-generation names (`CompN`: `DataN`, the WAL's lifecycle name) are `∃` in `disk`, `keep`
    and `code`. The crash law (3) returns them through `disk`.
- **`sorry`s and owners:**
  | lemma | arm | owner |
  |---|---|---|
  | `I_comp_first` | `.fresh` (the start) | **proved** (H7-first, `CompFirst.lean`'s `I_comp_first_X`, over `compWalA_first.law`) |
  | `I_comp_boot_fresh` | (2) `.fresh` | **proved** (#92 item 4, etcd-grove-d4, 2026-12-10, `CompLaws.lean`): `compLeft_split`, `compCodeRows_first`, `compWalStore_first`, `dataBootF_rows`, `compMemberInv_first`, `memBootFK.law`, over two new hypotheses of `I_comp_boot`/`I_comp_laws`: `hPC : compPreCreate.law P` (gap 3) and `hnn : mvcc.api.names_nonempty.law` (code's environment's mvcc names, as `slot_boot`'s; witness `mvccApi_names_nonempty_law_holds`). One named open case under it, below |
  | ↳ `dataBootF_snapLeft` (DataBootF) | gap 4, **proved** (#92 7575931056; design 7577528196, approved 7577585910; etcd-grove-d4, 2026-12-10, branch `robust-snaplend-r2/2026-12-10`) | `dataIdleFresh`'s arm 3 at the boot (`member/snap` left by a crash: `compLeft_split`'s spine disjunct; arms 1-2 refuted by the spine's claim on `member`, `dataSpine_excl`). The store at `.first`'s second disjunct `dataFirstLeft` (DataRep: the arm's rows as the idle has them, images unset, `γdr` whole), code's side `dataCodeF`'s spine arm `dataCodeFS`; its crash `dataBody_crash_firstLeft` over `dataIdleFresh_crash3` (moved into DataCrash). Every `.first` step refutes `dataFirstLeft` at code's `γdr` half (`dataFirstLeft_rowC`): no step from it yet, rows below. A spec/proof gap, not an etcd bug (#92 7575986650; what `member/snap` can hold before the birth: `nonissues/etcd-snapdir-prebirth-leftovers.md`) |
  | `I_comp_boot_image` | (2) `.image w` | proving-2 (`RestartLaws.lean`) |
  | `I_comp_crash` | (3) | **wired** (H7-restcrash, 2026-12-09, `CompLaws.lean`; unbuilt at 9e6dca678c): `compCrash_open`, the mark (`compWalLife_mark`) and `compCrash_life`; born at slot arm (i) by `compCrash_born`; not born at arm (iii) with the store fresh by `compCrash_unbornF` (`CompCrashUnborn.lean`); the other not-born cases refuted (arms (i)/(ii) by `srvDurKeep_unborn`/`raftState_excl` against `compX.unborn`, the closed store by `walClosedK_unborn`, the open store by `walHdl_PS` with arm (iii)'s `walHdlP`, gap (a)). No `sorry` left (hKBnone (C′), 2026-12-10: `hKBnone` and `compCrash_unbornF`'s `hUnsCarry` proved; `hTornWin` proved, #92 tornwin, `compTornWinRow_crash`; M′ retired `hgap`; F12 T6, 2026-12-10: `hUnsNamed` and `hB2` gone, see their rows) |
  | ~~↳ `hgap`~~ | gap (L) | **retired** (#92 d4 M′ C3, ledger "#92 d4 M′ C2/C3", change 5): the crash revives the take's index (`snapCrash.snapDir_crashRaw_at`'s kit, `DataCrash.dataFloor_crashK`, `dataRen_pairCrash`), so `dataBodyCrashAt` takes no `gapL_revLost`; the `have hgap … sorry` and the def are deleted (and the premise dropped from F12 T6's `compCrashPreRaft.law` and S0's `compCrashCreated.law` at the merge of d4-integ into robust-s0) |
  | ↳ ~~`hB2`~~ | B-ii | (F12 T6, 2026-12-10, #84 7579284874) **the named law `compCrashPreRaft.law`** (CompLaws), a new hypothesis of `I_comp_crash`/`I_comp_laws`: a born WAL at slot arm (ii), with arm (ii)'s new key (c) (the WAL's crash image at the arm's history); row in the open obligations below |
  | ↳ ~~`hUnsNamed`~~ | gap 4(b), point 5 / F12 (E) | (F12 T6, F2, 2026-12-10, #84 7579284874) **proved**: the member invariant's unsaved WAL's tie (`unsavedTie`, MemberInv) with the generation's backend-removed flag (`walRmNot`/`walRmShot`, WalRestart; shot by `dataCloseRm`, taken by `wal.Discard`'s pre and the store's pins), passed to `compCrash_unbornF`: the boot's named mark with the flag unshot leaves a named row (`walFreshK_row_named`), whose crash keeps the WAL unsaved (`compUnbornRowN_crash`); `Create`'s end refuted (`walFreshK_hdlS`); otherwise the tie's `phaseOk C .none b`. (d4's `hUns` premise of `compCrash_unbornF`, the same statement, is replaced by this tie at the merge; `hUnsCarry` below is unchanged) |
  | ↳ ~~`hKBnone`~~ | gap 2 of `I_comp_boot_fresh` (d4, #92 7575710053); E 7578014135; design `/shared/tmp/ps2/s0/kbnone-design.md` (C′), E #84 7590866513, 7591413896, 7591553803 | (hKBnone (C′), 2026-12-10) **proved, the parked `sorry` have removed**: the data client is a family over a lineage name (`DataClF`, `.at N.γkb`; `KBalloc` at the first start, `KBreset` at the backend's removal and `wal.Discard`), and the member invariant's tie carries its witness (`phaseTie`: `.none` ↦ `KBnone`; `.unsaved` ↦ named mark ∗ `KBshot`, created ∗ `KBshot`, or `phaseOk .none` ∗ `KBnone`), at rest in `walRepCF`'s arms (`walKBU`) and through the crash rows (`compRowKB`). `compCrashLent.law`/`compCrashCreated.law` dropped their wands (E #84 7590316133). Witness at `compPK`: `kbRunClF` (KBnoneWitness.lean) |
  | ↳ ~~`hUnsCarry`~~ (inside `compCrash_unbornF`, CompCrashUnborn) | gap 2 (b) | (hKBnone (C′), 2026-12-10) **proved, the `sorry` removed** (subsumes the planned `hUnsKB`): at an unsaved WAL the crash loses, the tie is in its third disjunct (`phaseOk .none b` ∗ `KBnone`), the row carries the witness (`compRowKB`'s unshot form), and the carry's guard is read with it (`dataCarry_normTie` over `dataKBLeft_preNone`, which returns it to the WAL at rest); `hUC` is gone from `compCrash_unbornTail`. (Go witness: `TestBootFreshMetaOnlyBackend`, `examples/premisefix/bootfresh_meta`, run by the premisefix gate.) |
  | ↳ `hTornWin` | **proved** (#92 tornwin, 2026-12-10, ledger "#92 tornwin", coordinator-E #92 7581036089) | `Discard`'s window on a torn WAL (`walFreshK_row`'s second disjunct, `walNoneU` with `dirDurable`) across the crash to `compRowOut` at `.none`: `compTornWinRow_crash` (`CompCrashUnborn.lean`), over `walRepCF … .none` loosened to `walNoneT` (`walRepC .none` unchanged); no longer a hypothesis of `compCrash_unbornF`. Its phase step (`unsaved` → `.none`) stays on `hUnsNamed`, found false (#92 7580989515, finding 6; F12's) |
  | `I_comp_restCrash` | (5) | H7-restcrash, 2026-12-09: `.image` arm **proved** (`I_comp_restCrash_image`: `compRestCrash_rowsI` + `compRestD_crash`, credit-free after the law's £1 strips the later; over the existing `compWalA_crash.law` and the receipt bound, both already `I_comp_laws`' inputs; no new law). `.fresh` arm **proved** (`I_comp_restCrash_fresh`, 2026-12-09: `memberWal_crashLeftR` with the row `walRestRow_crash` from `walRepCF`'s phase, or `memberWal_crashTorn` at the torn files arm (area D, `walAreaTornAK`); the data by `dataIdleFresh_crash12` (no `member/snap`, the data directory's call permission kept) or `dataIdleFresh_crash3` (`member/snap` present: the permission to the snapshot directory, the durable spine kept, (α)'s right arm; `snapDirRawNA` across the crash at an empty authority allocated there); the rows by `osPathS_root` and `permRest_take`; the prefix invariant by `compRestF_crash` over `idIssueCrashStart`). (5) is sorry-free |
  | `I_comp_newServer_fresh` | (4) `.fresh` | **proved over `newServerF.law`** (H7-restcrash 2026-12-09, ledger "`newServerF.law`"; RestartComp's, `newServerR.law`'s twin at `.fresh`, a new hypothesis of `I_comp_newServer`/`I_comp_laws`); discharged at `compPK` by `newServerF_of_specCaseComp` (RestartGlue), **applied** in `I_comp_lawsPK` (M5, below) |
  | `I_comp_newServer_image` | (4) `.image w` | proving-2 (`RestartLaws.lean`) |

  `I_comp_boot` and `I_comp_newServer` are proved from their two arms (by `cases ds`); `I_comp_laws` assembles the
  five laws (2026-12-09: over `newServerR.law` and `newServerF.law`, both undischarged at the top: row below).

### `I_comp_crash`: the restart's raft state is the closed WAL's (ruling B4, coordinator 2026-12-09)

The claim "nothing writes raft's durable state before `newRaftNode` on a restart" is false as stated. Go at the etcd
pin `94728676f8`, `server/etcdserver/bootstrap.go` (H7-walarm's check):
- **Repair and the snapshot-drop record** (`openWALFromSnapshot`, 824–863: `wal.Repair` 845, `w.RecordSnapshotDrop`
  854) write, but leave raft's state as read unchanged: the repaired tail was unreadable, and the drop record keeps
  `c::H` (`walReadsOf_restartHist`, `WalRestart.lean`). `bootstrapRaftFromWAL` (623–631) only reads (a `MemoryStorage`,
  895–907).
- **`catchUpWithBackend`** (759–819, called at 682) writes when the backend's consistent index is above the WAL's commit
  (`Save` + `Sync`, 793–799; or `SaveSnapshot` at `ci` + `Save` + `Sync`, 803–811). Excluded by the restart contract's
  existing premise `σ.b ≤ i ∧ i ≤ σ.commit` (backend not ahead; `InvCrashImage.lean`, F2), under which
  `RestartWalBootLent.lean` already calls it as a no-op.
- **`ForceNewCluster`** (inline in `bootstrapWALFromSnapshot`, 688–707) appends conf-change entries before
  `newRaftNode` (`AppendAndCommitEntries`, 934–944: `w.Save(&HardState{}, ents)`). Unreachable in our deployments:
  `examples/etcd/dist/server/server.go:133–159` (and `etcdstart`'s `common.go:88`, `auth.go:24`) never set it; in Lean
  `(memberCfgD d i).ForceNewCluster' = false` by `rfl` (`memberDirCfg` is `zeroValDef` with the directories set), and
  the restart proofs already take it (`hF`).

The tie: `S = S0`, derived from `walClosedK`'s `Hs`/`dr`/`w` (through `walRead`/`walReadsOf`), with no new `CompRN` field;
its premises are named, `ForceNewCluster' = false` (discharged by `rfl` at `memberCfgD`) and backend-not-ahead. (b) is a
coverage gap, not a discharged premise: the restart covers only the not-ahead image (`NewServerRAt.lean:16`); the ahead
image is L1 (finding 1), covered since 2026-12-10 by `compArmII`'s `bootFixOf` disjunct and law 3 (`raftBootFixC.law`,
`hBF`). No premise of theorem A.

## M3: the boot-only crash theorem (n4, branch `robust-scaffold-m3/2026-12-09`): no `sorry` of its own

The facade's skeleton as a `Robust` instance. Go: `server.MainBootOnly(d, i)` (`examples/etcd/dist/server/server.go`:
`deployment.WellFormed`, then the class check `bootOnlyClass` (theorem A's class: auth off, `Retention` 0, no
`authLease`/`leaseCatchup`/`leaseExpiry` workload), then `MainLogger`'s checks, `ConfigOf`, `NewServer`, and it returns),
translated (project `putget-dist`). Lean (`examples/etcd/dist/bootonly/`):
- **The statement has no deployment premise** (branch `robust-bootonly-fix/2026-12-09`, the follow-up to coordinator-E's
  hold, #84): `Spec/.../bootonly/TopLevelRobustness.lean`, `etcd_bootonly_robust.spec`, is `etcd_robust.spec`'s premises
  for the members only (`BootFacts`, `EtcdEnv`, the start states, `HEnv`, `Hbinlog`, `Hfips`); `Hd`/`Hcls` are gone,
  as `MainBootOnly` checks both in Go and returns otherwise. Its header is in the present tense. Go non-vacuity:
  `TestMainBootOnly` (`examples/etcd/dist/dist_test.go`): well-formed deployments of the class (a KV workload, none,
  putget with leaseRead) reach `NewServer` at every member (data directory and WAL created); auth, authLease, an
  auto-compactor, leaseCatchup, leaseExpiry and a malformed deployment return before it; with the class check disabled
  the five out-of-class cases fail (checked by hand).
- `Spec/.../server/bootOnlyClass.lean`, `Proof/.../server/bootOnlyClass.lean`: `bootOnlyClass` returns `true` only in
  the class (`d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0`, `Hcls` verbatim).
- `Spec/.../dist/bootonly/BootOnlyDefs.lean`: `bootOnlyProg`, `bootServers` (moved from `Proof/` with the statement's approval, #84 7593617885).
- `Proof/.../BootOnlyRobust.lean` (in `etc/tier-linking.txt`) contains:
  - `member_bootonly_R`, `clusterStartBootOnly_R` and `etcdBootOnly_R`: ThmA's three for `bootOnlyProg`, **over every
    realization `I` with `MemberDiskI.Laws`**, with no `hServe`, for a deployment of the class (`Hd`, `Hcls`, as
    `etcdBootCOff_R`; statements unchanged, `member_bootonly_R`'s run steps over the `bootOnlyClass` call).
  - `Robust.etcdBootOnly_viaSlot` (unchanged): the same at `I_slotD`, closed by `I_slot_laws`. `I_comp`/`I_comp_laws`
    replace it later. Its hypothesis `BootOnlyOpenLaws` is theorem A's open laws but `hServe` (`hF0e`, `hR`, `hNSF`,
    `hNSC`, `hCrashC`, `hBK`), word for word: hypotheses, as in A, not new `sorry`s.
  - `bootOnlyBadWp`: outside the class (or malformed), `MainBootOnly` returns at its Go checks (`wp_WellFormed`, then
    `bootOnlyClass`), as `BootBad.lean`'s `serverBadWp`; no file or network resource.
  - `etcd_bootonly_robust_of_laws (hL : Robust.BootOnlyOpenLaws) : etcd_bootonly_robust.spec`: by the deployment's case
    (as `etcd_safe_of_boot`): of the class, `etcdBootOnly_viaSlot` at its addresses; otherwise no address and each
    member's generations by `crashBootBad_of_wp` over `bootOnlyBadWp`. An ordinary theorem, not a `TopLevelRobustness`
    proof: it becomes `theorem etcd_bootonly_robust` in `Proof/.../bootonly/TopLevelRobustness.lean` when `hL` is
    discharged. No `sorry` (`#print axioms`, VM 2026-12-09: the trust-boundary axioms only; `bootOnlyClass.wp_proof`:
    none).
- **Stuck goroutines:** after `MainBootOnly` returns, raft's goroutines stay blocked on channels. They are not stuck:
  `NoPanics`'s `RealNotStuck` is "a value or a step" (Perennial `BoundedLang.lean:230`), and a blocked channel operation
  retries (Perennial `Golang/Defn/Chan.lean`).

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
- (data2, 2026-12-09) `dataDbFirst_timeless` is proved: `dbKeepF`'s pieces by cases on the file state
  (`dbGoodI_timelessR`, `dbStOk_timelessR`, `thrResS_timelessR`, `dbIdle_timelessR`, `dbKeepF_timelessR`).
- `dataBody_crash` (DataCrash.lean since M2; data2: split by sub-state, the dispatcher proved): **no `sorry`** (ps2-f0e,
  2026-12-09).
  - (ps2-f0e, 2026-12-09) `dataBody_crash_opened` proved. It is not hF0e's content (`memberFirstCrashF0e.law` is
    `moved`'s); its main-tree counterpart is `dbOpenF_crash` (`DataLeftCrash.lean`). `first`'s route-(A) claims and
    probes; the pending name `db` (`dataDbOpened`'s `pendNamed`) lost, or kept at the record's inode; the record's crash
    `dataRec_crash` (`dataHB_rec`: `recHandle` at the pinned `(i0, Dd)` with a premise credit; with the body's token
    `g.γo`, `bkRecTok_crash` on the body's two credits; then `backend.dbCrash` or `fileHoldsMDurC_crash`, the payload's
    `γdb` half agreeing with the body's), the file at `blank = true` as `moved`'s; `dataSnap_crash` on the other two
    premise credits. New lemmas: `out_gone`, `tie_floor`, `dataHB_rec`, `dataRec_crash`; `recHandle_persistent`.
    **Definition change**: `opened`'s body gains `dataGoneTie jd cd ms n d` (as `first`'s): a crash losing `member`,
    `member/snap` or the pending `db` leaves the abstract `db` `∅` or its pending commit `∅`. Without it the lost-name
    outcomes (`dataSnapDbIdle`'s none arm, `getD ∅ = ∅`) are not derivable from `d.db = some Dl`. Believable (Go):
    the crash-mode `Open` creates `db` and syncs only the file (bbolt's `init` `fdatasync`, no directory sync in bbolt
    or `backend.New`), so until the create entry commits the only data is `init`'s `∅`; `CreateMetaBucket`
    (`bootstrap.go:319`) commits after `Open` returns, and data past `∅` is durable only after a commit's sync. It is an
    **obligation on the unwritten open step** (established at `∅` for a created file, from `first`'s tie for an
    existing one) and on the commit step (`n` raised past the create entry by `init`'s file sync; if the `fdatasync`
    spec gives no `osCommitLb` covering the create entry, that is a gap in the open step, not in this law).
    **Superseded 2026-12-09 (PI ruling)**: a file `fsync` does not make its directory entry durable (`fsync(2)`), so
    `OsState.commitCreated` at a file sync is a bug in our Fs semantics, being removed by a separate lead. The
    `.opened → .moved` step's durable name (and the commit step's create entry) is **from ffcd2bf's syncBackendDir**
    (pin bump pending): an explicit `member/snap` directory fsync after `OpenBackend`, (D)'s shape with Go doing the sync: fork
    `upamanyus/etcd` `goose-lean-unsaved-crc/2026-12-09` @ `ffcd2bf`, `bootstrapBackend`'s `syncBackendDir` right after
    `OpenBackend` when `!beExist`. Not from `wal.Create`'s parent sync (`member/`), nor from config C's "DirSync commits all"
    (allowed by the model, not used: coordinator 2026-12-09). Ties stay exact; no new work builds on `commitCreated`.
  - (M2, 2026-12-09) `dataBody_crash_first`, `_moved`, `_run` proved. Shared lemmas (DataCrash.lean, all proved):
    `dataClA`/`dataClA_claims` (route (A)'s halves before the move: on `js` only `db`), `dataClM`/`dataClM_claims`
    (after it: nothing on `js`), `dataHB_snap`/`dataHB_bk` (a pinned handle out of the registry, a later credit),
    `dataSnap_crash` (`snapDir_crash_law_holds` from `snapHandle` and the body's token), `dataBk_crash`
    (`memberBackend_law_KeepB`'s first phase over `cmtInvKc` from `bkHandle`, the payload's `γdb` half agreeing with
    the body's; the client's payload `KBc` is dropped at the crash), `dataBornNames` (a born member's spine and name
    `db` made again from the new generation's whole claims, `osNames_fresh_dur`, `crashLeaves_fresh`), `bk_out`,
    `floor_out`, `dataCarry_fresh`/`_born`, `valAfter_congrK`/`dirCl_val_congrK` (`moved`'s claims do not cover
    `hs`, so `dataLeftHA` is applied at `K ∨ (· < n)`, which agrees with the crash's `K` on the held claims' entries).
    `moved`'s fresh outcome is at `blank = true`: the open backend may hold any data, which only
    `dataDbLeftAt`'s unsettled arm admits (`fileHoldsMDurC_dur`); bbolt's torn `init` is `init`'s leftover at `∅`.
  - The statement (data3, the lead's 2(a); M2's changes marked): `dataIdle L c cl born d'` is the next generation's
    inputs, `⌜d'.pend = none⌝` and, fresh, `dataIdleFresh` (`dataLeft0`'s shape at the whole claims, route (A): on
    `member/snap` only `db`, at the abstract `db` via `dataSnapDbIdle`: no file, `init`'s leftover at `∅`, or
    `dataDbLeftAt` at the data, unsettled at `blank = true` (2(ii)), with `snapDirKeep`), or, born, `dataIdleBorn`
    (`srvCrashImageAt`'s data rows: the spine, `dataDbName`, the file (`dataBkLeft`: `fileHoldsMDurS ∨
    fileHoldsMDurCI`, M2: was `∨ fileHoldsMDurC`, which the open backend's crash does not give: bbolt's torn `init`
    arm and no fact of the payload refuting it), `snapDirKeep`). `dataCarry … born d'` carries the lifecycle (M2:
    fresh, the half at its stage `b` with a crash-outcome stage `b'` keeping every phase `b` kept, which the member
    moves the lifecycle to: the component cannot alone), the floor, and `dataSnapsC` (`γs`'s authority over
    `d'.snaps`). `dataBodyCrashAt` takes (M2 additions) bbolt's crash premise `hQ`, the snapshot directory's path
    resolving to `member/snap`'s directory, `snapDirKept`, the new generation's `osSharedInv` and its claims on the
    snapshot directory (`dataSnapNew`: `snapDirOwnRaw`, the `snapSlot`s, the whole claim on `db`), all at `atCtxD`;
    with the crash's facts (`theFs`, `V'.2 = []`, `TreeWf c.R V'.now`, the files `D` none under the data directory)
    and the new generation's whole claims on the directories under it (`Js`).
  - (M2) Definition changes, all in this scaffold (none reached by theorem A): `dataFirstTie` admits a pending removal
    (`pend = some ∅`, `removeBackendDurably`'s unlink before its sync) and `first`'s body gains `dataGoneTie` (a crash
    losing `member`, `member/snap` or `db` leaves the abstract `db` empty: what picks the outcome); `opened`/`moved`/
    `run`'s floor is below both the durable data and the pending commit's (`x ≤ idx Dl ∧ x ≤ idx Dc`: a crash keeping
    the commit needs it); `dataSnapNew`, `dataSnapsC`; `dataPin`, `snapHandle`, `bkHandle` persistent instances.
- (data3) `dbKeepF_crashD` (proved, 2(i)): `dbKeepF`'s crash leaves the file at the row's data (`dataDbLeftAt`), or,
  in `dbIdle`'s `init` arm (`Dk = ∅`), `fileInitC`: both arms of `dbIdle` have `m.lo = m.hi = bs.length`
  (`initImgC_size`), so `durSt_crashed` makes the crash file `bs`. `dbIdle`, `dbKeepF`, `srvKeepAt` unchanged.
- (data3) `freshTie C d` (decision 3): `absent` is `db = none ∧ pend = none`; `stage D` is `db.isSome ∧ dbOut D ∧
  (C.preCreate D → every crash outcome preCreate)`; `freshTie_crash` (a crash keeps the tie and `phaseOk C k`),
  `freshTie_commit` (a commit keeps `stage D` when a `preCreate` `D` commits to a `preCreate` `Dn`), `freshTie_sync`
  (at rest the stage moves to `Dn`, `phaseOk` with it), all proved. Two changes to the proposal: the `isSome` conjunct
  (without it a pending commit over `db = none` crashes to `absent`, which `phaseOk C (.pending _)` refuses), and the
  closure one-sided from the stage (the proposed `∀ D', dbOut D' → preCreate D → preCreate D'`, from which a sync's
  new stage could not be re-derived); a commit keeps the old stage until its sync. `C` is `DataCl.C`. Go: while the WAL
  is `.none` the only backend write is `bootstrapBackend`'s `CreateMetaBucket` (`bootstrap.go:319`, before
  `bootstrapNewWAL`'s `wal.Create`; `maybeDefragBackend` commits it and keeps the data).
- (data4, 2026-12-09) `dataSnapLent_rebuild` (DataLent, private) proved: `bootstrapSnapshot.lean`'s fresh arm
  without the Go calls (`osCallPerm_child`, `osPathS_child`, `bootSnap.snapDir_carve`, then `snapDirOwn`'s pure
  refine). Statement changes (private, unused): the member directory's path at `½` (was `qm`: `osPathS_child` takes
  the path and the `.only [snap]` claim at one fraction; the caller keeps the other half for the member's
  `restartDir`), its call permission at a share `qc` (was `1`), and the premise `cleanAbsPath (member dir)`
  (`dirFresh`'s `hclean`, for `snapDirOf_child`; `DirFits` does not give it).

`ImageOk.lean`: no sorry (`imageOk_of_snapDur`, `imageOk_of_certs`; the latter takes etcdserver's `Assumptions`).

Design points: P1, P2 (adopted in `Abs.lean`), P3 (`blank`/`γc` to the coupling), P4 above; F1-F4 of `ImageOk.lean`'s
header. `freshTie`'s `stage D` is a crash outcome (`dbOut D`); at a pending commit the crash's backend may differ from
the stage, which `freshTie`'s `preCreate` closure covers (`freshTie_crash`, data3).

(data2's blockers paragraph superseded by the lead's decisions 2(a)/(i)/(ii)/(b) and 3, done in data3 above.)

## M4-C (zeldovich-proving-2, branch `robust-m4-laws/2026-12-09`): laws (2) and (4) at `.image w`, `RestartLaws.lean`

**No `sorry`, no `axiom`.** Image-arm pieces of the component realization (`ImgPieces`: the WAL's closed form, the
data's born idle form, the member's image rows; the keeps; the code halves) with `diskImageR`/`keepImageR`/`codeImageR`;
no realization record (`I_comp` is proving-3's). Proved over named hypotheses:
- `restart_boot` ((2) at `.image w`, `proto` = `slotProtoI … w.S`): over `walBootImg.law` (M4-A: the WAL store's
  allocation from `walRepC`), `dataBootImg.law` (M4-B: the data store's from `dataIdleBorn`/`dataCarry`) and
  `memBootImg.law` (member-level rows: `slot_boot`'s `.image` arm without the keep slot).
- `restart_newServer` ((4) at `.image w`): over `newServerImg.law` (today's `hNSC` remainder at a component custody,
  with `bootstrap`'s restart branch over the stores as a premise `bootRestart`). Not provable until `NewServer.specCase`
  has a component custody case (F-C1, needs new text in `srvMemberDir`, paused). Map: `/shared/tmp/ps2/m4/laws/NOTES.md`.

**`memBootImg.law` proved** (n4, branch `robust-scaffold-membootimg/2026-12-09`), `CompImgPieces.lean` (defs, no
`sorry`; axioms `propext`/`choice`/`Quot.sound`):
- `compImgPieces C id S`: any store pieces `S`, with `I_comp`'s member-level pieces:
  - `rows` = `compRestI`;
  - `memK` = the cluster's facts, the id facts (`memberSlotIds` minus the snapshot location) and raft's crash token;
  - `memC` = the image rows, raft's state at `w.S`, the armed vacancy, the registry at `γm`, and `slotCode`'s rows minus
    the custody, at raft names `{C.γ with reg := γm}`.
- `memBootImg_law_holds C id S (Hcok : memberClOk C)`. It uses `memberRestartFacts_alloc`, `nodeVacant_arm` (the raft
  part of `srvCrashImage_splitK`; the other rows are in `compRestI`, so no new split lemma is needed) and
  `idKeyFact_pfxOk`.
- Provisional, as `compKeep`/`compCode`: the crash names of `memK`'s token and `memC`'s vacancy are separate `∃`s. The
  two credits go unused.
- Tiers: done. `slotProtoI` and the mask lemmas moved to the defs module `SlotDefs.lean` (H7, 0adbeb6082).
  `memBootImg_law_holds` takes `mvcc.api.names_nonempty.law` as a hypothesis in place of the linked
  `mvccApi_names_nonempty_law_holds` (62048e8d3e). `compImgPieces` sets `protoI := slotProtoI`.
## SCAFFOLD-wal-restart (M4-A, branch `robust-m4-wal/2026-12-09`): the WAL's restart operations over the store

`robust/WalRestart.lean`, `robust/WalRestartOps.lean`. **No `sorry`, no `axiom`**; built on the VM over `0e1fa37c99`.
Defs tier (callee specs and `bootstrap.walHandleStepK.law` are hypotheses); reached by no `Link`/`Results`.

- **The closed state** `walClosedC a w` (non-empty arm only): a local copy of the disjunct n4b adds to `walRep`'s non-empty
  arm and `walRepC`'s saved arm (#92 7557804750), `walFilesC` unfolded, **plus `d.cut = 0 ∧ d.pur = 0`** (needed by
  `walHistH`/`walFilesK`; `walFilesC` lacks them). `walClosedC_files` forgets them back to the proposed disjunct. The gap is
  one statement, `walRepC_closed.law a` (`walRepC a (made md (c::H) m) ⊢ walClosedC a …`; **not true of today's
  `walRepC`**, which lacks cut/pur and `walHistOk`), used by `walClosedC_of_walRepC`. `made md [] m` is not a restart
  (the fresh/pending path).
- **The restart's store** `walStore walStoreN γw (walRepR a γk γhw) tok`: `walRepR w` = the closed arm (`walClosedK a iw Hs dr
  w`, the incarnation/history/drop bit pinned by `ghostVar γk ½`, the handle one-shot's half `walHdlP γhw`; code holds
  `walFilesH`) ∨ the open arm (`walHdlS γhw h ∗ ⌜h.toWalA = a⌝ ∗ walRep h w`). Timeless. Code's witness `walRW γw γk γhw o`
  (the abstract half, the pins' half, the one-shot's half), plain: no restart op takes a client choice.
- `walStoreR_alloc` (any mask): `walClosedC a w ⊢ |={E}=> ∃ γw γk γhw iw Hs, store ∗ walRW … ⟨w, iw, Hs, false⟩ ∗ walFilesH a`.
- `walStoreR_lent`: the store gives B4-R's `srvFilesLent walStoreN (walRW …) (walClosedRows a) (fun _ => True)` over the
  phase `WalRPh` (abstract state + pins, trivial preorder); lenses `walClosedRows_unl`, `walClosedRows_drop`.
- **Op specs** (from the `.wp_filesLent` forms): `wal.Open.wp_storeR`, `wal.WAL.ReadAll.wp_storeR`, `wal.Repair.wp_storeR`
  (no abstract change), `wal.WAL.RecordSnapshotDrop.wp_storeR` (witness back at `o.drop`).
- **How the drop moves `WalAbs`**: `walAbsDrop Hs (made md H m) = made md (H ++ [last H]) m` when `walNeedsDrop Hs`, else
  unchanged: one op whose contents are the last ones (`walRead_restartHist`), the mark unchanged (the drop record is not
  synced in the store; RecordSnapshotDrop's synced bound is code's). `walHistAbs_restartHist`, `walHistOk_restartHist`.
- `walStoreR_handle`: the closed→open step (`walHandleStepK.law`) from the dropped phase; the one-shot shot, the store
  becomes `walStore walStoreN γw (walRep h) tok` (`inv_iff`), at the same abstract state, with `wal.restartOkL`. **Premise
  `walSyncedLb a.dir o.iw |o.Hs|`**: the closed state does not carry the synced mark (third gap, n4b informed).
- **Composites, done (no `sorry`)**: `robust/WalRestartBoot.lean` copies B4-R's `openWALFromSnapshot.wp_filesLent` and
  `bootstrapWALFromSnapshot.wp_filesLent` generalized (`…wp_filesLentG`): any lens (`Ph`, `Wt`, `RowsT`, `RowsP`,
  phases `o0 ≤ o1`) with its three facts as hypotheses (`hrow`, `hdrop`, `hPd`), the lent rows from a persistent `Sl`
  (`hlent`), the handle step a hypothesis `hstep` with result `Post w`. `robust/WalRestartBootOps.lean`:
  `openWALFromSnapshot.wp_storeR`, `bootstrapWALFromSnapshot.wp_storeR` at the store (`walStoreR_lent`,
  `walClosedRows_unlF`, `walClosedRows_drop`, `walStoreR_openStep` = `walStoreR_handle` in `hstep`'s shape); post
  `walOpenPost` (the handle `h` chosen, the store at `walRep h`, the caller's half at `o.drop.w`, `wal.restartOkL`).
  Premise: the synced mark `walSyncedLb a.dir o.iw |o.Hs|` (beside the store in the pre), the closed state's gap.
- The closed state pins the member and cluster ids (`WalRPh.ic`, `walClosedK … ic`), so the composites' fixed
  `walFilesFactsC id cid σ` reads come from the store (`walClosedRows_unlF`; `σ` from `walRead o.Hs`).
- The closed state's crash law is n4b's (`walRep_crash`).
- (round 2) `RestartComp.lean` (no `sorry`): `I_comp_boot_image_X`, `I_comp_newServer_image_X`, `I_comp`'s `.image`
  arms with the WAL store at a restart's form (`compKeepX`/`compCodeX`, P-C1: `walRepR a γk γhw` for `walRep h`, no handle
  at a restart boot), over four open laws: `walBootR.law` (M4-A: `walRepC` → the restart store), `dataBootR.law` (M4-B:
  `dataIdle … true ∗ dataCarry … true` → `isDataStore`), `memBootR.law` (member level: the image rows, proto and the
  birth's exports → `memberInvR` born, raft's crash token, code's rows; `slot_boot`'s `.image` arm without the keep
  slot), `newServerR.law` (F-C1). `RestartLaws.lean` no longer imports the linking `SlotRealize`.
## M4-B (branch `robust-m4-data/2026-12-09`): the data component's restart, `DataRestart.lean`

**No `sorry`, no `axiom`.** Checked on the VM (`etc/lean-check.py -a`, `lake build` of the module). Defs tier; no Go
call is proved here.

Proved:
- `dataRecoverAbs d j` (the recovery rename `<j>.snap.db` → `db`: `db := snaps[j]`), `dataRenPend` (the rename before
  `syncDir` as a pending commit), `dataAbsCrash_ren` (its crash keeps the old `db` or the image), `dataRecoverAbs_some`,
  `dataRecoverAbs_rest`. Pure.
- (`DataN.regen` removed after D2: `γdb`/`γk` are `DataG`'s; `dataBoot_born` reads the payload off `dataCarry`, D1.)
- **`dataBoot_born L c cl d D (hdb : d.db = some D) (hD : D ≠ ∅) E`**: at `atCtxD L`,
  `dataIdle L c cl true d -∗ dataCarry L c cl true d -∗ osSharedInv c.R -∗ cl.KBc D D ={E}=∗
   ∃ γdb γk γt g, isDataStore (c.regen γdb γk) cl g γt ∗ token γt ∗ dataPinNone (GName × Ino) g.γpk ∗
   dataPinNone (Ino × Data) g.γpr ∗ dataBorn c.γf ∗ (∃ x, monoNatLbOwn c.γix x ∗ ⌜x ≤ cl.idx D⌝) ∗
   [∗map] i ↦ _ ∈ d.snaps, snapSaved c.γd i`.
  The store's body at `run false` at `d` (closed file at `D`, payload `dataKB` at `(D, D)`), the registry with the
  snapshot directory's invariant pinned at its token (from `snapDirKeep`), the other two pins unset. No credit needed
  (`inv_alloc` at any mask), so it fits M4-C's `dataBootImg.law` at `⊤ \ memberRobustN`.
- `dataPin_setPk`: code's half of `γpk` and the open's commit invariant (`bkHandle c cl x`) set the registry's pin
  (`£ 1`, registry opened outside any `osAUnc` update): what `run true`'s `dataBkOpen` holds.
- `dataRunOpen_split`: `run false`'s body = the closed file with its payload (`dataBkClosed`, the open's input) ∗
  (`dataBkOpen g i0 -∗` the body at `run true`, same `d`).
- `dataImageOk`: `imageOk_of_certs` at the payload `srvKB k D D`, **giving the payload back** (the original consumes
  the floor `γf`'s authority; here it is read with `icombine … gives`, kept), so the same payload can go into the
  boot's `run false` body.

Not done: **the restart open as a component spec over `isDataStore`** (`bootstrapBackend`'s restart arm, its
`OpenBackend` and `RecoverSnapshotBackend`/`OpenSnapshotBackend` steps). Blocked by the rep, not by the Go proofs
(`bootstrapBackend.specRestartAtM` is proved and is what such a spec would be derived from). Requests for the lead
(changes to `DataRep.lean`/`DataCrash.lean`, which M4-B may not edit):
1. **The crash law drops the client's payload** (`dataBk_crash`; `dataBody_crash_run`'s closed arm): nothing carries
   `cl.KBc` to the next generation, but a restart needs it both for `run false`'s body and for `imageOk`. Proposal:
   `DataCl` gains `KBat : KBc Dl Dc ⊢ KBc D D` for `D ∈ {Dl, Dc}` (today's `srvKB_at`), and `dataCarry … true d'`
   carries `cl.KBc D D` at `d'.db = some D`. Until then `dataBoot_born` takes `cl.KBc D D` from the caller.
2. **`γdb` and `γk` are not life-long**: the carry holds neither half of `γdb` nor `γk`'s shot, and a recovery moves
   `db` to a new inode; `dataBoot_born` re-allocates both (`DataN.regen`). `DataN`'s docstring should say so, or move
   them to `DataG`.
3. **`dataBkClosed` holds `fileHoldsMDur`**, which the crash-mode `Open` cannot take (`fileHoldsMDurC`/`S`). It should
   hold `fileHoldsMDurS` (what the crash leaves, what `Close` gives back). `dataBoot_born` weakens S/C to `MDur` and
   takes `D ≠ ∅` to refute `dataBkLeft`'s torn-`init` arm.
4. **`run false` holds no half of the `γpk` pin**, so the open cannot set it from the body: `dataBoot_born` hands that
   half to code. Also one `γpk` per generation cannot cover the recovery's second open (`open1` after `open0`).
5. **`DataPh` has no sub-state for a restart open in flight** (from the crash-mode open's commit point to the commit
   invariant: `bkOpenRow`'s record and token) **nor for the recovery's stopped and renamed backend** (`bkRenRow`; the
   abstract state is `dataRenPend d Ds` until `syncDir`). With them the open and recovery become `osAUncX`-shaped steps
   reusing `bkOpenRow_crash`/`bkRenRow_crash` for the crash law.
6. **The abstract state is not observable by a client** (`dataRep` is `∃ d ph`): an `osAUncX` client update over `d`
   (R1's shape, the recovery's `db := snaps[j]`) needs a `ghostVar γa ½ d` in the body, as `walStore_nest` has.

For M4-C's `dataBootImg.law`: `dataI` must also hold `osSharedInv (L := atCtxD L) c.R`, `cl.KBc w.D w.D` (until 1)
and `⌜w.D ≠ ∅⌝`; `dataK` and `dataC` must share the allocated names `(γdb, γk, γt, g)` (code's pin halves are at `g`),
so the law should be `… ={⊤ \ memberRobustN}=∗ notCrashed ∗ ∃ x, dataK γm L x ∗ dataC γm L w x` (or the names
registered at `γm`). `dataC` is then code's: the pin halves, `dataBorn`, the floor's lower bound, the saved images;
the closed backend and the payload's half are in the store's body, not the client's.
  (round 3) `NewServer.specCaseComp` (F-C1 (ii), draft text for E, statement only) and `CompCustody` in `RestartComp.lean`.
**`memBootImg.law` proved** (n4, branch `robust-scaffold-membootimg/2026-12-09`), `CompImgPieces.lean` (defs, no
`sorry`; axioms `propext`/`choice`/`Quot.sound`):
- `compImgPieces C id S`: any store pieces `S`, with `I_comp`'s member-level pieces:
  - `rows` = `compRestI`;
  - `memK` = the cluster's facts, the id facts (`memberSlotIds` minus the snapshot location) and raft's crash token;
  - `memC` = the image rows, raft's state at `w.S`, the armed vacancy, the registry at `γm`, and `slotCode`'s rows minus
    the custody, at raft names `{C.γ with reg := γm}`.
- `memBootImg_law_holds C id S (Hcok : memberClOk C)`. It uses `memberRestartFacts_alloc`, `nodeVacant_arm` (the raft
  part of `srvCrashImage_splitK`; the other rows are in `compRestI`, so no new split lemma is needed) and
  `idKeyFact_pfxOk`.
- Provisional, as `compKeep`/`compCode`: the crash names of `memK`'s token and `memC`'s vacancy are separate `∃`s. The
  two credits go unused.
- Tiers: done. `slotProtoI` and the mask lemmas moved to the defs module `SlotDefs.lean` (H7, 0adbeb6082).
  `memBootImg_law_holds` takes `mvcc.api.names_nonempty.law` as a hypothesis in place of the linked
  `mvccApi_names_nonempty_law_holds` (62048e8d3e). `compImgPieces` sets `protoI := slotProtoI`.
  (round 4) `compK`, `bootRestartK.law`, `compPK`. (C2) `newServerR_of_specCaseComp` **proved**, in `robust/RestartGlue.lean`
  (defs, no `sorry`): `member_crash_boot`'s restart-arm glue over `hSC` (`specCaseComp` at `compK n`, `γ := ρ.rd.raft.raft`),
  `hBt` for `#Hboot`, `compCodeX`'s rows for the ids/KV/raft log; the lease mode `.none` from `memberClOk` through
  `memberNmOk`'s `kvCongr`; `K.run` dropped; the generation `L` destructured as `member_crash_boot` does (at `⟨G, atCtx L⟩`
  with `L` a variable the kernel's check of the lessor allocation's update ran out of memory: 342 GB, bisected). Axioms:
  `propext`/`choice`/`Quot.sound` and the existing `promSrvMetrics` (vocabulary). (C2, P-C2 rev. 2) `compK n rows Bt SW SW'`:
  `dir` at `.crashed` ∗ `SW n.γs`, `run` ∗ `SW' n.γs`, `keeps := true`; `compPK … srvK SW SW'` (parameters until
  `NewServer`'s component case discharges `compSrvCrash.law`). `specCaseComp` without slot-only binders: `CompCustody.keeps`
  (`rnWalTokLM K.keeps`), `CompCustody.ofSrv κ`, `specCase_iff_specCaseComp : specCase κ ds ↔ specCaseComp (ofSrv κ) ds`
  (`Iff.rfl`). **One-spec criterion (#84 7558930718): met by E's ruling #84 7559884512.** `specCaseComp` over
  `K : CompCustody` is approved as the in-place generalization of `specCase`, not a second spec: `NewServer.spec`'s case
  form is `specCaseComp (CompCustody.ofSrv κ)`. `specCase`'s text stays as it is during #92's pause (theorem A reaches
  it), with `specCase_iff_specCaseComp` (`Iff.rfl`) as its defining lemma; at M5 `specCase` becomes
  `specCaseComp (CompCustody.ofSrv κ)` literally and M5 only removes the `ofSrv` instance. Proposal P-C2 (CompRN into CompRealize, `CompP.dirC` takes `n : CompRN`,
  compKeep/compCode bind `n` for `g a γk γhw γwa`) sent to proving-3: makes code's stores and `compK`'s custody share names.

## M4-B's requests D1-D6 (n2os, branch `robust-scaffold-data5/2026-12-09`): the data component's rep

The six changes M4-B asked of `DataRep.lean`/`DataCrash.lean` (section above, items 1-6), one commit each; `dataBody_crash`
stays proved (no `sorry`, no `axiom`). Ledger: `notes/specs-only/ledger.md`, "#92 M4-B data rep D1-D6".
- **D2, done.** `γk` (the backend file's one-shot) and `γdb` (the payload pair) moved from `DataN` (life-long) to `DataG`
  (per generation): a crash carries neither (the carry holds no half of `γdb`, no shot), and a recovery rename moves `db`
  to a new inode. `dataKB`, `dataBkClosed`, `bkHandle` and `dataDbFirst` take `g`. `DataN.regen` is gone: `dataBoot_born`
  allocates both into its `g` and returns `isDataStore c cl g γt` at the same `c`.
- **D1, done.** `DataCl` gains `KBat : KBc Dl Dc ⊢ KBc D D` for `D ∈ {Dl, Dc}` (today's `srvKB_at`); `dataCarry`'s born
  arm carries `∃ D, ⌜d'.db = some D⌝ ∗ cl.KBc D D`. `dataBk_crash` keeps the payload at the data the crash left (`KBat`),
  `dataBody_crash_run`'s closed arm keeps `KBc Dl Dl`; `dataCarry_born` takes it. `dataBoot_born` no longer takes
  `cl.KBc D D` from the caller (it reads it off the carry). The fresh arms (`opened`, `moved`) drop it, as before.
- **D3, done.** `dataBkClosed` holds `fileHoldsMDurS` (settled: what a crash leaves, `fileHoldsMDurS_crash`, what `Close`
  gives back and the crash-mode `Open` takes; was `fileHoldsMDur`). The run arm's crash weakens it (`fileHoldsMDurS_dur`)
  before `fileHoldsMDurS_crash`; `dataBoot_born` builds it from `dataBkLeft` (`S`, or `C` by `fileHoldsMDurC_S`, the torn
  arm refuted by `D ≠ ∅`).
- **D6, done.** `DataG.γa`: the store's abstract state in halves, as the WAL store's `γw`. `dataRep` is
  `∃ d, ghostVar g.γa ½ d ∗ ∃ ph, dataBodyAt c cl g d ph` (timeless, `dataRep_timeless`; `DataAbs` countable). The client
  holds the other half: `dataBoot_born` returns `ghostVar g.γa ½ d`. `dataStore_nest` (`walStore_nest`'s proof over
  `isDataStore`): an `osAUncX` client update over `g.γa` nests in an `os` step's, R1's shape. The crash law is unchanged
  (it takes the body).
- **D1b, done (data side).** `phaseOk`'s pending case is `∃ D, b = .stage D ∧ D ≠ ∅` (Abs.lean; `freshTie`'s stage
  keeps `D ≠ ∅` closed over the crash outcomes, as `preCreate`; `freshTie_commit`/`freshTie_sync` take `D ≠ ∅ → Dn ≠ ∅`;
  `phaseOk_firstWrite` takes `D ≠ ∅`). `dataKBLeft cl d` (`⌜d.db.getD ∅ = ∅⌝ ∨ ∃ D, ⌜d.db = some D⌝ ∗ KBc D D`) is in the
  fresh carry and the `first` body; `dataRec_crash` keeps the payload (as `dataBk_crash`), the `opened`/`moved` crashes
  carry it. `dataDbLeftAt`'s `blank` arm holds `fileHoldsMDurS` (was `fileHoldsMDur`): `dbKeepF_crashD` and the
  `opened`/`moved` crashes give it (`fileHoldsMDurC_S`). `dataBirthCrash` (DataCrash.lean, proved: `dataBirthCrash.law`'s
  discharge, premise `phaseOk (.pending md) b`, no `bornCerts`) and its helper `osSpineDur_settled_cons`.
- **D4, done.** The pins `γpr` (crash-mode open records) and `γpk` (commit invariants) are registries (`dataReg`: a
  ghost map from keys below a counter to pinned values, each with its handle; `dataPinK γ x`, persistent, the pin of one
  open; `dataReg_lookup`, `dataReg_add`, `dataReg_alloc`). The record's token moves into its pinned value
  (`recHandle` at `(i0, D, γo)`, `DataG.γo` gone): a token per open. The `first`/`opened` bodies hold no pin half;
  `dataPin_setPk` is `dataPin_addPk` (registers the open's commit invariant, no code half); `dataBoot_born` allocates
  empty registries and hands out no pin half (RestartComp's `compK` row drops the two `dataPinNone`).
- **D5, done.** Two born sub-states: `DataPh.ropen` (a restart's crash-mode open in flight, `bkOpenRow`'s content:
  `dataBkROpen`, the record pinned at `(i0, D, γo)` with its token and two credits; crash by `dataRec_crash`, keeping the
  payload) and `DataPh.ren j` (the recovery's rename, `bkRenRow`'s content: `dataRenName`, `db` at the old file or the
  image's under `durOldNew`, both files `fileHoldsMDurC`, the payload `KBc Ka Kb` covering both; crash to the abstract
  outcome keeping `db` or taking the pending image, `dataAbsCrash`'s two arms). `dataBody_crash` proves both cases
  (`dataBody_crash_ropen`, `dataBody_crash_ren`), no `sorry`, no axiom. The steps into them (the open's commit point,
  the rename) are the restart open's spec's, not done here.
- **I_comp_crash's body, started (H7-crashbody, branch `robust-scaffold-crashbody/2026-12-09`; plan
  `logs/m0/crashbody-plan.md`).** `dataBirthCrash.law` and `hDB` are gone from `CompLaws.lean` (n2os's proved
  `dataBirthCrash` is imported). New defs module `CompCrash.lean` (between RestartComp and CompLaws), no `sorry`:
  `compCrash_open` (plan lemma 1: `memberInvR` opened at one credit, the WAL and data stores at their tokens, all closed at
  their crashed arms; out: `compMemOut`, the store's `walRepR ∗ compWalLife`, the data body and `dataH`, `P.srvK` with its
  token) and `compCrash_life` (the member's arm against `compWalLife`: not born with both `walFresh` halves at
  `w.fresh?`, or born with `w.born`). `I_comp_crash` stays `sorry`: its assembly needs the law decisions listed in the
  helper's report (arm (i) of `compSrvCrash.law` names no handle, arm (iii) is not refutable for a born member, no law
  gives `P.walA` at the next generation). The two allowed named sorries (`walRepR_born_crash`, `walRepR_closed_crash`)
  are not introduced yet.
  - (later, 2026-12-09) The two named sorries are gone from `CompCrash.lean`: the WAL helper proved
    `walRepR_born_crash` (the callback `rnDurK_crash.law` takes, at `walBornC`) and `walRepR_closed_crash` (crash view as
    premise, until (A)) in `WalBornCrash.lean`, which `CompCrash` imports. `compCrash_walOpen` (proved: the open arm at
    the run's handle, `walHdl_PS`/`walHdl_SS`, then `walRep_crash`'s two cases) is `walRep_crash`'s witness.
  - (later, 2026-12-09) Plan lemmas 2 and 4 proved in `CompCrash.lean`, no `sorry`: `compCrash_tree` (the WAL area's
    and tree's crash from `srvWalKeep h` via `memberWal_crashBoot`, the snapshot directory's claim left whole for
    `dataSnapNew`, `Js` = the boot rest without `J`, `snapDirKept` from the body's spine), `dataBodyAt_spine` and
    `compCrash_data` (`dataBody_crash` at three credits): the non-vacuity witness of n2os's reshaped `dataBodyCrashAt`
    for a member past its first open (`ph ∉ {first, opened}`). Open: (a) for `.first`/`.opened` the body holds no
    durable spine, so no caller can give `snapDirKept` (nor, before `member/snap` exists, anything it claims); (b) the
    pure geometry `compCrash_tree` takes (`c.dd ≠ h.r`, `(h.r, h.jr) ∈ h.R`, `InArea h.r h.dir "wal"`, `snapDirOf`'s
    `joinPath` form, `PathFits` of the snapshot files, `theFs = some`, `h.ext = Sf`, the receipt and encoding bounds)
    has no source in `compKeep` yet.
- **`dataBodyCrashAt` reshaped (n2os with H7-crashbody, 2026-12-09).** The crash handler cannot give both `Js`'s whole
  claims on `jd`/`jm` and `dataSnapNew`'s `snapDirOwnRaw`, whose path owns `jd`'s `.only [member]` and `jm`'s
  `.only [snap]` (`NamesCoh.disj`). Now `dataSnapNew`'s directory arm is the directory's whole claim and `dataSnapOwnJ`
  (`osInv`, the whole call permission at `callKey c.R sd`), with two new pure premises (`snapDirOf c.dd = joinPath c.dd
  [member, snap]`, `PathFits` of the snapshot files); `dataSnapOpen` splits the path's claims out of `Js`, makes them
  durable (`osNames_fresh_dur`, the halves the path at `½`) and calls `snapDir_split` for the slots, `db`'s claim and
  `snapDirOwnRaw`. The fresh idle's `member/snap`-kept arm holds `jd` at `.except [member]`, `jm` at `.except [snap]` and the
  durable spine (the claims moved into `dataIdleFresh`/`dataMemberIdle`'s arms); `dataBirthCrash` takes the spine from
  there. `dataBody_crash` stays proved. Witness: H7-crashbody's lemmas 2 and 4 (from a born member's keep), pending.

## Non-vacuity witnesses (coordinator rule, 2026-12-09; n4b, branch `robust-scaffold-witness/2026-12-09`)

**The rule.** A proved law is not finished until its premises are shown to hold together at a state its real caller
reaches. The rule comes from `dataBody_crash`'s born case, which was proved over premises no born member can satisfy
(`dataBodyCrashAt`: `Js`'s whole claims vs `dataSnapNew`'s spine). A law's premises can be shown satisfiable in three
ways:
- by a **proved caller** that builds them from its own inputs (then the question moves up to the caller);
- by a **witness lemma** (`Witness.lean`, defs tier: n4b's; the helpers' own witnesses are in their files);
- by a **reason no witness is needed**: the law is pure and its only premises are the relation it is about, or a
  well-formedness the relation itself gives (`walAbsCrash_total`, `dataAbsCrash_total`).

"none yet" names the owner. "No caller" means only `sorry`s, named laws or nothing use the law today; the witness then
has to be built when the caller is.

`Witness.lean` (n4b; no `sorry`, no axiom):
- `freshTie_phase_witness C k`: for every `C` and every WAL phase `k`, some `(d, b)` with `freshTie C d b ∧ phaseOk C k b`.
  At `.pending` the state has the commit in flight (`pend = some _`), so `dataAbsCrash`'s second arm is reached too.
- `pendingBirth_db`: at a pending birth, the carry's tie and the rows' `pend = none` give `d'.db = some D ∧ dbLive D` (D7).
- `dataBirth_boot`: `dataBirthCrash`, then `dataBoot_born` at the same generation `L'`. The premises are
  `dataBirthCrash`'s (`osSharedInv`, `dataIdle … false`, `dataCarry … false`, the member's `dataFresh` half,
  `phaseOk (.pending md) b`). The output is `dataBoot_born`'s, with `d'.db = some D ∧ dbLive D`. So the birth's output
  meets the boot's premises, the born carry's `dbLive` (D7) included; at D8/D9 the post also has code's share of `db`'s name and the store's view tying it to the body's.
- `walAbsCrash_witness`: a WAL with one unsynced `Save` has both crash outcomes (unborn, and born at its contents).

| Law (file) | Real caller today | Witness / owner / reason |
|---|---|---|
| `dataBody_crash` and `_first`/`_opened`/`_moved`/`_run`/`_ropen`/`_ren` (DataCrash) | no caller (`I_comp_crash`, `sorry`) | **`compCrash_data`** (H7-crashbody, `CompCrash.lean`, cc10ca226d; builds green) for `ph ∉ {first, opened}`: `dataBodyCrashAt`'s premises from a real member's keep pieces (`srvWalKeep h` through `compCrash_tree`/`memberWal_crashBoot`, the body's spine through `dataBodyAt_spine`). Vacuous on the born case before n2os's reshape (4e1ffd714e, merged). **`.first`, `.opened` (D11, H7-d11 2026-12-09): `compCrash_dataF`** (`CompCrash.lean`, built from `compCrash_treeF`, the tree's crash without the spine, both arms of `dataSnapNew`, and `dataBodyAt_rootF`): `dataBodyCrashAt` takes no `snapDirKept` there (`DataPh.preMove`); the crash cases build restcrash's one-shot `dataKeptW` from the body's claims (`dataKeptOnce`). Also covers `dataStore_crash` |
| item (5): `compX.unborn` (CompRealize) with `dataSnapsB … false` (DataRep), one authority on `C.γ.snapLoc id` | `compCrash_*`'s not-born arm and `dataBodyAt`'s `.first` (not made); no proved step moves `false` to `true` | **`compX_unborn_snapsB`** (CompRealize, H7-d11 2026-12-09): both from one allocation of `ghostMapAuth γd 1 ∅` (`slotProtoF`'s), `γs` and the pin fresh. The hand-off when the directory's invariant is allocated (before birth) is open: SCAFFOLD, "item (5)" |
| "dist clients dial only `Endpoints ∪ Nodes`" (proof obligation of D11's `d.snaps = ∅` and item (5)'s (a), ledger "H7-d11") | none (M5) | **M5**, from the client programs' specs: `Endpoints` = the members' client addresses (examples/etcd/dist/deployment/deployment.go:145-151); the orchestrators' await dials `Endpoints` and `Nodes` (run.go:268); `WellFormed`'s `d.addrs.Nodup` (no peer address is a client or node address). With D13 (`NetGlobal.init`, GooseLang/Ext/Net/Impl.lean:393) every sender to a peer address is a member. No lemma yet |
| `dataSnap_crash` (DataCrash) | `dataBody_crash_first`/`_opened`/`_moved`/`_run`/`_ropen`/`_ren` (proved) | premises built by the proved callers from `dataBodyCrashAt`'s, so its non-vacuity is `dataBody_crash`'s (above). Its pure premises (`hDs`, `hDt`) hold at `Dx = []` |
| `dataBk_crash` (DataCrash) | `dataBody_crash_moved`/`_run` (proved) | as `dataSnap_crash` |
| `dataRec_crash` (DataCrash) | `dataBody_crash_opened`/`_ropen` (proved) | as `dataSnap_crash` |
| `dataCarry_fresh`, `dataCarry_born` (DataCrash) | `dataBody_crash_*` (proved) | as `dataSnap_crash`. The pure premises are the crash relation and the floor (`x = 0` meets `hx`) |
| `dbKeepF_crashD` (DataRep) | `dataBody_crash_first`/`_opened` (proved) | as `dataSnap_crash` |
| `dataBirthCrash` (DataCrash) | no caller (`I_comp_crash`, `sorry`; `dataBirthCrash.law` is gone) | **`dataBirth_boot`** (its premises at a pending birth, through to the boot). Pure `hk`: `freshTie_phase_witness C (.pending md)`. The spatial premises are `dataBody_crash`'s fresh output, so they wait on that row; `hk` at the real state needs a producer of a pending birth with `dbLive D` (D7 producer (i), below) |
| `freshTie_crash`, `freshTie_crashK` (DataRep) | `freshTie_crashK`: `dataCarry_fresh`'s callers (proved). `freshTie_crash`: no caller | **`freshTie_phase_witness`** (every phase, commit in flight at `.pending`) |
| `freshTie_commit`, `freshTie_sync` (DataRep) | no caller (the first start's commits, M5) | pure, and the premises are the commit's own shape. Not needed until the caller exists |
| `dataBoot_born` (DataRestart) | no caller: `dataBootR.law` (RestartComp) is a hypothesis of `I_comp_boot_image_X`, not discharged | **`dataBirth_boot`** (the born carry with `dbLive D`). The earlier gap (`dataBootR.law` had no `D ≠ ∅` and the born carry did not keep it) is closed by D7: the carry keeps `dbLive D`, and `dataBoot_born` no longer takes `hD`, so it can discharge `dataBootR.law` at a generic `P` (W1 rev., 2026-12-09: both take `γwt`, `dataBoot_born`'s post `g.γwt = γwt` by construction, as `γbn`/`γpn`) |
| D7's `dbLive D` (the `meta` bucket; Abs) kept by `phaseOk`'s pending arm, `freshTie`, the born carry and the born bodies (`run o`, `ropen`, `ren j`) | `dataBoot_born` (through `dbLive_ne`, refuting the torn `init`); `dataBirthCrash`, `dataCarry_born` and the born bodies' crash cases pass it on | the carry side: **`dataBirth_boot`**, with `dbLive` taken from `phaseOk`'s pending arm (`freshTie_phase_witness`'s `witnessData_live`). The producers: **none yet**. (i) The first `Save`'s write (`unsaved → pending`, `phaseOk_firstWrite`: `dbLive` of the committed backend, from `mvcc.NewStore`'s `meta` bucket and `ForceCommit`). Owner: M5 (its exit criterion). (ii) Every commit into a born store (`run true`'s `Dl`/`Dc` moves): `dbLive` preserved, "no commit deletes `meta`". Owner: n2os, through the backend commit spec or the server transactions' specs. (iii) The restart open (`run false → ropen → run true`) and the recovery rename (`ren j`): `dbLive` of the image's data, from the image certificate. Owner: M4-B (the restart open's component spec) |
| D8's code share of `db`'s name (`nameAtFQJ (backendPathOf c.dd) srvRowShare i0 J`, exported by `dataBoot_born`) and the idle's `dataDbNameW`/`dataSnapCall` | `dataBoot_born` (exports the share); `dataBirthCrash` (builds the born idle, call share included); `dataSnapOpen` (splits `dataSnapCall` off the crash handler's permission) | the boot side: **`dataBirth_boot`** (at D8: the born idle `dataBirthCrash` builds meets `dataBoot_born`'s premises, and the share is in the post). The idle's `dataSnapCall` at a real crash: from `dataSnapOpen`'s split, so it is witnessed with `dataBody_crash` (above): `compCrash_data`, and `compCrash_dataF` at `.first`/`.opened` (D11), at every phase. D9's tie of the exported `(J, i0)` to the body's (`dataView g (run false, J, i0)`, n2os 0f12dfbfbb, merged): **`dataBirth_boot`**, whose post carries the view with the share |
| `walRep_crash`, `walHistH_crashK`, `walFilesK_C` (WalStoreCrash) | `compCrash_walOpen` (CompCrash, proved) | **`compCrash_walOpen`** (H7-walarm, 42fa3e4b63, merged): the crash view comes from `memberWal_crash` on `srvK`'s arm (i), and the store's `walRepR` from `compCrash_open` |
| `walRepR_born_crash` (WalBornCrash) | `I_comp_crash` (`sorry`) | **`walRepR_born_rnDurK`** (H7-walarm, 42fa3e4b63, merged): from `rnDurInvK`, the crash tokens and `walRep_crash`'s lent residue it gives `walBornC … ∨ rnTakenK` through `rnDurK_crash.law`. (Earlier its premises clashed under the old `walRep`; the lent disjunct fixed that) |
| `walRepR_closed_crash` (WalBornCrash; the crash view as a premise, kept for compatibility) | `I_comp_crash` (`sorry`) | the (A) variant `walRepR_closed_crashA` |
| `walRepR_closed_crashA` (WalBornCrash) | `I_comp_crash` (`sorry`) | premises built from the real state (H7-walarm, 42fa3e4b63, merged): `walClosedK` carries `walCrashTok a.W` (from `compDiskI` → `walBootR.law` → `walStoreR_alloc`); `walAreaInv n.a` is in `compKeep`, which `compCrash_open` exports; `crashed` and `crashRest` come from the generation's crash (`walInv_crash`, `storage/wal/Crash.lean:301-318`; `memberWal_crashBoot`/`walBootCrash`, `MemberWalBoot.lean:43/81`). **Open**: `walBootR.law` (proving-2), and `I_comp_boot_fresh`/`I_comp_first` (`sorry`), which owe `walAreaInv a` in `compDiskF` from the area's `walAreaOk` (`walAreaFreshA`, `WalAreaFresh.lean:58`) |
| `walBornG_unborn`, `compWalLifeU_born` (exclusivity; H7-walarm, 42fa3e4b63) | `compWalLife_born` (CompRealize, proved) | not needed: no premise to build. `walBornG` is minted by `walStoreR_alloc` (image) and `walFresh_birth` |
| `walClosed_crash_core` (WalBornCrash), `walInv_crash`/`walBootCrash` at a closed store, `dataBody_crash` (closed-WAL case) | `compCrash_treeClosed`, `compCrash_dataClosed` (CompCrashClosed, proved, no `sorry`/axiom; H7-crashY 2026-12-09) | **`compCrash_dataClosed`** (route (α) of item (Y)): from `compCrash_open`'s `walAreaInv n.a`, `crashed`, `walRepR`'s closed arm `walClosedK` (its crash token), `osInv L'`, `crashRest [] false`, three credits, `dataH` and the body at `ph ∉ {first, opened}`, it gives the new disk's WAL conjuncts at `L'` (`walRepC {a with W := W'} w'` at `walAbsCrash w w'`, `walCrashTok W'`, `walAreaInv {a with W := W'}`, `W'.roots = a.R`) and the data side at rest. The premises are exactly what `compCrash_open` and the generation's crash give, so they hold together. `walRepR_closed_crashA` itself is NOT used: its wand takes the call permission and gives `walRepC` at the old generation's `hG` (the one its `crashed` pins), so it cannot make the new disk's `walRepC` |
| `walStoreR_openStep`, `openWALFromSnapshot.wp_storeR`, `bootstrapWALFromSnapshot.wp_storeR` (WalRestartBootOps) | `openWALFromSnapshot.wp_storeR` calls `walStoreR_openStep` (proved); the restart boot's caller does not exist yet (`walBootR.law`, M4-A) | **none yet**. Owner: M4-A. The witness is the restart store `walStoreR_alloc` gives at a closed `walRepC` image, plus `bootstrap.walHandleStepK.law`'s discharge. `walStoreR_handle` (WalRestartOps; the token handed into `srvWalKeep h` by `srvWalKeep_of_area`): called by `walStoreR_openStep`/`openWALFromSnapshot.wp_storeR`, no top-level caller yet (H7-walarm) |
| `memBootImg_law_holds` (CompImgPieces) | no caller (`memBootR.law` is a separate named law of `I_comp_boot_image_X`) | `hnn`: `mvcc.api.mvccApi_names_nonempty_law_holds` (proved). `Hcok`: `MemberDiskI.StartOk`'s `memberClOk`, discharged at theorem A's bridge. The spatial premises (`compRestI`, `slotProtoI`, …) are `I_comp_crash`'s output: **none yet**, owner: I_comp's crash (H7-crashbody) |
| `compCrash_open`, `compCrash_life` (CompCrash) | no caller (`I_comp_crash`, `sorry`) | one premise, the keep `compKeep`, which `I_comp_first`/`I_comp_boot` produce (`sorry`). **none yet**; when those are proved, their output is the witness. Owner: n2os (I_comp) |
| `compRestD_crash` (CompCrashImage; H7-crashX, X1) | no caller yet: `compCrash_born` (plan (B)) | premises as the born case gets them: `compRestD` at `L` from `compKBRows.law` (`hKB` at the born carry's `KBc D D`), `idIssueCrashStart` from `I_comp_crash`'s own inputs (used once, here). **Witness: `compCrash_born`** when written. Owner: H7 lead |
| `compPreCreate.law` (CompLaws; #92 item 4 gap 3 (3a), proving-2 7575762587) | `I_comp_boot_fresh`, `I_comp_boot`, `I_comp_laws` (hypothesis `hPC`) | `∀ D, P.cl.C.preCreate D → bkPreImage D`. **Witness at `compPK`: `fun _ h => h`** once `cl` is the member's client with `C := ⟨bkPreImage⟩` (`DataClWitness`'s `KBpre`); `I_comp_lawsPK` takes it as `hPC` until then. Owner: M5 (`compPK`) |
| `crashImageR_of_rnDurK`, `compRestI_crash` (CompCrashImage; H7-crashX, X2) | no caller yet: `compCrash_born` (plan (B)) | premises are `rnDurK_crash.law`'s post (its pure facts, `walSnapCert`, `isCommittedLogLb`) at `Φ := walBornC …`, with `hR` called directly, plus X1's. **Witness: `compCrash_born`** when written. Owner: H7 lead |
| `I_comp_boot_image_X`, `I_comp_newServer_image_X` (RestartComp) | `I_comp_boot_image`/`I_comp_newServer_image` → `I_comp_laws` (no caller) | over the named laws `walBootR`/`dataBootR`/`memBootR`. `dataBootR` is dischargeable by `dataBoot_born` since D7. **none yet**: each law's discharge is its witness. Owners: M4-A/M4-B/n4 |
| `I_slot_first`, `I_slot_boot`, `I_slot_crash`, `I_slot_restCrash`, `I_slot_newServer` (SlotRealize) | `I_slot_laws` → `etcdBootCOff_viaSlot` (proved, theorem A's statement word for word) | **the bridge itself**: A's hypotheses are exactly the laws' inputs, and A is applied at the deployments its callers start (`TopLevelRobustness`). Non-vacuity is A's, the same as before the scaffold |
| `Abs.lean`'s pure lemmas (`walAbsCrash_*`, `dataAbsCrash_*`, `phaseOk_*`, `absOf_*`, `noSnaps_crash`) | the crash laws above | not needed: the premises are the relation (`walAbsCrash`, `dataAbsCrash`) and its well-formedness, satisfiable by `walAbsCrash_total`/`dataAbsCrash_total`. `walAbsCrash_witness` shows a born outcome exists. `phaseOk_firstWrite`'s `dbLive D`: `witnessData_live` |
| `WalReads.lean` (`walReadsOf_*`, `walAbsOfHist_*`) | `walRep_crash`, `walOkFrom_restartHist` | not needed: pure, premises `n ≤ j ≤ |Hs|` and `Hs ≠ []`, met at `Hs = [σ]` |
| `compWalNone_of_freshA`, `compGeo_intro`, `compDataIdle_fresh`, `compLife_alloc`, `compWalAreas_upd`, `osNames_walA` (CompFirst; H7-first) | `I_comp_first_X` (proved) | the proved caller builds every premise from the first start's own resources: `walAreaFreshA` and the data directory's whole empty claim from `memberAreasFresh0` (`compWalAreas_upd` over the share's `fsStartResG` and `ServerStart`'s `FsInit`/`etcdWalAreasInit`), the geometry from those facts and `dirFits_memberDataDir`; `compLife_alloc` takes none |
| `I_comp_first_X` (CompFirst; H7-first, 2026-12-09) = `I_comp_first` (CompLaws) | `I_comp_laws` (no caller yet; `I_slot_laws`'s twin) | premises `Hd`, `Hauth`, `Hrb` are A′'s own (`Hd`, `Hcls.1`, `hb`, as `I_slot_laws` gets them at `SlotRealize.lean:848`); `compWalA_first.law` is named (below). Its output `compDiskF` at its first arm is the witness owed to `compCrash_open`/`walRepR_closed_crashA`'s `walAreaInv a` (now produced). ~~**Open**: `compWalA_first.law`~~: a theorem at `compPK` (`compWalA_first_holds`; S0b accepted #84 7587499186) |
| `compWalA_first.law` (CompFirst; gap 3, M5 list, beside `compWalA_crash.law`) | `I_comp_first_X` | a law on `P`: at every generation, an area whose root is a root and whose directory is `srvWalDirOf cfg.DataDir'` is `P.walA`. Satisfiable at the `P` M5 builds iff `P.walA` is the area's geometry, which `compWalA_crash.law` also asks. **Discharged (M5 W1, d4 2026-12-10):** `compWalA_first_holds` at `walA := compWalAOf dd` (`(a.r, a.jr) ∈ a.R ∧ a.dir = srvWalDirOf dd`; CompPKLinked), and `compWalA_crash.law` there too (`compWalA_crash_holds`: `{a with W := W'}` keeps `R`/`r`/`jr`/`dir`); applied in `I_comp_lawsPK1` |
| `dataImgRec.law` (DataRestartOpen; D13 (3), n2os 2026-12-09, coordinator-approved, narrowed to `j ≠ 0`; ledger "D13 (2)/(3)") | the revival's take's continuation (proving-2's `dataRevTake`, for `dataRecLaw`'s `hDs` and, with the caller's `idx D ≤ j`, `hidx`) | a law on the client (`P.cl`), **M5 discharges it at `srvImageM`**. Witness: **`dataImgRec_srvImageM`** (CompLaws, proved: `cl.imgC = srvImageM γ`, `cl.idx = metaIdxOf`; `srvImageM_meta`'s `metaIs` puts `encMeta j ≠ none` under `meta`'s consistent-index key, `metaIdxOf_encMeta` reads `j`). `dataKBRen` is not part of it: the member-level caller builds it with `srvKBWF_move` and its own `monoNatLbOwn γq`, as `srvBkRow_renameStep` (`KBStep.lean:211-234`). Owner: M5 |
| `dataKBRev cl D i b` (BootRestartComp, MR9 `7b791a1371`; **open, M5**, the data analogue of `srvRevLaw`) := `□ ∀ j Dj, ⌜i < j ∧ b < j⌝ -∗ cl.imgC j Dj -∗ dataKBRen cl D Dj`, a persistent pre row of `bootRestartS` (both cases; P-C4 custody on our side) | the revival's take (`dataRevTake`) at every revived image's index | **Witness route**: at the member level, `srvKBWF_move` with the member's persisted-index floor `monoNatLbOwn γq (metaIdxOf Dj)` (as `srvBkRow_renameStep`, `KBStep.lean:211-234`; `cl.imgC = srvImageM γ` via `dataImgRec_srvImageM`), the floor's bound at `j` from `i < j ∧ b < j`. No witness lemma yet. Owner: M5 |
| `dataSnapTake`, `dataImgG_parts` (DataRestartOpen; D13 (2), n2os 2026-12-09) | proving-2's `dataRevTake` (`bootRevTake` over `isDataStore`) | proved: `snapDir_take` at the store's `snapHandle` (`snapDirInvB` needs no `snapDirOpen`, so no body change), the caller's counter `R` refuting `dataRmG cl g j` and raised past it (M5: `snapRmM_take`, as `srvSnapTake`); the image's facts `dataRegAt c j Dj ∗ cl.imgC j Dj` |
| (E1, **superseded 2026-12-09**: false once `OsState.commitCreated` is removed, PI ruling; the durable name is **from ffcd2bf's syncBackendDir** (fork `upamanyus/etcd` `goose-lean-unsaved-crc/2026-12-09`: `bootstrapBackend` fsyncs `member/snap` right after `OpenBackend` when `!beExist`; an `osCommitLb` past `db`'s create entry; pin bump pending)) `db`'s creation entry committed by bbolt's `fdatasync` (M5 obligation; ledger "(c′) → (D) → (2′) → (2″) → (E1)") | `dataGoneTie`'s create-entry obligation (DataRep, the commit step raising `n` past the create entry; the `.opened → .moved` step's durable name, beside `srvKeepFirst_flipE`'s `durNamed` hypothesis, `SrvKeepFlipE.lean:438`) | **M5**: bbolt's `fdatasync` at `init` (`db.go:761`/`:770`) and at each commit (`db.go:312`, pin `8ca0aa7c04`), through the translated `fdatasync` (`Proof/go_etcd_io/bbolt/fdatasync.lean`), commits the file's creation entry under the Fs model's measured rule (`OsState.commitCreated`, `GooseLang/Ext/Fs/Impl.lean:761`; `examples/osfs/semantics/meta_file_fsync.go:9-21`, indexed in `doc.go:82-84`). No lemma yet. Owner: M5 |
| `CoupleCtx.preCreate := bkPreImage` ((D); `bkImage.bkPreImage`, `BootLeft.lean:343`, the one pre-birth class) | `phaseOk`, `freshTie` (at `P.cl.C`) | M5 instantiates `P.cl.C` with it (no `dbBlank`). Owner: M5 |
| `compWalStore_first`, `compMemberInv_first`, `compCodeRows_first`, `compLeft_split` (CompFirst; H7-first, boot's `.fresh` building blocks) | no caller (`I_comp_boot_fresh`, `sorry`) | premises are `compDiskF`'s at `I_comp_first_X`'s output: `walRepC a .none` and a `walFresh` half at `k = .none` (not pending), the other half and `dataFresh ½ .absent` at `phaseOk` (proved there), and `compX.unborn` = `slotProtoF`'s `raftState init` and snapshot map; `compCodeRows_first`'s `compRestF`/`slotProtoF` are `I_comp_first_X`'s output, `bootMarshal` the slot's `hm` law (as `slot_boot`), `memberClOk` A's `hok.1`; it gives `slotProtoF` back whole (`memberBoot` frames it). **caller: `I_comp_boot_fresh`** (proved, #92 item 4, 2026-12-10), at `compDiskF`'s state, gaps 1, 2, 5 in `compDiskF` |
| `memBootFK.law` (CompLaws; gap 3, `memBootF`'s custody half, finalized 2026-12-09 after P-C6's rulings) | `I_comp_boot_fresh` (`sorry`) | premises: the WAL area's leftovers `compLeftAK` (`compDiskF`'s last disjunct less the crash token, which goes to the store, and the data rows, which go to `dataBootF`), `nodeBoot` and the registry and vacancy (`compCodeRows_first`'s returned `slotProtoF`), `walRWF … none` (`compWalStore_first`'s output), `dataCodeF` (`dataBootF`'s output); the tie premise from `compWalStore_first`'s disjunct with `compBootTie_pre` (gap 3, `hPC`). Not `raftState init`/the snapshot map (P-C6 point 2). Applied in `I_comp_boot_fresh` (proved 2026-12-10); its discharge is proving-2's `compK` `.fresh` arm (P-C6). Owner: proving-2 |
| `compBootMarshal.law` (CompLaws; `slot_boot`'s `hm`, the lead's ruling 2026-12-09) | `I_comp_boot_fresh` | the same law `I_slot_laws`' caller supplies (`SlotRealize.lean`'s `hm`); not new content |
| `snapCrash.snapDir_crashRaw` (SnapDirRaw; H7-restcrash, 66568cfe1e) | `dataSnap_crash`, `dataBody_crash_first`'s inline case (DataCrash, proved, since 66db726e5c) | as `dataSnap_crash` (its callers build every premise; the pinned claims `dirOwnRawR`/`slotR` from `dataSnapOpen`'s `snapDir_splitR`) |
| `snapCrash.snapDir_crashRaw_at` (SnapDirRaw; H7-restcrash; `KeptOnce`, a one-shot wand, in place of `snapDirKeptF`) | none yet: D11's `.first`/`.opened` crash case (D11 helper, branch `robust-scaffold-d11`) | **D11's `.first`/`.opened` crash case** when written: the D11 helper confirmed (2026-12-09) it discharges `KeptOnce` from the region crash's claim halves on `jd`'s `member` and `jm`'s `snap`, `osSharedInv` at `L` (`osPathS_lookup`) and `dataLeftHA` (the entries at every `K`). Owner: the D11 helper |
| `snapCrash.snapDirRaw_crash` (SnapDirRaw; credit-free) | none yet: `I_comp_restCrash` (`sorry`; CompRestCrash, H7-restcrash) | the idle's `snapDirRaw` (`dataMemberIdle`/`dataIdleBorn`, built by the crash cases above) and the rest crash's inputs. **Witness: `I_comp_restCrash`** when written. Owner: H7-restcrash |
| `snapCrash.snapDirRaw_alloc` (SnapDirRaw) | `dataBoot_born` (DataRestart, proved) | as `dataBoot_born` (`dataBirth_boot`) |
| `compCrash_unbornF`, `compUnbornRow_crash`, `walFreshK_row`, `compRestF_regen`, `srvDurKeep_unborn` (CompCrashUnborn; H7-restcrash 2026-12-09) | `I_comp_crash` (`sorry`-bearing: its four parked haves) | premises are `compCrash_open`'s and the slot law's outputs at a not-born member; **vacuity note (Q1)**: `I_comp_crash`'s not-born refutations at slot arms (i)/(ii) (every pending birth included) rest on `compX.unborn` holding `raftState … init` unconditionally. When Q1's ruled lending lands, those become real cases (`dataBirthCrash`, `raftState_commitLe`) and the refutations break: vacuous today, by design of the current `compX.unborn` |
| `compLeftRows` (CompRealize; compDiskF's second arm, P-C6 point 3, H7-restcrash 2026-12-09: was `emp`) | producers: `I_comp_crash`'s and `I_comp_restCrash`'s fresh cases (`sorry`), through `memberWal_crashLeft` (MemberWalBoot, proved) and `compWalNone_of_freshA`; consumer: P-C6's `.fresh` boot at a crash-made disk (`memBootFK.law`'s premise, `I_comp_boot_fresh`) | **none yet**: the producers are the witness when written (`memberWal_crashLeft`'s output at `L'` holds the token and one of the three area forms). Owners: H7-restcrash (restCrash's fresh case), I_comp_crash's owner, P-C6 (proving-2) for the consumer. Data rows (`dd`'s `osPathS` at 1 and whole call permission, added 2026-12-09 by the lead's ruling): producers `Fs.osPathS_root` from the new generation's `osSharedInv` and `memberWal_crashLeft`'s call permissions of every root but the area's (`dd ≠ a.r`), both proved; nothing from the data side. (α) (2026-12-09, ledger "compLeftRows' call permission"), one witness per arm of the permission: **whole** at a crash leaving `member/snap` absent (`dataIdleFresh`'s arms 1-2; `memberWal_crashLeft`'s permission map, `dd ≠ a.r`); **durable spine** `osSpineDur jd [member, snap] js` at a crash leaving it (arm 3; the spine rebuilt at `L'` by `osSpineDur_settled_cons`, the permission's shares in `dataSnapCall`/`snapDirRaw` via `dataSnapOpen`). Both producers are the fresh-rows crash lemma (H7-restcrash, in progress); consumer `dataBootF` reassembles |
| `walRepCF` (CompRealize; `compDiskF`'s WAL at rest, (b) 2026-12-09, ledger "the unnamed window of an unsaved WAL": at `made md []`'s closed arm, `walNamed a.dir i ∨ phaseOk C .none b`) | producers: `I_comp_first` (`w = .none`, `walRepCF_none`, proved); `I_comp_restCrash`'s `.fresh` (from the previous disk's, H7-restcrash); `I_comp_crash`'s `.fresh` (`sorry`) | **a created-but-unsaved WAL, two cases**: (1) the **unnamed window** (Go: `Create`'s rename done at wal.go:227, the parent's fsync at :269 not; the backend not yet `ForceCommit`ted, `NewServer` commits after `Create` returns): `walStoreF_rename`'s output `walFreshPin … false` (`walDiskAtI (walDurFresh md) ∗ walCleanI`, `walFreshPin_rest` → the closed arm) with the member invariant's `phaseOk C .none b` from the phase before (`k = none`): right disjunct; (2) **named** (after `walCreateEnd`, CreateU.lean:82): the open `walRep`'s `.made md []` arm holds `walNamed` (WalStore.lean:378) and `walRep_crash` keeps it (`walDiskAt_crash_clean_named_keep`): left disjunct. Case (1)'s running carrier (the member invariant's `b` through the window) is open, with `I_comp_crash` |
| `newServerF.law` (RestartComp; H7-restcrash 2026-12-09, replaces `I_comp_newServer_fresh`'s `sorry`) | `I_comp_newServer_fresh` → `I_comp_laws` (a hypothesis) | `newServerF_of_specCaseComp` (RestartGlue) proves it at `compPK` from `hSCF` (`specCaseComp (compK …) (.fresh cs)`) and `hBtF` (`bootFirstK.law`). Not vacuous at `compPK` since P-C6: `compK`'s `.fresh` `dir` is the first start's rows (`compLeftAK`, `nodeBoot`, the WAL witness, `dataCodeF`, `SW`), no longer `False` (the earlier "stays `sorry`" ruling's reason). **Not applied** (coordinator ruling 2026-12-09, option (i)): applying it needs `compPK` instantiated, which needs `Henv`/`Hfips`/`Hcls` beyond `I_comp_laws`' hypotheses; both glues await M5's `compPK` instantiation |
| **Undischarged at the top of the comp tree** (for E's list, 2026-12-09) | `I_comp_laws` (Results restates it with every law a hypothesis) | **Instantiated (M5 item 3, 2026-12-10):** `I_comp_lawsPK` (RestartGlue, restated in Results) discharges `newServerR.law`, `newServerF.law` and `memBootFK.law` at `P := compPK` through the three glues. What stays a hypothesis there: `hSC`/`hSCF` (`specCaseComp (compK …)` at `.crashed`/`.fresh`, NewServer's component case: M5's crux), `hBt` (`bootRestartK.law`, vacuous until D10), `hBtF` (`bootFirstK.law`), `hSWA` (`compSWAlloc.law`, row below), and `I_comp_laws`' other laws at `compPK` (`hW`, `hD`, `hM`, `hS`, `hKB`, `hR`, `hSB`, `hWA`, `hWAF`, `hm`). No new `sorry`. Owner of the rest: M5. Tracked like the `sorry` `newServerF.law` replaced (coordinator-E #84 7577997767; also in `etc/tcb-collections/robust-scaffold.txt`'s notes): **never a premise of a top-level statement** |
| `compCrashPreRaft.law` (CompLaws; F12 T6 (B-ii), #84 7579284874, replaces `I_comp_crash`'s `hB2` `sorry`) | `I_comp_crash` → `I_comp_laws` (a hypothesis) | **none yet** (owner: H7 for the composition, M5 for arm (ii)'s rows): `compCrash_dataClosed` (WAL not opened) or `compCrash_walOpen` + `walRepR_born_crash` (opened, the arm's own history), then the data crash and the image rebuild as `compCrash_born`, at `ds' := .image` of the boot's image, from arm (ii)'s key (c) `∃ σ0, ⌜walRead n.o.Hs = some σ0⌝ ∗ wal.crashImageR C.γ.cl S σ0` (persistent; the slot writes it at a restart from `compRestI = compRestD ∗ wal.crashImageR`, CompRealize:170). The main tree's slot proves the same case (`srvKeepAt`'s `.restart false o` row, whose crash restarts from the same image). Tracked like `newServerF.law` (also in `etc/tcb-collections/robust-scaffold.txt`'s notes): **never a premise of a top-level statement**. (2026-12-10, E #84 7583160309) Its pure premises are the T6 premises `compWalA_crash.law P`, `receiptBound ≤ 2^62`, `compKBRowsPre.law`. ~~Its open case is L1~~ (catch-up's `Save`/`Sync`, `bootstrap.go:792-809`, when the backend is ahead of the WAL's commit, #92 7581960091): **covered by `bootFixOf`** (2026-12-10, E #84 7587415329, approved 7587429808): a prefix read ahead of `S` is `compArmII`'s `bootFixOf` disjunct (`BootFixTie.lean`), which the law's new premise `raftBootFixC.law` (`hBF`, row below) moves `S` to (`bootFixOf_crash`); the prefixes' reads are `storage/WalCatchupPrefix.lean`'s |
| **(2a)** a member born in this run is not at slot arm (ii) (F12 T6, deferred to M5 by coordinator-E #84 7579284874) | inside `compCrashPreRaft.law`'s hypotheses (its `w.born` case at arm (ii) covers it until M5) | **Go witness that the obligation is satisfiable** (the lemma M5 proves against its concrete comp slot): in this run a member is born by its first `Save`'s sync (`WalAbs.born`), and `Save` is called only by raft's node (`etcdserver/raft.go`, `raftNode.start`'s `r.storage.Save`), which starts after `newRaftNode` (`bootstrap.go`'s `bootstrapRaft` → `server.go` `NewServer` → `raftNode.start`); the slot's code writes arm (i) (raft's durability keep) at `newRaftNode`, before any `Save` can run, so a member born in this run is never at arm (ii). At `srvKeepAt` (the main tree's slot) it holds by phase agreement. Owner: M5 (the comp slot `compPK`'s `srvK`/`SW`). **Never a premise of a top-level statement** |
| ~~`compCrashCreated.law`~~ (CompCrashCreated, moved from CompLaws; S0 R9, finding 9, coordinator-E #84 7581368028) | `I_comp_crash` (no longer a hypothesis of `I_comp_crash`/`I_comp_laws`/`I_comp_lawsPK`/`I_comp_lawsPK1`/`CompPKLaws`) | **discharged** (2026-12-10, coordinator-E #84 7583522533): `compCrashCreated_holds` (CompCrashCreated), the F12 lead's proof: the store at `Create`'s shot is its open arm, unsaved (`compCreated_row`), whose history `[]` crashes to an unsaved row (`compCreatedRow_crash`), then `compCrash_unbornTail` (the data and protocol half shared with `compCrash_unbornF`; arm (iii′)'s receipt whole gives `raftState init`, `compX_unborn_unlent`). No `sorry`: `compCrash_unbornTail`'s `hUC` (the open `hUnsCarry`, gap 2 (b)) is vacuous here (`Pn = False`). Was: **none yet** (owner: F12 for the WAL side, the open unsaved WAL's crash to unsaved or none; then `compCrash_unbornF`'s data and protocol halves): a not-born member's crash at the slot's arm (iii′) (`Create` returned, raft not started), restarting `.fresh`. (Finding 9 (a), E #84 7584437000) It takes arm (iii′)'s receipt whole and unlent (`ghostVar n.γrl 1 false`), which gives `compX.unborn`'s `raftState init` (`compX_unborn_unlent`) |
| `compCrashLent.law` (CompLaws; finding 9 (a), coordinator-E #84 7583100036, 7584437000) | `I_comp_crash` (`hCL`) → `I_comp_laws` → `I_comp_lawsPK` → `I_comp_lawsPK1` → `CompPKLaws` (a hypothesis) | **none yet**. Owner: F12 lead (discharge pattern: `compCrashCreated_holdsN` + `rnDurK_crash.law`), M5 otherwise. A not-born member's crash at slot arm (i)'s not-born form (after `newRaftNode`, any not-born phase, `.pending` included): `rnDurK_crash.law`'s callback runs the WAL's crash of the lent arm; not pending, or the pending `Save` lost: an unsaved WAL, raft back to `init` by `raftState_init_of_fresh`, then the unborn tail, `ds' := .fresh`; the pending `Save`'s records kept: born by the crash (`readyCrashEnter`, `dataBirthCrash`), `ds' := .image`. **Never a premise of a top-level statement** |
| `raftBootFixC.law` (`hBF`; raft's boot law, crash form, `Spec/go_etcd_io/raft/v3/RaftBootFix.lean`; S0 lazy tie, coordinator-E #84 7581368028, 7587415329) | `compCrashPreRaft.law` (a premise) ← `I_comp_crash` (`hBF`) → `I_comp_laws` → `I_comp_lawsPK` → `I_comp_lawsPK1` → `CompPKLaws` (a hypothesis, at every generation's heap and crash instances) | **none yet**. Owner: d4 law3 lead: `raftBootFixC_law` in `Proof/go_etcd_io/raft/v3/BootFixFacts.lean`; when it lands, `hBF := fun L0 => raftBootFixC_law …` and the hypothesis goes. Used by `bootFixOf_crash` (`BootFixTie.lean`) |
| **M5 code step: `bootFixOf` at catch-up's prefixes** (S0 lazy tie's open row, #84 7587415329; `catchUpWithBackend`'s write path, etcd fork `94728676f` `bootstrap.go:792-817`) | `compArmII`'s opened arm (CompLaws), written by the comp slot's code at catch-up (the slot `P.srvK` at arm (ii), M5's `specCaseComp (compK …)` at `.crashed`), consumed by `compCrashPreRaft.law` through `bootFixOf_crash` | **Proved (2026-12-10, `robust/BootFixCatchup.lean`, defs, no `sorry`, standard axioms only):** `bootFixOf_catchupA` (case (A), `H0 ++ [save st []]`: (i) and (ii) the old image's, kept with the base and log; (iii) the old read facts with `ci ≤ σ.last`), `bootFixOf_catchupB` (case (B), `H0 ++ [snap ci, save st []]`: (ii) the snapshot's committed log, (iii) the empty log at `ci < 2^61`, (i) a premise `snapshotValid cl ⟨[], m⟩`), `catchupTieA`/`catchupTieB` (the per-prefix tie over the extended history, `m0 ≤ |H0|`, given `walNoDangling H0`), `raftState_bootFixB_commit` (law 3's case-(B) premise `S.commit < ci`, from `raftState_logViewE` and the committed log at `ci`), `plogTermAt_of_storageHolds` (Go's `inLog` over the records = `raftBootFix`'s split over `S`), and `walRead_snoc_save_above` (case (A)'s prefix read, `storage/WalCatchupPrefix.lean`). The bridge's output (`srvCIPair_rtCert_bridge`, `robust-cindex2`) is taken in its unfolded form. **Open (M5):** (1) case (B)'s `snapshotValid` of the record: `srv_snap_make` (SnapCert) at `⟨C.γ, [], 0⟩` (`memberClusterFacts`' `srvRaftLogInv`) and the image's `srvRLogLb A` (`|A| = ci`), with `lastTermIs A ciTerm` (the image's `srvCIPair` against `srvRLogLb`) and `confStateIs cs (simple cfg)` (`restModel_confState`; needs `bootLen ≤ c0 < ci`, a born WAL's commit); no lemma yet; (1′) **blocked**: `bootLen ≤ c0` for a born WAL is not available (`storage/wal/SavedCommit.lean` has only the pure half; `walSavesBoot bootLen` of the server's histories is unproved), so case (B)'s (i) stops (E's condition, #84 7590316133); (2) `catchUpWithBackend`'s write-path spec: shape approved (coordinator-E #84 7590270399, 7590316133; ledger 2026-12-10), not yet restated: its proof first needs new text (`schema.ReadConsistentIndexRaftTerm.spec` and a raft-term range in `metaReader`, `buildConfStateFromV3store`'s backend premises threaded to the catch-up, the reopen's files facts at `H0 ++ [snap, save]`), design round 2 in `/shared/tmp/ps2/s0/m5-bootfix-design.md`; pre-write errors: `ciTerm = 0` excluded by the rows (`srvCIPair` and `srvTermPos`), `rtIndex ≠ ci` not excluded (liveness only); then the restart contract's backend-not-ahead premise (`NewServerRAt.lean:16`); **round 3 (coordinator-E #84 7590592943: texts 1 and 2 approved, 3's approach):** the reopen's gate checked: the graceful stop's lemmas apply at the robust handle, no new text: `walReopened` → `wal.Reopen.specSrv.law_holds` (`WalReopenLawHolds.lean`; `wal.restartOk`: `walOpenWS` and `walHistH` at `walRestartHist Hs`) → `walHistH_saveSnapAU`/`walHistH_saveAU` and `Sync` → `walHistH_closeAU` (premises: the fold of `walLive H'`, `walCommitLeFrom walFresh (walLive H')`, `σ'.b ≤ σ'.commit`) → `walFilesAt … true` → `walFilesAt_walFilesRT` (premises `walIdxLe (2^61-1) H'`, `walCommitLe H'`, `walCommitMono H'`) → `walFilesRT_walFilesSnapT` at `basePair σ' = (ci, ciTerm)`, `openWALFromSnapshot`'s pre for `sn`; what remains are pure facts of `H' = H0 ++ [snap, save]` (and `[save]` for (A)); **step 1 proved (2026-12-10, `a7ebe8f16e`):** `metaReadTx`/`isMetaBackend` gain `ViewR` (default no view) and the raft-term read `metaRangeSpecR`; `schema.{Unsafe,}ReadConsistentIndexRaftTerm.spec` proved and linked (ledger 2026-12-10); **raft-term view done (2026-12-10, `6220b3d6cd`, coordinator-E #84 7592216389, correcting a7ebe8f16e whose caller-chosen read AU was false of Go at the default view):** `metaRangeSpecR` callee-chosen (`∀ x, ViewR x -∗ …`), the law concludes `bootMetaAtR cl` (`rkBootView cl γ := metaRkOk cl γ.ph γ.m0`, cindex2's, merged `166da41206`), `bootMetaAtR_bootMetaAt` forgets it; **open:** threading `bootMetaAtR` to the catch-up's callers, then step 2 (the restated `catchUpWithBackend.spec`, its proof and the three callers) and step 3 (the comp slot); (3) after `Sync`, raft's move by `raftBootFix.law` (law 3, running form, d4) and the tie rebuilt at `m0 := |H|` by `bootFixOf`'s image. Owner: M5 |
| **(S0b) `walSavesBoot bootLen`: a born WAL's commit is at least `bootLen`** (satisfiability item, coordinator-E #84 7590592943; owner: M5 bootfix, branch `robust-bootfix-m5/2026-12-10`) | every restart contract's caller premise `bootLen ≤ σ.commit` (`InvCrashImage.lean:1149`, `BootRestartComp.lean:149`), and case (B)'s snapshot certificate above (1′) | **Open, no producer.** The pure half is proved (`storage/wal/SavedCommit.lean`: `walSavesBoot b H ∧ walHasState H` give `b ≤` the read's commit); `walSavesBoot bootLen` of the server's WAL histories is not: today's raft model states the boot log only for traced clusters (`ownLogGhost_boot`). **Why it is true of Go**: a member's WAL is born by `wal.Create` holding no hard state (`bootstrap.go`'s `bootstrapNewClusterNoWAL`/`bootstrapExistingClusterNoWAL` → `createWAL`), and raft's first `Ready` of a new cluster (`raft.go`'s `newRaft`/`bootstrap` of the peers' `ConfChangeAddNode` entries, committed at `len(peers)` = `bootLen`) carries the boot entries with `HardState.Commit = bootLen`; `raftNode.start`'s loop persists that `Ready` with `storage.Save(rd.HardState, rd.Entries)` and `Sync` before any other record with a hard state, so every synced history with a hard state has one whose commit is at least `bootLen`, and commits never decrease (`walCommitMono`). A member that joins later (`bootstrapExistingClusterNoWAL`) gets its first hard state from a leader's append or snapshot, whose commit is the leader's, already at least `bootLen` (to check in the proof). **Source (2026-12-10, coordinator-E #84 7592579325):** d4's (T-b) `readyEnterAt_bootCommit.law` (`Spec/go_etcd_io/raft/v3/ReadyBootCommit.lean`, `robust-bootcommit` @ d057bb4a1b, text only): for a boot member every `Ready`'s hard state is zero or has `Commit ≥ bootLen`; with the `wal.Unsaved` guard it gives `walSavesBoot bootLen` (#84 7592500021, `nonissues/etcd-fork-catchup-partial-boot-confstate`). No raftState-form law (retracted). Case (B)'s (i) takes `bootLen ≤ c0` as an explicit hypothesis of the slot-level lemma; producing `walSavesBoot bootLen` from the law is separate work. | M5 bootfix |
| S0 reshape (2026-12-10, coordinator-E #84 7581368028): `compArmII` (arm (ii)'s WAL side: opened with the per-prefix tie over the current history, or closed with the boot read's tie and the slot's handle quarter), `compArmCreated` (arm (iii′)), `walUnbornH` (finding 12), `walHdlQ` (R3) | `compSrvCrash.law`, `compSrvBorn.law`, `compCrashPreRaft.law`, `compSWAlloc.law`, `memBootFK.law`, `walBootR.law`, `memBootR.law` | law text; S0a (a concrete `srvK` meeting them) is the gate's next step |
| `I_comp_lawsPK1` (CompPKLinked; M5 W1, #92 item 3, etcd-grove-d4 2026-12-10; linking: applies the linked `proto.wp_MarshalBootConfChange`) | Results (a root) | `I_comp_lawsPK` at `walA := compWalAOf (memberCfgD d i).DataDir'`, with `hWAF` (`compWalA_first_holds`), `hWA` (`compWalA_crash_holds`), `hR` (`rnDurK_crash_law_holds`, InvWalCrashLaws) and `hm` (`bootMarshal_of_spec` at `proto.wp_MarshalBootConfChange` and `StartOk`'s `BootFacts.wire`, as `I_slot_boot`) discharged. Still hypotheses: `hW`, `hD`, `hM`, `hSC`, `hSCF`, `hBt`, `hBtF`, `hSWA`, `hS`, `hKB`, `hSB` (and, once item 4 merges, `hPC`/`hnn`); per-hypothesis status in `/shared/tmp/etcd-grove-d4/m5bulk/SKETCH.md` (#92 7579309016). No new `sorry`, no axiom |
| `etcdBootCOff_comp`, `CompPKArgs`, `CompPKLaws`, `I_comp_lawsPK2` (CompThmALinked; M5 W5, etcd-grove-d4 2026-12-10) | Results (a root) | **theorem A over the component realization at the member custody**: `etcdBootCOff_R` at `I := I_compD … ((A π boot c i).P d i)`, for per-member arguments `A : … → CompPKArgs` (`Wc`, `Dc`, `cl`, `rows`, `Bt`, `BtF`, `srvK`, `SW`, `SW'`; `walA` fixed) at which `CompPKLaws` holds (`I_comp_lawsPK1`'s remaining hypotheses, word for word). `#print axioms`: `etcdBootCOff_R`'s 107 plus `sorryAx` (CompLaws' named holes), nothing else. **A tracked root, never a top-level statement** (coordinator-E #84 7577997767); theorem A's own statement moves only when every `CompPKLaws` field is discharged at concrete arguments (M5's last step). **`CompPKLaws` has no model yet**: as quantified, `compSrvCrash`/`compSrvBorn` are unsatisfiable and `compSWAlloc` contradicts the crash law (theorem-A review, #92 7580989515, findings 2-4), so the root may hold vacuously; a satisfiability witness waits on S0's reshaping of the slot |
| `compSWAlloc.law srvK SW` (RestartComp:465; P-C6, M5 custody law beside `compSrvCrash.law`, coordinator 2026-12-09) | `memBootFK_compPK` (RestartGlue) → `I_comp_lawsPK` (a hypothesis) | a law on `compPK`'s parameters: at a first start's boot, a fresh `γs` with the keep slot `srvK L N γs` at its "before `newRaftNode`" arm, `token γs` and code's writer `SW L γs`, under `⊤∖memberRobustN`. Satisfiable at the `srvK`/`SW` M5 builds iff the slot's own allocation (the main tree's keep slot before `newRaftNode`, `srvFirstPend`'s arm, SrvKeep.lean:510-525) is an update with no premise. **none yet**. Owner: M5 (whoever proves `specCaseComp (compK)`, with `compSrvCrash.law`) |
| W1's removal window: `dataWinTie`, `freshTie_crashW`, `dataFirstLife`'s window arm, `dataCarryWin`/`dataCarryAt`, `dataCarryWin_norm` (DataRep, DataCrash; H7-d11 2026-12-09, robust-w1-d11) | `dataBody_crash_first` (proved, through `dataCarry_first`/`dataCarryWin_of`); `dataCarryWin_norm`: no caller (`I_comp_crash`, `sorry`) | **`dataWin_crash_witness`** (Witness.lean): at every not-pending phase and stage it admits, the window's state meets `dataWinTie`, both crash outcomes (`db` gone, `db` back at `D`) occur and each keeps a stage at which `phaseOk` holds; the next boot's removal runs again from either. The window's producer: `dataRmAU`/`dataFirst_rmLend` (BtFDataDefs; H7-data2 2026-12-09, in `dataRemoveF_holds`), its close `dataCloseRm` |
| `wal.ValidSnapshotEntries.tornLawF.law` (WalFreshOps; **PROVED**, `tornLawF_holds`, `WalFreshTornF.lean`, from VSE's spec; amended #92 D22/P22 2026-12-10, ledger "`tornLawF.law` amended and proved") | the VSE fact for `walTornF.law`'s `haveBackend` (D11 helper), not yet wired | **proved.** At area D's files (`walFilesFactsC id cid σ []`, `d.cut = 0`, over lent rows) with the directory's pre-crash history `walPreH a.dir H0` holding at most a lone snapshot record (`snapLone H0`, #92 D22 local form 2026-12-11; was `walNoSnapH H0`, false of Go at `SaveSnapshot`'s write-before-sync window), VSE errs or returns only the base pair. The D22 premises: without a fact of `H0`, VSE's torn arm admits a torn `snap i` committed by a torn state (`H0 = [Save(c ≥ i), SaveSnapshot(i)]`). The WAL layer exports the new generation's `walPreH` (`walPreH_crash`: the old history, `[]`, or the old element; (A'), `PreTie` over every layout). **Open: the producer**, area D's representation carrying `walPreH ∗ ⌜snapLone H0⌝`; its source is built: raft's `SnapLoneK` (`HistOkK`) gives the crash callback `⌜n = 0 → snapLone Hs⌝`, and `walHistH_preH_crash`/`walFilesK_nil_crash_pre` carry it to the new generation's `walPreH`. The retracted general form: `logs/h7/vse-wo/scope.md`. Owner: M5 |
| `walUnsavedLensF.law` (MR11's text, l2 88b76ba9a5) and the `walWu` instance (BtFWalOps; H7-discard2 2026-12-09; ledger "`walUnsavedLensF'.law` and `walWu` keeping code's Unsaved-time witness") | producer: `walUnsavedF_holds` (proved: `walWu` from `walWt` at `Unsaved`'s `(true, nil)`); consumer: the data helper's `dataRemoveF.law`, and `walDiscardF_holds` (`Wu`'s pin) | **the walWu instance**: `walUnsavedLensF_holds` proves the lens at `walWu`, and `walWu` is reached at a real first start: `walExistF_holds` gives `walWt` at `Exist`'s `true` and `walUnsavedF_holds` gives `walWu` at `(true, nil)`, both from the real specs (`wal.Exist.spec`, `wal.Unsaved.spec`) |
| `walDiscardF.law` (MR11's text, l2 88b76ba9a5; fix (i): `Fd` only on success, errors `fmtErrorOk`; H7-discard2 2026-12-09; ledger "#92 H7-discard2: `walDiscardF'.law` and `walDiscDirtyF.law`") | producer: `walDiscardF_holds` (proved from `wal.Discard.spec` and `walDiscDirtyF.law`); consumer: `BtF`'s `hDis'` (`bootFirstS_holds`) | **the walWu instance**: `walWu` is reached at a real first start (`walUnsavedF_holds`). The success arm's state is the checked pin at `.none`, as `walExistF.law`'s `false` arm. `Fd` and `btfDiscUpd X Fd` are `BtF`'s (`dataDiscardUpdF.law`) |
| `walDiscDirtyF.law` (BtFWalOps; **proved**: `walDiscDirtyF_holds`, BtFWalDirty; H7-tornstore 2026-12-09, ruling (a) narrow; was H7-discard2's open hypothesis, ruling (b)) | consumer: `walDiscardF_holds` (`walWu`'s probed arm at `ic.1 ≠ 1`) | proved from the window state (`walDiscAU1D`/`walDiscAU2D`, WalFreshDiscardDirty): `Q₁` is code's witness at the window's checked pin `(i+1, (2, 1))` with `Fd` and the payload's update |
| `walTornDataBridge.law` (BtFWalOps; H7-discard2 2026-12-09 task 3; ledger "H7-discard2 task 3"; **PROVED at the data side's frame** by `walTornDataBridge_holds` (BtFDataDefs; H7-data2 2026-12-09): at `S.Fxh = S.Fxh2 = btfTornFx L` (`walTornBk cfg bkl ∗ L …`, any leftovers `L`), (i) is the identity and (ii) drops `L`; what stays open on the data side is the backend step `hHB`, which must give `btfTornFx L` (no commit bound: option (i), ledger 2026-12-09)) | consumer: `walTornF_holds` (with `walHaveDirW`, `walHaveTornW` over `wp_tornLentG`, and `walWh_vse` over `tornLawF.law` for the data side's backend step `hHB`) | **an instance satisfying it:** `S.Fxh cfg dc cl g γt d bkl := S.Fxh2 cfg dc cl g γt d bkl := walTornBk cfg bkl`; both conjuncts then hold by reflexivity. `walTornBk` is satisfiable at a first start: it is `bootstrapBackend(cfg, true)`'s post at the record `bkl` (the backend record and its snapshot, the metadata backend (no commit bound since H7-data2 2026-12-09, option (i): `wp_filesLentG` guards it by `Pt`), the consistent index and its raft term), with the config flags `ForceNewCluster = UnsafeNoFsync = false` the first start runs under |
| `btfTornOpen.law R0 L` (BtFDataDefs; OPEN named law, a hypothesis, never an axiom; **unproved, not known false**; H7-data2 2026-12-09, H7's ruling option (2); ledger "`walTornBk` shrunk to what precedes the Fatal") | consumer: `walTornHB_of_open` gives `walTornF_holds`' `hHB` (the data side at `Fx0 = btfFx0 R0`, `Fxh = btfTornFx L`, the WAL side at `Wh = Wh1 = walWh`); producer: the `.first` open lend, deferred with DataRestartOpen's D7/D8 work | **a non-trivial instance:** `R0` := code's rows carrying `bootstrapBackend.specRestartAtM`'s pre at the torn first start: `bootCfgOk cfg` (whose last conjunct is the law's `UnsafeNoFsync` premise), the budget and `dbOpensOk`, the whole `db` claim (`fileHolds (backendPathOf dd) D` with `D ≠ ∅`) in a crash-mode open's mode, the snap directory's torn input and revival take; `L := True`. Then the law is `specRestartAtM` (nt = false), with `walWh` lending its torn files (`walTWt`/`walTRows` at `walFresh`, `walStoreLentF`) and getting them back. Its error arm is the law's error; both success arms give `bkl ↦ bk` and `ownSnapCC bk.snapshot'`, i.e. `walTornBk`. The pre is met at a real torn first start: a torn `.made md [] 0` comes from a crash in the pending phase, where `phaseOk` gives a stage `D` with `dbLive D` (so `D ≠ ∅`, the backend file present), and the configuration is `bootFirstS`'s (`Hcok : bootCfgOk cfg`). The precondition is not empty: `walWh` and `btfFx0` both hold at that state |
| The window state of `Discard` on a torn WAL: `walFreshPin`'s third disjunct `⌜walWinTag ic w o⌝` (WalRestart; the checked pin at the tag `(2, 1)`, a `.made md [] 0` state, an unnamed WAL not known clean), `walUnnTornAt` (WalStoreCrash), `walPhC_win`/`walPhC_winView` (WalFreshDiscardDirty); H7-tornstore 2026-12-09, ledger "#92 H7-tornstore" | `walDiscDirtyF_holds` (proved); `walFreshPin_restW` → `walFreshK_rest` (no caller: `I_comp_crash`'s `.fresh`, `sorry`) | **`walDiscAU1D`** is the producer: `Discard`'s rename (`AU₁`) at the located-unsaved phase without clean (`walWu`'s probed arm at `ic.1 ≠ 1`, `.made md [] 0`: area D's torn files, reached from a pending birth's crash, `walRepC_torn_crash`), Go `bootstrap.go:76-99` at etcd `94728676f` (`Exist` true, `Unsaved` `(true, nil)` on the torn record, `removeBackendDurably`, `Discard`) |
| `walNoneT`, `walUnn_crash_none`, `walUnnTornAt_crash` (WalStoreCrash; H7-tornstore, crash lemma (a)); `walNoneU`, `walNoneU_crash`, `walNoneT_split` (#92 tornwin) | `compTornWinRow_crash` (`I_comp_crash`, through `walNoneU_crash`), `memberWal_crashUnnT` (`I_comp_restCrash_fresh`); `walRepCF … .none` is `walNoneT` (#92 tornwin, 2026-12-10). **The boot over it: proved (#92 tornwin stage 2, etcd-grove-d4, 2026-12-10; ledger "#92 tornwin stage 2")**: `walNoneU_split` (`walRepC .none` or `walUnnP`, the unnamed WAL at `.none`), `walUnpinC`'s third disjunct, the probe/pin tag `(2, 0)` (`walProbeC_true20`, `walStoreF_reprobe`; `Exist` pins it, `Unsaved` reprobes it), `walWinTag` and `walDiscDirtyF.law` at `.none` (`walDiscAU1D`/`walDiscAU2D`), the crash row `walUnnP_U`; `I_comp_boot_fresh` over the full `walRepCF_boot`. No spec, axiom or `I_comp_laws` text changed. Superseded text follows | premises: the crash view and the window's `walUnnTornAt` (`walFreshPin_restW` gives it from the window, which `walDiscAU1D` produces). **Open (task (i) of the H7 ruling, 2026-12-09):** `walNoneT` is `walRepC .none` loosened by an unnamed WAL not known clean; `walRepC .none` itself is not loosened. Reachable in Go: the window crashes, the unnamed torn WAL is kept (`walCrash` keeps an unnamed WAL), and at the next boot `Exist` = true, `Unsaved` = `(true, nil)` and `Discard` runs again, at `w = .none`. To do: `walRepC .none`'s loosening, `walRestAt`/`walRestAtN_view`/`walFreshPin` at `.none`, a pin tag for `Exist` on a WAL not known clean, and the `.none` case of `walWu`/`walDiscDirtyF.law`; the gap is inside `I_comp_crash`'s `.fresh` `sorry` until then |
| OPEN item: hTD (`bootFirstG.touchD.law cfg (compLeftAK a dd ∗ S.Fd …)`, `TouchDirAll(DataDir)`) needs a store-side probe lend (H7-data2 2026-12-09; ledger "OPEN item hTD") | none: no `BtFData` instance yet | `TouchDirAll.spec` at `.dir jd`, `N = .except [member]`: code's half from `dataRowC`, the body's half lent per probe step (`osNamesLend jd N ½ (touchOk jd) Ld`, `Ld` code's γdr ½), `dataLeftHA` re-proved at the logged touch, `dataMsTie` unchanged; the same lend proof as hTM's leftover-`member` probe, at `jd`. Owner: H7-data2 after hTM |
| OPEN item: hTM's spine case (`bootFirstG.touchM.law cfg (compLeftAK a dd ∗ S.Fd …) …`, `TouchDirAll(member)`, at code's `dataCodeFS`; #92 gap 4, proving-2 7577585910) | none: no `BtFData` instance yet (its `hFd` gets `dataCodeF`'s spine arm and must route it here) | at a boot from a crash-left `member/snap` (`dataFirstLeft`), `member` exists and code holds the spine and a share of the call permission, not `dataRowC`'s claims: the probe of `member` must be proved over the durable spine's `.only [snap]` claim at `DFrac.discard` and the body's `.except [snap]`-less rows (the crash dropped them, `dataFirstLeft`'s docstring), or `dataFirstLeft` must keep `member`'s `.except [snap]` claim for it. Owner: hSS's author |
| OPEN item: hSS's spine case (`bootFirstG.snap.law`, the snapshot step at a found `member/snap`, at code's `dataCodeFS`; #92 gap 4, proving-2 7577585910) | none: no `BtFData` instance yet | the snapshot step with `member/snap` already made: carve the snapshot directory's invariant from `dataFirstLeft`'s `snapCrash.snapDirRawNA` and the idle's `db` claim, reassemble the call permission at the data directory's key for the open (code's `dataCodeFS` share and the raw rows' shares are existential: `osCallPerm_valid` gives only `q ≤ 1`, #92 7577386498), and move the body to `dataDirs`' row form or keep a `.first` step on `dataFirstLeft`. Owner: hSS's author |
| OPEN item: record only `.touch`/`db` in the raw form (`snapCrash.snapDirRawNA`'s `dirR`; #92 gap 4's second gap, answered by `nonissues/etcd-snapdir-prebirth-leftovers.md`) | hSS's spine case (above) | before the first `Save`, `member/snap` holds at most `.touch`, `db` and the boot's own `tmp*`/`db.tmp*` (which `bootstrap.go:223-266` removes): no `.snap`/`.snap.db` can be there (no `MsgSnap` reaches a member before it answers, and it answers only after `Save`; the Go tests in the nonissue). `dirR` admits any slot, so the snapshot step at a found directory cannot exclude them; the raw form should record it (as `bootSnapPre`'s "only `.touch`/`db`", `dataJsTouchOnly`). Owner: hSS's author |
| DONE (2026-12-10, `DataBootF.lean`, #92 item 4) item: `dataBootF`'s allocation of the data rows in R1's split form (DataRep's `dataDirs` at ½, `dataRowC`; H7-data2 2026-12-09, snap-lend; ledger "snap-lend (hTM, hSS)") | none: no lemma states it; `dataBootF` (unwritten, `memBootFK.law`'s producer of `dataCodeF`) | `dataBootF` must allocate the row's claims halved between the body (`dataDirs`) and code (`dataRowC`), `cd` split at `member` (`.split member _ _`, for hTM's lent `Mkdir`), and establish `dataMsTie jd cd ms` (`dataDirs`' last conjunct). Anything needing it before `dataBootF` exists takes it through a named law with its own witness row here (H7 told first). Owner: `dataBootF`'s author |
- **D7, done (lead's option (1), 2026-12-09).** A born store's backend is live, `dbLive D` (`Abs.lean`: the `meta`
  bucket present; `dbLive_ne : dbLive D → D ≠ ∅`, all `dataBoot_born` uses, to refute the torn `init`). `phaseOk`'s pending
  arm and `freshTie` are at `dbLive` (were `D ≠ ∅`, D1b); the born carry keeps `⌜d'.db = some D ∧ dbLive D⌝`; the born
  bodies keep it (`run o`, `ropen`: `dbLive Dl ∧ dbLive Dc`; `ren j`: `dbLive Dn ∧ dbLive Ds`), and their crash cases,
  `dataBirthCrash` and `dataCarry_born` pass it on; `dataBoot_born` lost its `D ≠ ∅` premise (so `dataBootR.law` is
  dischargeable by it at a generic `P`). Go evidence: ledger "D7". **Producers' obligations (not written yet):**
  (i) the first `Save`'s write (`unsaved → pending`, `phaseOk_firstWrite`): `dbLive D` of the committed backend, from
  `mvcc.NewStore`'s `meta` bucket and `ForceCommit` (`mvcc/kvstore.go:119-125`), the M5 exit criterion above;
  (ii) every commit into a born store (`Save`'s backend commits, `run true`'s `Dl`/`Dc` moves): `dbLive` preserved,
  from "no commit deletes `meta`" (the backend's commit spec must expose bucket deletion, or the server's transactions'
  specs that they delete none: only `TrimClusterFromBackend` deletes a bucket, `cluster`, and nothing calls it);
  (iii) the restart open (`run false → ropen → run true`) and the recovery rename (`ren j`, the received image `Ds`):
  `dbLive` of the image's data, from the image certificate (a snapshot is a backend's copy: `meta` included).

- **D11 (H7-d11, 2026-12-09; ledger "H7-d11").** `dataBodyCrashAt` takes `snapDirKept` only past the backend's move
  (`if ph.preMove then True else …`); `.first`/`.opened` gain `⌜d.snaps = ∅⌝`. Their crash cases cross the snapshot
  directory with `snapDir_crashRaw_at` over `dataKeptW`, built by `dataKeptOnce` from the region crash's returned claim
  halves: `dataLeftHA` at `K = True` (`dataLeftHA_all`) pins the current `member`/`snap` to the row's `jm`/`js`
  (no remove-and-recreate can leave another directory there), read off the shared history by `osClaims_valAll`
  (`namesOf_valAfter_all`: `valAfter` at every entry kept is the current entry). No law, no `sorry`. Also: `DataG.γdr`
  (per generation, `dataDirs` at `½`), `dataDbFirst`'s `γk` at `½`, `dataCodeF` (code's halves at `first`, P-C6).

- **item (5) (H7-d11, 2026-12-09; ledger "H7-d11").** One authority on raft's snapshot map `c.γd = C.γ.snapLoc id`:
  `compX.unborn` keeps `ghostMapAuth γd 1 ∅`; `dataSnapsB … false` and `dataSnapsC`'s not-made arm hold none. Witness
  `CompRealize.compX_unborn_snapsB` (both from one allocation). **Hand-off, open (lead's ruling):** the authority must
  leave the not-born arm when the snapshot directory's invariant is allocated (`dataSnapsB … true`'s pinned handle,
  `snapDirInvK`/`bodyG` hold `ghostMapAuth γd 1 E`), which is before birth (`.opened`; `.first` from `member/snap`'s
  `Mkdir`), not at birth. Options: (a) `compX.unborn`'s map as `ghostMapAuth γd 1 ∅ ∨ <made receipt>`, a not-born crash
  taking it back from `snapDir_crashRaw_at`'s raw form (needs `E = ∅` before birth: no `SaveDBFrom` before birth);
  (b) the main tree's route (`srvFirstPend`: `snapDirKeep` allocated at `γi`'s shot): a made-but-unpinned arm of
  `dataSnapsB` before birth, the handle allocated at birth from `memberInvR`'s not-born arm (changes `.opened`'s arm and
  D11's `.first` made case). No proved step takes the authority today, so nothing depends on the choice yet.

### M4 Bt-DATA's requests D8-D10 (n2os, 2026-12-09; proving-2's "D7-D9", branch `robust-m4-bt-data2` `538e34ea06`)

- **D8, code's share of `db`'s name.** The body's `dataDbName J i0` (`move`, `run o`, `ropen`) and `dataRenName`
  (`ren j`) hold half the claim (`srvRowShare`) with the crash promise; the other half is code's, `nameAtFQJ
  (backendPathOf c.dd) srvRowShare i0 J`, the input of `fileutil.Exist`, `newFileM`, `bkRecParts`' `bPathQ` and
  `fileAtID`. At rest the idle holds the whole claim with its entry (`dataDbNameW`) and the snapshot directory's call
  share (`dataSnapCall`: `osInv`, a share of `osCallPerm` at `callKey c.R (snapDirOf c.dd)`, `RootsOk`, `PathFits`,
  the path `dd/member/snap`), which `dataSnapOpen` splits off the crash handler's whole permission (half; the other half
  to the snapshot directory's invariant). `dataBoot_born` exports code's half: `∃ J i0, onFs (nameAtFQJ (backendPathOf
  c.dd) srvRowShare i0 J)` (`dataDbName_share`; the path from the durable spine, `osSpineDur_spine`). The tie of this
  `(J, i0)` to the body's is D9's view. Ledger "D8".
- **D9, a visible view.** `DataG.γv`, the store's view `DataView := DataPh × Ino × Ino` in halves (`dataView g v`,
  `ghostVar ½`; `dataView_agree`, `dataView_update`). The body's half is in every arm: `dataDbFirst` (`(first, _, _)`),
  `dataDbOpened` (`(opened, _, i0)`), and beside the name's half in `dataDbNameV g ph J i0` (`moved`, `run o`, `ropen`:
  `(ph, J, i0)`) and `dataRenNameV g j J i0 is` (`ren j`: `(ren j, J, is)`, the renamed inode). `dataBoot_born` gives
  the client `dataView g (run false, J, i0)` with code's `nameAtFQJ … i0 J` at the same `(J, i0)`; a client step opens
  the store, agrees with the body's half (arm and `(J, i0)`), and moves both halves with the body
  (`dataRunOpen_split`'s continuation takes the body's half at `(run true, J, i0)`). `γk` left `run o`/`ropen` (D5's
  pin at `some i0` was unmeetable after a recovery rename). Ledger "D9".

## M4 Bt-WAL (branch `robust-m4-bt-wal2/2026-12-09`): the synced mark from the closed arm; the probes at the store

No `sorry`, no `axiom`; defs tier; built on the VM.
- (1) `walStoreR_handle`, `walStoreR_openStep`, `openWALFromSnapshot.wp_storeR`, `bootstrapWALFromSnapshot.wp_storeR`
  no longer take the synced mark `walSyncedLb a.dir o.iw |o.Hs|`: `walStoreR_handle` reads it from `walClosedK`'s closed
  arm (walarm step 1); the composites' `Sl` is the store alone (`hlent := walStoreR_lent …`). On top of walarm step 2
  (the handle step returns `walHistH h (walRestartHist o.Hs) true`).
- (2) `robust/WalRestartProbes.lean`: `walClosedRows_at a o σ (hσ : walRead o.Hs = some σ) (hc : 0 < σ.commit)`, the
  lens fact `walRowAt (walClosedRows a) a o.iw o` (any drop bit; `0 < σ.commit` is `walFilesFactsC_not_blank`'s, from the
  restart contract's `0 < bootLen ≤ σ.commit`); `wal.Exist.wp_storeR` (`true`), `wal.Unsaved.wp_storeR` (`false`),
  `bootstrapWalDirWriteable.wp_storeR`: the `.wp_filesLent` forms at `walStoreR_lent`'s lens, pre
  `walRW γw γk γhw o ∗ walStore walStoreN γw (walRepR a γk γhw) tok ∗ walFilesH a ∗ walAreaHeld a qp` (plus the package
  init, `zapLoggerOk lg` for `Unsaved`), code's witness back at `o`.
- (3) `robust/WalRestartLens.lean`: `bootRestartG.lens_storeR` (CORE's `bootRestartG.lens` at the store: `Wt := walRW`,
  `RowsT := walClosedRows a`, `RowsP := True`, `Sl :=` the store, `o0 = o`, `o1 = o.drop`, ids `o.ic`; `PostW :=
  bootWalPostG … (walRestartPostH γw γhw tok o md)`, `walRestartPostH` = `walHdlS`, the pinned inc/md, the store at
  `walRep h`, the caller's half at `o.drop.w`, `walHistH h (walRestartHist o.Hs) true`). Premises: `o.w` saved, `o.dr =
  false`, `walRead o.Hs = some σ`, `0 < σ.commit`, `walReadFacts σ`, `a.dir = cfg.DedicatedWALDir'`, `walHandleStepK.law`.
  `hnp` is `walClosed_newestPair` (pure, from `walFilesFacts_base_cut0`).
- (4, after P-C3 bc28fb4651) `walStoreR_handle` and the composites take `walAreaInv a` (persistent, beside the store,
  P-C3's) but not the synced mark; the lens's `Sl` is `walStore … ∗ walAreaInv a`; `walRestartPostH` gains the run's
  `srvWalKeep h` (the area's crash token, handed over from `walClosedK`). `walClosedRows_at` carries the token through.

## M4 Bt-CORE (branch `robust-m4-bt-core/2026-12-09`): `bootstrap`'s restart branch over a generic lens, `BootRestartG.lean`

Defs tier. `bootstrap.wp_restartKeptG` and `bootstrap.wp_restartRecoverG`: `bootstrapCrashContractK`'s two cases with
the keep slot's rows replaced by any WAL lens (`bootRestartG.lens`: `hlent`, `walRowAt`/`walRowUnl` at `o0`, the drop
`o0 ≤ o1`, the newest pair `hnp`, the handle step `hstep` at a result `PostW` that `hPostW` reads as
`bootWalPostG … PostH`) and `bootstrapBackend.specRestartAtM` (`hBack`) at generic mode parameters (`Fx md0 i0 Qu0
Qc0 Qs Kp c2 s2 bmJ QuJ QcJ QrJ`), its laws in the pre; the WAL files form `bootFwL Wt Sl o0` ignores the open's
frame (lead's decision). The record's path row comes from a path law (`bootPathLaw … Qk`, returned in the post). Crash mode only (`hmd0`, `hbmJ`: the opens' tags their inodes), posts at `some i0`/`some i1`.
Both proved (no `sorry`, no `axiom`; built on the VM, 2026-12-09). Open hypothesis: the torn tail on the
lent files `bootRestartG.tornTail.law` (when `nt` is false), the WAL helper's at the store. The post has no torn
revival disjunct (R15b): `specRestartAtM`'s torn arm holds no backend rows, so it cannot build `bootOkRK`.

## M4 Bt-DATA (branch `robust-m4-bt-data2/2026-12-09`): the data store's `specRestartAtM` instance, `DataRestartOpen.lean`

Defs tier, no `axiom`. `lake build` of the module passes on the VM, over `robust-m4` `e931d48044` and data5 `0f12dfbfbb`.
Statements: `/shared/tmp/ps2/m4/bt/data.md`, which has a "D8/D9 round" section.

- **The instance:** `md0 := dataMd … γo`, `Fx := dataFx`, `Qu0 := dataQu0`, `Qc0 = Qs := dataQc0`, `Kp := dataKp`,
  `c2 := srvRowShare`, `s2 := some srvRowShare`, `bmJ := dataMd … γo1`, `QuJ`/`QcJ`/`QrJ := dataQuJ`/`dataQcJ`/`dataQrJ`.
- **The bundle:** `dataRestartModes`, built by `dataRestartModes_of`.
- **The path laws:** at `Qk := dataKeptK`/`dataRecK`.
- **The view (D9):**
  - `dataClientR` holds it at `(.run false, J, i0)`;
  - `dataROpenW` and `dataKeptK` at `(.ropen γo, J, i0)` (D9b);
  - `dataRunC` at `(.run true, J, i0)`.

**Proved:**
- the modes and laws: `dataMd_tagOf`, `kbIcLaw_dataKB`, `dataIcLaw`, `dataFx_exist`, `dataStop`;
- the first open: `dataOpen0_of`, `dataOpenGlue` (the store's step `run false → ropen` inside `newFileM`'s `osAUnc`,
  the record's pin registered; premise `hfs`: the program has the file extension), `dataOpen0`;
- the path laws: `dataBPathQ`, `dataPathLaw0`, `dataPathLawJ`;
- the bundle and posts: `dataPostRec` (over `dataPostRun`), `srvRowShare_fracRest`, `dataRestartModes_of`;
- the body steps:
  - `dataBody_view`: every arm's half of the view;
  - `dataStore_viewStep`: a body step through the store at `⊤`, at the client's view;
  - `dataBody_ropen_run`: the body side of `dataOpenDone_step`.

**`sorry`s:**
- `dataRecLaw`: **proved** (DATA-REC, 2026-12-09, over D12′): `dataRen_step` (`ropen → ren j`, the rename's
  `renStep` update: `cmtKc_take` of the stale open's file and payload, `γdb` whole at `(D, Ds)`), `dataRen_done`
  (`ren j → run false` at `dataRecD d j`, the first opening of the second open's update, `osAUnc_preStep`), `dataRecOpen`
  (the second `newFileM`, `dataOpen0G`/`dataOpenGlueG` at `(dataRecD d j, J, is, Ds, γo1)`). Its `sorry`
  `dataBkROpen_tok` is **proved** since D9b (n2os, merge of l2 `7f72b17de4`): the view is `(.ropen γo, J, i0)` and the
  arm `dataBkROpen g i0 γo`, so the token is its projection.
- (D13 (1a), applied by H7 for proving-2, 2026-12-09; ledger "D13") **The recovery keyed by the image registry**:
  `dataRecoverAbs d Ds`/`dataRecD d Ds` (`DataRestart.lean`, `DataRestartOpen.lean`) take the renamed image's data `Ds`,
  not `j` through `d.snaps`; the `j`↔`Ds` tie is the persistent `dataRegAt c j Ds := ghostMapElem c.γs j □ Ds` (the
  snapshot take's `dataImg` fragment), a premise of `dataRen_step`/`dataRecLaw`/`dataRestartModes_of` beside
  `dataKBRen`, kept in the rename's output `dataQrJ`; the second open's frames (`dataQuJ`, `dataQcJ`), `dataRecK` and
  `dataPostRec` bind `Ds` without it (their conversions take no resource). `BootRestartComp`'s
  `bootRestartS.recover` takes `dataRegAt dc j Ds` in the pre in place of `d.snaps !! j = some Ds`.
- `dataPostRun`: its inner D9b `sorry` is gone (D9b): `dataBody_ropen_run` takes `token γo` from the body's arm at the
  agreed view `(.ropen γo, J, i0)`.
- `dataKBStep.law`: **a theorem** since D10, `dataKBStep_holds` (see "D10" below). Was refutable (H7-dataB F1, ledger
  "`dataKBStep.law` is refutable"), which left `bootRestartS_holds` vacuous; D10 makes `dataOpenIn`'s KB part
  producible from the client's laws. `bootRestartS_holds` stays unwired until D10's `dataRen_step` item (the open `hTie`) is settled
  (below, "D10": OPEN, R1/B1).

## M4 Bt-ASM (branch `robust-m4-bt-asm/2026-12-09`): `compK`'s `Bt` over the stores, `BootRestartComp.lean`

Defs tier, no `sorry` of its own, no `axiom`; `lake build` of the module passes on the VM. `bootRestartS R cfg U γ id N
dir w := bootRestartS.kept … ∗ bootRestartS.recover …` (`bootstrapCrashContractK`'s two cases with the slot's rows
replaced by the WAL store `walStore walStoreN γw (walRepR a γk γhw) (token γtw)` with `walAreaInv a`, code's witness
`walRW γw γk γhw o`, and the data client's side `dataClientR`/`dataOpenIn`/`dataKp`; the stores' names bound inside the
`□ ∀`), and `bootRestartS_holds hC hStep hEx hBack : bootRestartK.law (fun … => bootRestartS …)`, from
`bootstrap.wp_restartKeptG`/`wp_restartRecoverG` at `bootRestartG.lens_storeR` (nt = true, take vacuous) and DATA's
modes. Hypotheses: `bootRestartG.callees`, `walHandleStepK.law`, `existNamed.law`, `bootRestartS.backend.law`
(`specRestartAtM` at `bootFwL` of the store). It reaches DATA's `sorry`s (`dataOpenGlue`, `dataRecLaw`, D9b).
Open for the lead (`/shared/tmp/ps2/m4/bt/asm.md`): `compKeepX`/`compCodeX`'s WAL rep is `RP.Rw … ∗ compWalLife …`, the
lens's is `walRepR` exactly; `hBack` needs `recoverSnapshot.specAtM` at `bootFwL`; P-C4 (what `compK.dir` must hold).
- **D12' (2026-12-09).** One payload pair `γdb` per generation, accounted for in every arm: half in the open arms,
  whole in `first` and `ren j` (the old payload and file taken back at the rename's update, `cmtKc_take` with `ropen`'s
  token), half in `run false`'s `dataBkClosed`. `dataBody_noPayload`: a payload half at `first`/`ren` is refuted. The
  producer of `first` (`dataBootF`) allocates `γdb` whole; `dataRecLaw`'s rename update supplies `ren`'s. Ledger "D12'".

## M4 P-C6 (branch `robust-m4-bt-fresh/2026-12-09`): `compK`'s `.fresh` arm, `RestartComp.lean`/`RestartGlue.lean`

Defs tier, no `sorry`, no `axiom`. `compK c n rows Bt BtF SW SW'` (new: the data store's names `c : DataN`, which
`compPK` takes from `N.c`; the first-start contract `BtF`). `dir … (.fresh cs)` is `memBootFK.law`'s rows (ef7e1c715a)
one to one: `compLeftAK n.a c.dd ∗ nodeBoot γ.cl srvClusterN γ.vs cs id ∗ nodeVacant γ.cl id ∗
memStorRegAuth ∅ ∗ (∃ w, walRWF n.γw n.γk n.γhw w none) ∗ dataCodeF c n.g ∗ SW n.γs` (proving-3's rulings 7561178370:
no `raftState init`/`snap.dirFresh`, the WAL crash token in the store's fresh arm; the data directory's claims in
`dataCodeF`). `boot … (.fresh cs) := BtF …`, `bootFirstK.law BtF` (hypothesis, `bootRestartK.law`'s
twin). Proved: `memBootFK_compPK` (over the new hypothesis `compSWAlloc.law srvK SW`: the keep slot allocated with its
token and code's writer), and `newServerR_of_specCaseComp` rethreaded. Notes: `/shared/tmp/ps2/m4/bt/fresh.md`.

## M4 Bt-WAL3 (branch `robust-m4-bt-wal2/2026-12-09`, round 2): the store's extra body; `ValidSnapshotEntries` over lent rows

No `sorry`, no `axiom`; defs tier; `lake build` of `WalRestartVse`, `WalRestartLens`, `BootRestartComp` passes on the VM.
Statements: `/shared/tmp/ps2/m4/bt/wal.md`, "Round 2".
- (a) The restart store's representation is `fun w => walRepR a γk γhw w ∗ X w` (`X` timeless, `walDropStable X`: kept by
  `walAbsDrop`; `compWalLife_dropStable` in `BootRestartComp.lean`), after the handle `fun w => walRep h w ∗ X w`; rows
  `walClosedRowsX a X`. All of `walStoreR_lent`, the `.wp_storeR` ops and probes, `walStoreR_handle`/`openStep`,
  `walOpenPost`, `walRestartPostH`, `bootRestartG.lens_storeR`, `bootRestartS` (binding `X`) restated; the old names
  replaced. Covers `walRepR`'s fresh arm (walarm 605e0dca0a, merged).
- (b) `robust/WalRestartVse.lean`: `wal.ValidSnapshotEntries.wp_filesLent` (generic lens, the spec's post verbatim,
  torn arm included), `bootFwLP` (`bootFwL` pinned at the lens's `a id cid σ Hs` and not torn),
  `wal.ValidSnapshotEntries.specFilesAt_lent`/`specFilesAt_storeR` (`specFilesAt true` at `bootFwLP`), and
  `bootRestartG.backendP_of` (`specRestartAtM true` at `bootFwLP`, the callee laws as hypotheses).
  **`bootRestartS.backend.law` as stated (at `bootFwL`, `nt = true`) is not provable**: `bootFwL` ignores `σ` (which
  `specRestartAtM` quantifies), and the store's closed rows give no `□ (walTornI … -∗ False)` (a crash can tear).
  For the lead: CORE's `bootFwL` must pin (as `bootFwLP`), and the store instance needs `nt = false` with the torn law
  (as B4-R's `CrashContractK`) or a not-torn fact in `walClosedK`.
- (round 2b, 4e7282dfbc; lead's decision (1)) `bootFwL` (`BootRestartG.lean`, now WAL3's) pins the lens's `a id cid σ
  Hs`; `bootFwLP` is gone. `lens_storeR` takes a persistent extra `Sx` in `Sl`. `bootRestartS.backend.law` is at the
  pinned form with `Sl := store ∗ walAreaInv a ∗ walNotTorn a o.iw`, and is proved by `bootRestartS.backend_of` (the
  callee laws are hypotheses). **Open gap:** `bootRestartS`'s pre takes `walNotTorn a o.iw`, which no store gives.
  Torn files are reachable in the model (`notes/axiom-review/w1-typebytes-design.md` §29, §3). From them `bootstrap`
  `Fatal`s: `ReadAll` fails at the `Type`-0 record, as `bootstrapWALFromSnapshot.specTorn` shows (proved). So the
  `nt = false` route needs only two things: a lent `tornLaw` (`?` law) for `Tk := snapSaved`, and `tornTail.law` at
  the store, which is the lent `specTorn` and should be provable.
- (round 2c; lead's decision (2): `nt = false`) Done. No `sorry`, no `axiom`. `lens_storeR`'s `Sx` and `walNotTorn` are
  gone; `bootRestartS`'s pre no longer takes a not-torn fact.
  * **OPEN LAW `wal.ValidSnapshotEntries.tornLawL.law`** (`WalRestartVse.lean`; a hypothesis of
    `bootRestartS.backend_of`, never an axiom). The lent analogue, clause for clause, of the server's
    `wal.ValidSnapshotEntries.tornLaw` (`Spec/.../etcdserver/ValidSnapshotEntriesTorn.lean`), with `walFilesRT`
    replaced by `walFilesH ∗ Wt o ∗ srvFilesLent …` whose rows read `walFilesRT`'s facts (`walRowUnl … (walFilesFactsC
    id cid σ Hs ∧ cut = 0 ∧ pur = 0)`). Status of the original: **a hypothesis**, neither proved nor an axiom. It is
    `variable (h_tornLaw …)` of the server's `Link.lean` (line 4524), so it is a premise of the linked results. It was
    reviewed in `notes/axiom-review/tornlaw-vse.md` (approved, etcd-grove-03 #50 7372357657); the redesign that would
    prove it is `notes/vse-torn-post.md`. Evidence: etcd's write order. rafthttp's `SaveDBFrom` (`.snap.db`) comes
    before raft's `SaveSnap` (the WAL snapshot record). The apply thread's `KV().Commit()` comes before
    `CreateSnapshot`/`SaveSnap`. `ReleaseSnapDBs` removes only dbs below a synced snapshot's index.
  * **`wal.ValidSnapshotEntries.tornLawF.law`, PROVED** (`tornLawF_holds`, `WalFreshTornF.lean`; amended #92 D22/P22,
    2026-12-10). The fresh store's analogue of `tornLawL` at area D's files (durable history `[]`, nothing cut, the
    pre-crash history `walPreH` with at most a lone snapshot record, `snapLone`, #92 D22 local form 2026-12-11): VSE errs or
    returns only index-0 pairs. Its producer (area D carrying `snapLone`) is open; see its row under "Non-vacuity witnesses".
  * Files forms: `Fw := bootFwL (walRW …) (store ∗ walAreaInv a) o a o.ic σ o.Hs`, `FwT := bootFwT …` (the same with
    `walTornI a.dir o.iw`), `Ph := snapDirInvB (snapDirOf dd) γd img Rm`, `Tk := snapSaved γd`.
    `specFilesAt_lentT`/`specFilesAt_storeR` and `bootRestartG.backend_ofS` give `specRestartAtM false`.
  * `bootRestartG.tornTail_storeR`: CORE's `tornTail.law` at the store, **proved** (`openWALFromSnapshot.wp_storeR` with
    the torn disjunct, and `walFilesFacts_base_read`). So `bootstrap` never returns on a revival above the base.
  * `bootRestartS.kept`/`.recover`: `nt = false`, `X := Unit`, Ph/Tk as above. The pre takes the revival's take
    `bootRevTake …` (`specRestartAtM`'s take, word for word). (Superseded by "M4 Bt-REV" below: the take is proved,
    `dataRevTake`, and both cases take the recovery's real parameters.) The kept case also takes `storage.snapOpensOk`
    (CORE's `Hsot`).

## M4 Bt-REV (branch `robust-m4-rev/2026-12-09`): the revival's take, `dataRevTake` (D13), `BootRestartComp.lean`

No `sorry`, no `axiom`; defs tier; `lake build` of `BootRestartComp` passes on the VM (`#print axioms`
`bootRestartS_holds`, `dataRevTake`: `propext`, `Classical.choice`, `Quot.sound`). Nothing imports the module.
- **`dataRevTake`** (proved) gives `bootRevTake` at the recovery's parameters (`Kp := dataKp … γo1`, `bmJ := dataMd … γo1`,
  `dataQuJ`/`dataQcJ`/`dataQrJ`): `snapDir_take` at the snapshot directory's bare handle (as D13 (2)'s `dataSnapTake`,
  whose `snapHandle` is only a wrapper of it) with the counter `γm` (`snapRmM_take`, as `srvSnapTake`: refuted at
  `cn ≤ j`, raised to `j + 1`), `dataImgG_parts` (`dataRegAt` and `cl.imgC`), `srvImageM_meta` (meta keys, committed
  pair), `dataImgRec_of_srvImageM` (`dataImgRec.law` at `srvImageM`, `CompLaws`' witness at any `HeapGS`: `dbLive Dj`,
  `cl.idx Dj = j`, `j ≠ 0` from `j > i`), then `dataRecLaw` at `(j, Dj)`; `cl.idx D ≤ i` from the backend's meta keys
  (`imageRestAt`'s in the kept case, `metaIs D (i, _)` in the recover case).
- **`bootRestartS`'s pre, both cases** (the contract `Bt` only; `compK` takes it as a parameter, so no other statement
  moves): the conjunct `bootRevTake …` is gone, replaced by
  * the snapshot directory at the data store's images and removal facts: `snapDirPre … γd (dataImgG dc cl g)
    (dataRmG cl g)` (was `(srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1))`; the post's `snapDirInvH` likewise).
    The take must yield `dataRegAt` (the `γs` registry), which only the data store's image gives; one directory, one
    invariant (a second over the same `γd` would be the `snapDir_alloc` mistake, `rafthttp/Net.lean`);
  * `walBornG g.γbn` (persistent): `dataRmG`'s guard, for the counter's update. The custody supplies it from
    `walBootR.law`'s post (`walStoreR_alloc` mints it; `RestartComp.lean`:104), part of P-C4's rows;
  * `dataKBRev cl D i σ.base.index'` (**new named conjunct**, persistent, below);
  * the pure premise `dataClAt cl γ γm` (**new**): `(∀ j Dj, cl.imgC j Dj = srvImageM γ j Dj) ∧ (∀ Dj, cl.idx Dj =
    uint.nat (metaIdxOf Dj)) ∧ (∀ j, cl.RmC j = monoNatLbOwn γm (uint.nat j + 1))`, the client's fields as `DataCl`
    documents them and `dataImgRec_srvImageM` assumes (M5 instantiates `cl` so). With it `dataImgRec.law` is proved, not
    a hypothesis.
  The kept case also binds the recovery open's `IC1 Out1 gic1 gout1 γo1` and takes `dataKp … γo1` and its certificate
  law `□ ∀ i, bootIcLaw … (.crash i cl.KBc IC1 Out1 gic1 gout1 γo1 …)` (as the recover case): its revival parameters
  are real (a torn WAL reaches the take there, `nt = false`).
- **OPEN (member-level, M5): `dataKBRev`** := `□ ∀ j Dj, ⌜uint.Z i < uint.Z j ∧ uint.Z b < uint.Z j⌝ -∗ cl.imgC j Dj -∗
  dataKBRen cl D Dj`, the data analogue of `CrashContractK`'s `srvRevLaw` (also undischarged). Reason: `dataKBRen`
  needs `srvKBWF_move` with the persisted-index floor's lower bound `monoNatLbOwn γq (metaIdxOf Dj)` (D13 (3),
  7563080285; `srvBkRow_renameStep`), and the restart branch holds neither `γq` nor the payload's names (`cl` is
  abstract). Its discharge needs the floor's bound at every revived image's index, as `srvRevLaw`'s does.
- Unchanged: the recover case's `dataKBRen cl D Ds ∗ dataRegAt dc j Ds` for the received image (the take does not give
  them: it is not taken there, `Ds` comes from the WAL snapshot's open).
- **OPEN (gap (L), coordinator 2026-12-09, H7-restcrash): a crash between a revival's take and its durable rename (WAL
  snapshot `j` > the backend's index) leaves the next boot unproved; needs a crash-aware `OpenSnapshotBackend.spec`
  (M′).** From the take to the rename's directory sync the snapshot's file is code's, whole (`storage.snapHeld`, which
  `OpenSnapshotBackend.spec` takes whole, `renStep … none`; the source name's claim stays code's after the commit,
  `renFileOut`), so a crash in the window leaves `<j>.snap.db` (when the rename did not survive) owned by nothing, its
  contents unrelated to `Dj` (no persistent content fact: `fileHoldsMDurS`, `Spec/go_etcd_io/bbolt/ApiCrash.lean:456`,
  is exclusive `osMeta`/`osBytes` with a persistent receipt about bytes only), with `j` removed (`Rm j`, the take-time
  raise). Not a law: the gap is recorded, not assumed. (M′): the take hands the file's holds and the source claim to a
  crash-borne invariant, the rename's update taking them from it (`renStep … s1 = some q`); a change to theorem A's
  cone, to be raised with coordinator-E for both trees.
  (H7-restcrash, ruled (ii′) by the coordinator 2026-12-09) In the proof the gap is the IProp premise
  **`gapL_revLost c g`** (`robust/DataRep.lean`: the generation's take mark at `j` gives the index floor's lower bound
  at `j`, i.e. the rename is durable), which `dataBodyCrashAt` takes and the comp crash lemmas (`compCrash_data`,
  `compCrash_dataF`, `compCrash_dataClosed`, `compCrash_dataLeftF`, `compCrash_dataLeftM`, `compCrash_born`) pass up,
  unconsumed, to `I_comp_crash`'s existing `sorry` (CompLaws.lean, its comment). FALSE in reachable runs; never
  discharged. Not a law: no witness row. ((i′), the premise on `dataBoot_born`, was refused: its only caller is the
  sorry-free witness `Witness.dataBirth_boot`.) **Retired by M′ C3 (2026-12-10):** the crash weakens `dataRmG` from
  the floor's take state (none: the floor's take half refutes the mark; lent or the lent rename lost: the index revived
  into the snapshot directory; done or the rename kept: the counter past it), so `gapL_revLost` and `hgap` are gone.
- **(M′) PAUSED (coordinator 2026-12-09), at `robust-scaffold-restcrash/2026-12-09` `121b4f69e3`, not on l2.** M′ had
  grown to six specs, the rename and a new Fs ghost fragment; gap (L) stays the named, flagged `gapL_revLost` above.
  Where it stopped (`/shared/tmp/zeldovich-coordinator/nomode-n3/logs/h7/lend/handoff.md`, last "Handoff point"): (a‴)
  built green (r-a3c, `de1701a7e5`); C1 (the lend record, the floor's states, `DataCl.hImgT` with its witness
  `srvImageM_timelessW`) built green on DataRep/SnapHeld/DataRestart (r-c1b, `d2100643b1`); `bootRestartS`'s premise
  `dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd` with its witness `compRestartTie` (`f659bcb184`) and
  `snapHeld_lend` (`121b4f69e3`) unbuilt. Blocker: under design (R) the record's `js = J` is unprovable at the crash
  (pinning its roots to `c.R` needs `osSharedInv` on both sides, an invariant, while the store's body must be
  timeless, R1). **Next step (A4):** a persistent, timeless roots fragment in the Fs extension's ghost state
  (`GooseLang/Ext/Fs`, e.g. `rootsFrag R` agreeing with the state interpretation), proposed to its owners as an
  independent change; with it `R = c.R` holds even in the ghost-only take and C1's original `c.R` pin works.
  Not adopted: (A1) the record in its own invariant; (A5) a SCAFFOLD law for `js = J`.

## Follow-ups (not landing blockers)

- ~~**Landing checklist (gap (L))**~~: `gapL_revLost` retired by M′ C3 (2026-12-10).
- **Gaps toward a closed `etcd_robust`:** (L) a crash between a revival's take and its durable rename (Bt-REV's OPEN
  above; fix (M′), a crash-aware `OpenSnapshotBackend.spec`).

- **rafthttp API module (coordinator, 2026-12-09):** `SnapDirCrash`, `SnapDirSteps` and `SnapDirRaw` each
  `import all …rafthttp.Net` (allowed in `etc/import-all.txt`) to open the sealed `snapDirInvK`/`snapDirBody` for their
  crash and allocation facts. Converting the three to a rafthttp API module (`etc/api/rafthttp.txt`, the facts as
  laws there) is a fair cleanup, deferred.
- **The window token's allocation at the first boot (W1 rev., H7-d11 2026-12-09):** `dataFirstLife`'s rest arm holds
  `token g.γwt` (the removal window's token, `DataG.γwt`), and the WAL store's payload is at the same name
  (`compWalStore_first … γwt`). `I_comp_boot_fresh` (#92 item 4, 2026-12-10) allocates the token (`token_alloc`) and
  passes its name to `compWalStore_first` and `dataBootF`, which puts it in the rest arm. The restart allocates a fresh `γwt` for both stores and drops the token (`I_comp_boot_image_X`;
  no window at a restart).

### A-cone cleanup: one sketch when theorem A's cone is next opened (F12 or M5)

Each item changes a definition in theorem A's cone (`robust/Abs.lean`, or the keep slot's `SrvKeep.lean`), so none is
done now; the list is kept here, in
one place, to be taken as a single sketch to the coordinator (2026-12-09).

- **The abstract `.none` vs an unnamed or clean blank WAL on disk (gap 4 (c) and the lens corner, one question).**
  Two sides. (1) `walAbsCrash` (Abs.lean:51) maps `.made md H m` only to `.made md (H.take j) j`: a crash after
  `wal.Create`'s rename but before its parent's fsync leaves `.made md [] 0` with no durable name, which no Go reader
  tells from `.none`. (2) The keep slot's `walNoSaveF0I` (SrvKeep.lean:77-80) has a third disjunct `⌜blank = false⌝`
  with no name fact, so `walRep_crash` at `.none` (WalStoreCrash:120-160, `walDiskAt_crash_clean_keep0`) keeps a clean
  blank WAL under abstract `.none`. Ruled meanwhile: gap 4 (b) (`walExistF.law`'s false arm keeps
  `w' = .none ∨ .made md [] 0`; `phaseOk` at `.unsaved` is the weaker obligation) and lens option (a)
  (`walUnsavedLensF.law` allows `w.fresh? = some .none`). One sketch: make `.none` mean "no WAL a reader sees" on both
  sides; ledger entries "Gap 4" and the lens corner.
- **W3: a `DbFresh.removing D` phase.** With `phaseOk k (.removing D) ↔ k unsaved`, `dataCarry`'s phase-blind
  `∀ k` clause holds across `removeBackendDurably`'s unlink-to-sync window with no custody. Ruled W1 instead (the
  generation's `walNoPendG` half lent to the data window, returned at the sync).
- **`DataAbs.snaps`.** After D13 (1a) the recovery reads the γs registry (`dataRegAt`), and `d.snaps` feeds only the
  data component's own invariants (`dataSnapsB/C`, `.first`/`.opened`'s `d.snaps = ∅`, the crash's
  `d'.snaps = d.snaps`). Remove the field, `noSnaps` and `dataAbsCrash_snaps` together with those uses.

## M4 BtF (FCORE, branch robust-m4-btf/2026-12-09; notes /shared/tmp/ps2/m4/bt/fcore.md)
- `robust/BootFirstG.lean`: `bootstrap.wp_firstG`, `bootstrap`'s first-start branch over generic file-system laws
  (`bootFirstG.touchD/touchM/snap/walExist/unsaved/rmBackend/discard/backendExist.law`, WT-1's
  `haveBackend/haveDirW/haveTorn.law`), the WAL client `a Q1 Q2` and a generic crash-mode open. **proved** (no sorry),
  both arms (no WAL; named blank WAL: Unsaved two-armed, WT-1 to `Fatal`, removeBackendDurably, Discard) through
  backend, cluster, storage, Finalize, raft, `bootOkK (some i0)` (`bootOkK_of_partsF`).
- `dist/crash/robust/BootFirstComp.lean`: `bootFirstS S T` (compK's `BtF`), `bootFirstS_holds : bootFirstK.law …`.
  **proved** (no sorry), over the named hypotheses (open), and `hnf : backend.FsNoErrAll` (from `etcdFsNoErr`;
  `hcS ▸ cx.ne`, CompCrash:290) with BtF's new pure premise `a.ext = ‹ExtSemantics Fs.fsExt›` (`compLeft_split`'s):
  - pending proving-3 WAL helper: `walExistF.law T` (Exist on the fresh store: false → checked pin; true → `T.Wt`),
    `walUnsavedF.law T` (`T.Wt` → (true, nil), `T.Wu`; or false/error, `T.Wh`), `walTornF.law S T` (joint with the data side, #92 7562868393/7562874649:
    `T.Wh ∗ S.Fx0` → bootstrapBackend(true) → `T.Wh1 ∗ S.Fxh` → IsDirWriteable → `T.Wh2 ∗ S.Fxh2` →
    bootstrapWALFromSnapshot does not return; `S.Fxh2` = wp_filesLentG's data-side pre; no `bkPreImage` on `Fx0`, F12),
    `walDiscardF.law T` (`T.Wu` → err, or the false arm's state);
  - data side (n2os or ours): `BtFData.ok S`, `dataRemoveF.law S T`, `dataDiscardUpdF.law S` (MR8 below).
- walExistF.law, first stated with only the #false post, was false (named-WAL disjuncts force true, proving-3 #92 7562534622); restated in the two-arm form.
- op 2 (`walUnsavedF.law`), first stated one-armed, was false at WT-1 (#92 7562655228); restated two-armed, WT-1's arm
  ending in `Fatal` (`walTornF.law`); then made joint over `(S, T)` (the backend step needs `S.Fx0`).
- `walExistF.law` gains the premise `(letI := a.ext; Fs.FsNoErr)` (#92 7563038108: Unsaved's (true,nil) at a clean
  blank WAL and Discard need it; the WAL helper carries it in `Wt`/`Wu`/`Wh`).
- **MR8 (branch robust-m4-btf2/2026-12-09, on proving-3's `h7-l2-next`; both theorems still proved, no sorry/axiom):**
  - **The removal window (#92 7563300177):** `dataRemoveF.law S T` is joint with the WAL side:
    `rmBackend.law cfg (walStore … ∗ S.Pm X cl.C dc g ∗ T.Wu … ∗ S.Fx0 … d) (T.Wu … ∗ ∃ d', S.Fx … d')`.
    `S.Pm : (WalAbs → IProp) → CoupleCtx → DataN → DataG → IProp` is a new `BtFData` field (persistent,
    `BtFData.ok.hPm`), `memberInvX` once compK `.fresh` carries it; BtF's pre takes `□ S.Pm X cl.C dc g`. The
    `walStore` it needs is BtF's pre's own (persistent) conjunct: nothing added. New WAL lens `walUnsavedLensF.law T`
    (`Wu ⊢ ∃ w p, walRWF … w p ∗ ⌜w.fresh? = some .none ∨ ∃ md, w.fresh? = some (.unsaved md)⌝ ∗ (walRWF … w p -∗ Wu)`,
    `.none` admitted #92 7563530235), the data helper's premise for `dataRemoveF.law` (not a hypothesis of
    `bootFirstS_holds`).
  - **Gap 4 (#92 7563300177):** `walExistF.law`'s false arm is `∃ w' i ic, ⌜w' = .none ∨ ∃ md, w' = .made md [] 0⌝ ∗
    walRWF … w' (some (i, true, ic))`; BtF's `Create` client text is `∀ w0 md, ⌜w0 = .none ∨ ∃ md0, w0 = .made md0 [] 0⌝
    -∗ X w0 ==∗ X (.made md [] 0)`; `walCreateUsF` takes `w0` (proving-3's `walStoreF_rename` from any checked `w0`).
  - **`hNoWal` (#92 7563300177):** joint with the WAL's false output:
    `∀ … d w' i ic, … → (w' = .none ∨ …) → walPartK cfg a ∗ walRWF … w' (some (i,true,ic)) ∗ S.Fx0 … d ⊢ |==> walPartK cfg a
    ∗ walRWF … ∗ S.Fx … d`. The data side's `Fd Fsn Fx0 Fx D0 Qc0 Qo0 xb Qk Fxh Fxh2` take the data state `d` (compK
    `.fresh`'s `∃ d`, `dataCodeF dc g d`, threaded from BtF's pre); `hPre` is `S.Fx … d ⊢ ⌜bkPreImage (S.D0 … d)⌝`.
    FCORE's open is indexed (`{κ}`: `Fx D0 Qc0 Qo0 xb Qk : κ → …`, `Exist`'s false and `Discard`'s success give
    `∃ k, Fx k`, post `∃ k, Qk k i0`); BtF's post is `∃ d', S.Qk … d' i0`.
  - **Unsaved's error arm (#92 7563477428):** `bootFirstG.unsaved.law` is three-armed (`(true,nil)` → `Fu`,
    `(false,nil)` → `Fh`, `err ≠ nil` → `Fe`); FCORE runs the `haveWAL` path on `Fh ∨ Fe` (`haveBackend/haveDirW/
    haveTorn.or`). New `BtFWal` fields `We We1 We2` and the named hypothesis `walHaveErrF.law S T` (walTornF's shape from
    `We`, sharing `S.Fxh/Fxh2`): **open named hypothesis until M5 (#92 7563477428)**.
  - **Gap 6 (#92 7563495989):** `walDiscardF.law`'s pre gains `(∀ md, X (.made md [] 0) ==∗ X .none)`; BtF obtains it
    after the removal from the new data law `dataDiscardUpdF.law S`:
    `S.Pm X cl.C dc g ∗ S.Fx … d ⊢ |={⊤}=> (∀ md, X (.made md [] 0) ==∗ X .none) ∗ S.Fx … d`.
  - **Gap 7 (#92 7563550892):** `walExistF.law` and `walDiscardF.law` take `(∃ jd, (cfg.DataDir', jd) ∈ a.R ∧
    cfg.DataDir' ≠ a.r)`, and BtF's pure premises gain it (the glue: `memberAreasFresh`/`compLeft_split`).
- **MR8′ (#92 7563938717, the data helper; robust-m4, after l2 eeb1af9b42):**
  - (A) `dataRemoveF.law`'s post is `∃ d', ⌜d'.db = none⌝ ∗ S.Fx … d'` (the backend gone), and `dataDiscardUpdF.law`
    gains the premise `d.db = none`: `S.Fx` alone cannot say it (it is also `hNoWal`'s output, where `db` may be live).
  - (B) the payload's update is `btfDiscUpd X := ∀ md, X (.made md [] 0) ={walAuMask ∖ ↑walStoreN}=∗ X .none` (in
    `walDiscardF.law`'s pre and `dataDiscardUpdF.law`'s post): a bare `==∗` cannot take the member's half of
    `walFresh` out of `inv memberN`; the mask is the one `wal.Discard`'s store commit fires at (`DiscardR`: `walAuMask`,
    with `walStoreN` open), which `memberN` is disjoint from.
- **MR10 (#92 7564003783 (C), 7564015274):**
  - (C) `btfDiscUpd X Fd := ∀ md, notCrashed -∗ Fd -∗ X (.made md [] 0) ={walAuMask ∖ ↑walStoreN}=∗ notCrashed ∗ Fd ∗
    X .none` borrows the data side's frame and the crash token at the commit; `walDiscardF.law` is generic in `Fd`
    (pre `… ∗ Fd ∗ btfDiscUpd X Fd`, post `Fd ∗ …`); `dataDiscardUpdF.law`: `S.Pm X cl.C dc g ⊢ btfDiscUpd X (S.Fx … d)`
    at `d.db = none`.
  - `hNoWal` takes the WAL store's invariant and `S.Pm` and concludes under `|NC={⊤}=>` (the `walNamed` arm refuted
    against the store's checked fresh state); FCORE's Exist step runs under `wp_ncfupd_post`. Its `.made md [] 0`
    case waits on coordinator-E's member-invariant ruling (with F12), on proving-3's side.
- **MR11 (#92 7565228978, items 1-3):**
  - `hNoWal` takes compK `.fresh`'s tie at its own area `a` (`hFd`'s premise text); `btfKit` gains `d` and carries the
    tie (persistent) from `hFd`'s use to Exist's false arm.
  - `walUnsavedLensF.law` exposes only code's half `ghostVar γw ½ w` (after `Unsaved` → true the store is probed, not
    pinned).
  - `walDiscardF.law` returns `Fd` only on success (on an error the update, holding `Fd`, comes back unconsumed).

## The first start's torn open (H7-dataB, branch `robust-dataB/2026-12-09`): `DataRep` lend, `DataFirstOpen.lean`

Ledger "the first start's torn open lend", "`btfTornIc.law` as planned is false".
- **Proved (dB-01, 04f028d717):**
  - `dbIdleS`/`dbKeepFS` (DataRep): the `.first` row is settled at every `blank` (F2). The row's lemmas are
    `dbKeepFS_weak`/`_of_false`/`_retie`.
  - (retired by D10) `dataKBT`, the torn open's frozen payload: deleted; `recHandle` is at `dataKB` alone.
  - `DataG.γfo/γfic/γfout` (D10: `γtic/γtout` deleted, `γdt` added) and `DataCl.IC/Out`. A restart allocates the
    `DataG` names fresh.
- **`DataFirstOpen.lean`** (no `sorry`):
  - `dataMdG` (D10: `dataTornMd`, `dataKBT_step`/`_sync` deleted; the torn path opens at `dataMdG`);
  - the lend, `dbKeepFS_lendC`/`_ofFileC`;
  - `dataOpen0K` (`dataOpen0G` over any payload);
  - (deleted, #92 D28 (1) C6 (b2), E #92 7614541191: dead, the live open is `btfOpenGlue`) the glue
    `dataFirstOpenGlue` (`.first` → `.opened`) and `dataFirstOpen0`, `newFileM` at `dataMdG` (D10: from the client's
    `kbStepI cl.KBc cl.IC`/`kbSyncI cl.KBc cl.Out` through `dataKBStep_holds`).

  What code supplies beyond `btfFx0`:
  - `dataFPn J h`: the claim's `HistCoh` and its writes of `db` below a committed `n'`. On the torn path the
    generation has written no `db`, so `n' = 0` (`osCommitLb_zero`).
  - (D10) The client's step and sync laws, and `dataMdG`'s saved predicates at `g.γfic`/`g.γfout`.
  - `d.db = some D0 ∧ D0 ≠ ∅`, `d.pend = none` (below).
- **DISSOLVED by D10 (2026-12-09)** (kept for the record): the torn path opens at `dataMdG`, whose certificate is the
  client's `cl.IC`, so no data-preserving certificate is needed; `btfTornIc.law` and ruling (b) are retired.
  Was: **OPEN, not a law: "the torn path commits only data-preserving transactions".** `specRestartAtM`'s certificate
  premise `□ ∀ i, bootIcLaw clr P (md0.at i)` at `md0 = dataTornMd g cl D0` (`ICT Dn S := ⌜S = Dn⌝`) is false as an
  entailment. Countermodel: `dataKBT … D0 D0` together with `obsInX γ P W Pk S X`, with the batch lock's fragments
  allocated at some `S ≠ D0`. Nothing in `obsInX` ties `S` to `D0`, so no witness exists.
  - Why no payload helps: any payload whose `kbStepI` is provable freezes `γdb` (F1), and any payload that admits a
    changing commit loses `cl.KBc` at the crash.
  - The true property is a program property of `bootstrapBackend(cfg, true)`'s transactions, which no spec here
    states.
  - Eventual fix (b), to be proposed with D10: the certificate law only at the opened backend's names.
- **`btfTornOpen.law`** (branch `robust-data2-torn/2026-12-09`, BtFDataDefs): the item above no longer blocks it (D10);
  its data-side open is `btfOpenGlue` at `dataMdG` (was `dataFirstOpen0`, deleted by C6).
  - It gains the premise `d.db = some D0 ∧ D0 ≠ ∅`. Discharge site: the torn `haveWAL` path's caller, from the
    member's phase. A named WAL means the member is past the first `Save`'s pending phase, whose `phaseOk` gives
    `dbLive` through `freshTie`'s stage.
- **`dataKBStep.law`**: a theorem since D10 (`dataKBStep_holds`).

## D10 (H7-D10e, branch `robust-d10/2026-12-09`): the payload's step a theorem

Ledger "D10" (2026-12-09; P1, S1, S2 approved). `dataKB g cl Dl Dc := ghostVar γdb 1 (Dl, Dc) ∗ cl.KBc Dl Dc ∗
dataKBTie g cl Dl Dc`: `γdb` whole in the payload (the body holds it only at `first` and `ren j`), the tie to the open's
constants `γdt` (half in the body's open arms at `(x, Dl)`, half in the tie: the floor `x` below both data, `dbLive Dl`
carried to both). `dataKBStep_holds` (DataRestartOpen) proves `dataKBStep.law` from `DataCl.KBord`. The open arms'
`(Dl, Dc)` and `d` are the pair at the open (S2); a crash at an open arm leaves the payload's data (`dataAbsCrashP`,
consumed by nobody: `compCrash_*`'s `hdc` unread).

- **Law `DataCl.KBord`** (unguarded, P1): `KBc Dl Dc ⊢ ⌜idx Dl ≤ idx Dc ∧ (dbLive Dl → dbLive Dc)⌝`. M5 obligations at
  the member's `srvKBF`, arm by arm:
  - (a) image arm (`srvKB`): the stored index never decreases. The writers of the consistent index (M5 must show each
    monotone; monotonicity is NOT taken as given): `server.go:1951` (apply, `SetConsistentApplyingIndex`),
    `server.go:1990` (`applyEntryNormal`), `server.go:2056` (`applyConfChange`), `server.go:2495`
    (`getTxPostLockInsideApplyHook`), saved through `storage/hooks.go:46` → `cindex.go:148`. The snapshot jump is a
    new open (`SetBackend`, `server.go:1092`, `bootstrap.go:539`), not a commit of this pair. Liveness: no commit
    deletes `meta` (`CreateMetaBucket` is `CreateBucketIfNotExists`, `schema/cindex.go:30-34`; `defragdb` copies every
    bucket, `backend.go:830-836`; the only `UnsafeDeleteBucket` in `server/` is `membership.go:70`'s `Cluster`).
  - (b) boot-data arm (`bkBootData`, `γc` shot): both indices `0`, so ordered; liveness as (a).
  - (c) pre-image arm (`bkPreImage`): `∅` then `meta` (`CreateMetaBucket`, `bootstrap.go:319`), both index `0`;
    `dbLive Dl → dbLive Dn` since the only step from a live pre-image is a defrag of it (`bootstrap.go:321`). The pair
    `(meta, ∅)` is unreachable in Go (the coordinator's condition for P1: a fallback to an empty file is a different
    file: defrag's temp file, snapshot recovery, a recreated file, each a new open).
- **M5kb (zeldovich-proving-2, branch `robust-m5kb/2026-12-10`, ledger "M5kb"; E #84 7575631211 pending): (a)-(c)
  done, no `sorry`.** `srvKBF`'s arms carry `kbOrd Dl Dn` (image) and `dbLive Dl → dbLive Dn` (pre-image, boot data;
  both indices 0), so `srvKBF_KBord`/`srvKBF_KBordCl` (`DataClWitness.lean`) prove `KBord` at the member
  (`idx := uint.nat ∘ metaIdxOf`). The image arm's commit step is `srvKBF_step_img` (`γi` shot ⊢ `kbStepI (srvKBF k)
  (srvICKF k)`, `srvICKF := srvICK ∗ ⌜dbLive Dn → dbLive S⌝`), for M5 item 3's `kbStepI (srvKBF k) IC`. The Go
  monotonicity is proved in the main tree as specs: `UnsafeUpdateConsistentIndex.spec`'s premise `index ≠ 0 → m.1 ≤
  index`, discharged through `UnsafeSave`'s AU by `commit_save_auR` (InvApply; current and retired backends, the
  snapshot restore's old `Close` the retired case, the restored backend a new phase); `monoNatAuth_hQ` (KBStep) moves
  `Q := monoNatAuthOwn γq 1 ∘ idx` with it, and `kbIcLaw_floor` turns that into `srvICK`'s order half. **Still open
  (believable, owners M5):** 4a′ (the server's opens hand the batch lock `γq`'s authority: Spec text) and the
  certificate's liveness half at index 0 (the boot window's commits, `mvcc.NewStore`'s `meta`); at a non-zero index it
  is free (`srvICKF_of_ne0`). No `kbStepI` for the boot-window arms yet (no producer today).
- **Law `DataCl.KBpre`** (with `KBnone`): `KBc D D ∗ KBnone ⊢ ⌜C.preCreate D⌝` (Go: `bootstrap.go` 319/321 before
  `wal.Create` at 871). Witness row: at the member's `srvKBF k` with `KBnone := dghostVar k.γc (own 1) none` (`γc`
  unshot), proved: `srvKBF_KBpre` (`dist/crash/robust/DataClWitness.lean`).
- **Retired**: the torn open's mode (`dataTornMd`, `dataKBT`, `ICT`/`OutT`, `DataG.γtic/γtout`), `btfTornIc.law` and
  ruling (b); the torn OPEN item above is dissolved.
- **Discharged (T+B1, spike-htie 2026-12-10, not landed: waits for E):** both `hTie`s, `dataRen_step`'s and
  `dataRen_stepL`'s. `Close` records the data it closed (`recClosedAt γ D0`, B1); `bkRecPartsQ`'s update receives it with
  the recovery's strict tie `∃ m, metaIs D0 m ∧ m.1 < j` (T, proved in `bootstrapBackend` from the consistent-index
  protocol); `cmtKc_take` returns `recClosedAt γ Dn'`, which agrees with `D0`; `cl.idxMeta` reads `idx D0 = m.1`. Then
  `dataRen_step`: `idx Ds = j` (`hidx` on `dataRecLaw`, from `imageRestAt` + `dataClAt` at `bootRestartS.recover_holds`);
  `dataRen_stepL`: the revival's `hjD : j ≤ idx Ds` (no new premise). The item below is history.
- **DONE (2026-12-10, `spike-htie/2026-12-10`, E #92 7594156605/7599191778, ledger "#92 hTie"): both `hTie` (`dataRen_step`, `dataRen_stepL`) discharged by B1 + T as (a1); `dataRecLaw`/`L` take `hIM` (the index reader), `dataRecLaw` `hidx`; `bootRestartS_holds` can be wired into `hBt`.** History: (R1/B1, 2026-12-09) `dataRen_step`'s `hTie` (`ropen → ren j`), the one `sorry` of D10. The rename takes
  the stale open's payload at whatever pair `(Dl', Dn')` its commits left (tie: the open's floor `x` below both, `Dn'`
  live), resyncs it to `(Dn', Dn')` (the commit invariant's `kbSyncI`, `cmtInvKc_sync`), moves it to `(Dn', Ds)` by the
  client's `dataKBRen cl Ds`, now form B (`kbRenB`: from any pair whose committed data's index is at most `Ds`'s;
  witness at the member's payload `srvKB_kbRenB`, `dist/crash/robust/DataClWitness.lean`), and sets the abstract state
  to `dataRenPend { d with db := some Dn' } Ds` (`dataQrJ` hides `Dn'`; `dataRecD` forgets it). The open obligation is
  `have hTie : cl.idx Dn' ≤ cl.idx Ds := sorry` (the current data's tie to the image): `RecoverSnapshotBackend`
  compares the index it reads from the current backend (`storage/backend.go:109-111`), and no spec in reach exports
  that comparison. Discharged by T (the recovery spec's tie) or B1 (the closed data recorded), `recovery-spec-sketch.md`;
  `hidx : idx D ≤ idx Ds` at the open's data is gone from `dataRen_step`/`dataRecLaw`/`dataRestartModes_of` (the pre of
  `bootRestartS.recover` still states it, unused). Reached only by `dataRecLaw` → `dataRestartModes_of`, BootRestartComp's
  `dataRevTake`, `bootRestartS.recover_holds`, `bootRestartS_holds`; no exported root (checked 2026-12-09). Until it is
  discharged `bootRestartS_holds` stays unwired (open: `hTie` (R1/B1); vacuous until D10).
  **Accepted argument (S0b, #84 7587438575, accepted 7587499186)**: `hTie` (the `sorry`s at `dataRen_step` and
  `dataRen_stepL`, `DataRestartOpen.lean`: `cl.idx Dn' ≤ cl.idx Ds`) is true at every reachable state: the stored
  consistent index cannot change between `OpenBackend` and the recovery's `Close` (the hooks write only 0-guarded or
  identical values, `bootstrap.go:318-326`, `schema/cindex.go:84,102-104`). Discharge: `recovery-spec-sketch.md`'s B1 +
  (T), narrowed to `idx D0 = idx D`; `bootRestartS_holds` stays out of `hBt` until then.
