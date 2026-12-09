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

## Item 6: `SlotRealize.lean` (n4): today's slot realizes the facade; `sorry`: (2) `boot`, (4) `newServer`

`I_slot C cfg id KeepB KeepBc : MemberDiskI` from today's pieces:
- `disk`: `.fresh` = `memberFirstL` less proto's rows (`slotDiskF`); `.image w` = `memberRestart` less proto's rows, at
  the image's records `w.σ` and data `w.D` (`slotDiskI`: the restart's facts and `srvCrashImageAt`'s other rows);
- `proto`: `.fresh` = `raftState RaftState.init`, `nodeVacant`, the (empty) snapshot map, the (empty) registry at `γm`;
  `.image _` = `nodeVacant` and the registry at `γm` (not `raftState`: R1);
- `keep`: the generation slot's booted arm (cluster's facts, `memberSlotIds`, `srvKeepInv` at a fresh registry, its
  crash token);
- `code`: `specCase`'s rows at the generation's custody (`srvMemberDir (.gen …) … dsd`, `srvRaftLogInv`, `srvReqIds`,
  `kvMember`, `slotDirOf ds dsd`, `memberNmOk`, `srvModeOk`).

Proved (no `sorry`, axioms `propext`/`choice`/`Quot.sound` only, over their hypotheses):
- the splits, both ways: `memberFirstL_slot`/`slot_memberFirstL`, `srvCrashImageAt_slot`/`slot_srvCrashImageAt`,
  `memberRestart_slot`/`slot_memberRestart`, so `memberGen ⊣⊢ clusterFacts ∗ ∃ γm ds, disk ∗ proto`
  (`memberGen_slot`, `slot_memberGen`);
- (1) `I_slot_first` from `memberFirst_of_share.law`;
- (3) `I_slot_crash` from `memberKeepS_of_srvKeepInv` and A's `hcrash` (`memberGen_crash.law` at `memberKeepS`);
- (5) `I_slot_restCrash` from the same `hcrash` at `memberKeepS`'s pre-boot arm.
`sorry` (statements over the hypotheses that discharge them, in their docstrings):
- (2) `I_slot_boot`: `memberGen_boot_law_holds`, `srvKeepFirst_alloc`/`srvKeepRestart_alloc`, `srvCrashImage_splitK`,
  `idKeyFact_pfxOk`, the one-shots' allocation (today's `member_crash_boot` NewServer step, up to the slot's closing);
- (4) `I_slot_newServer`: `lessorSlot_allocH`, `auth.namesFresh_alloc`, `hBK` (`bootPremiseDistK_of_firstK`) / `hCrashC`
  (`crashLawFacts_dist`), `hNSF`/`hNSC`, the post into `memberBuiltLK true` (today's step past the slot's closing).
The bridge `etcdBootCOff_viaSlot`: theorem A's statement word for word, proved by `etcdBootCOff_R` at `I_slot` and
`I_slot_laws` over A's own hypotheses (`hcrash` from `hF0e`/`hR` as A builds it; `memberFirst_of_share_law_holds`,
`memberGen_boot_law_holds`, `wp_MarshalBootConfChange`; `hNSF`/`hNSC`/`hBK`/`hCrashC`).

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
