# B4: a crash inside a member's first `NewServer` (design, 2026-12-04)

**Superseded 2026-12-09** as the approach to theorem A's boot-time laws by `notes/etcd-robust-plan.md` (issue #92; `notes/decisions.md`, "`etcd_robust`: a sealed member-disk interface over two storage components"). Its proved lemmas are reused as component internals there.

Agent B4-1 of etcd-grove-03. Branch `etcd-crash-b4/2026-12-04` (off GitHub lean `2c2543cd3f`). **Design only, no Lean.**
Go read at the etcd pin of `etc/goose.py` (`d60ae0595`, clone `/shared/tmp/b4go/etcd`); paths below are under its
`server/`. `P/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`.

## Update (`hNT`, worker-b57933be, 2026-12-05)

A's hypotheses no longer include `hNT : ∀ L, walNotTornBoot.law`: it is proved by WT-1's route (1), and the law is
deleted. `memberFirst_walCrash`'s WAL arm gives the new generation's clean token. Before/after:
`notes/etcd-restart-axioms-packet.md` §3. A's hypotheses now: `hb`, `hF0e`, `hR`, `hNS`, `hServe`, `hCrashC`.

## START HERE (S27, agent B4-S27, 2026-12-04; S26 below) — GREEN

- **Theorem A builds with no `sorry`.** S26's `MemberFirstF0.lean` built at the first targeted build (the `nodeCrash`
  `CrashGS` fix held; `idPfxInv_crash`, the allocs, `memberSliceK`, A's call all elaborated unchanged). One fix:
  `DataLeftCrash.namesOf_except_cur` duplicated `WalAreas.namesOf_except_cur` (same statement) and the two met in
  `EtcdBootCOff`'s imports; DataLeftCrash's copy is now `private`.
- **A's hypotheses now:** `hb` (receipt bound), `hF0e : ∀ π boot c i, memberFirstCrashF0e.law …` (backend-open
  case, named law, unproved), `hNT : ∀ L, walNotTornBoot.law` (internal WT-1), `hR`, `hNS`, `hServe`, `hCrashC`.
  `hF0` is derived (`memberFirstCrashF0_law_holds`, `hwd` by `rfl`, `hrb62` from `hb`).
- **Packet §3 entry written** (`hF0` → `hF0e` + `hNT`, before/after).
- **Build:** full remote build 20261204-182335-1526400 green; `tcb-report --check` 331/0/74; `tier-check --check` ok.
- **Next (coordinator):** `hF0e` waits on the crash-aware first `NewServer` (S25); `hNT` on WT-1; then `hR`.

## START HERE (S26, agent B4-S26, 2026-12-04; S25 below) — superseded by S27 (green)

- **Coordinator's decision applied:** F0 split by `e`. New `P/MemberFirstF0.lean` (defs tier): `memberKeepF0e`
  (`memberKeepF0` at `.first false s true`), the named law `memberFirstCrashF0e.law` (the backend-open case, deferred
  to the crash-aware first `NewServer`), and `memberFirstCrashF0_law_holds` (`e = true` → `hF0e`; `e = false`
  proved: `memberAreas_crashLeft`, `nodeCrash`, `idPfxInv_crash`, `newServerNames_alloc` + reg map,
  `idIncarnation_alloc` at `γs.slog`, slot's raftState/γd map, `memberSlotIds`' nodeBootG/idPfxOk/idPfxInv →
  `memberFirstL` at `L'`). Hypotheses: `hQ`, `hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'`,
  `hNT : ∀ L', walNotTornBoot.law`, `hrb : ReceiptBoundLe GF (2^62)`, `hF0e`.
- **Theorem A (`EtcdBootCOff.lean`):** `hF0` replaced by `hF0e` (`memberFirstCrashF0e.law`) and a new `hNT`
  (`∀ L, walNotTornBoot.law`, no `π`); `hwd` by `rfl`, `hrb62` from `hb`. Packet §3 entry for `hF0e`/`hNT`: NOT written.
- **Build state:** targeted builds of `EtcdBootCOff` on fk-lean1: the `memberAreas_crashLeft` step now elaborates
  (fix: destructure `h`, `Sf = ext` by `HasExt.sem_eq`, as `MemberBoot.lean`); last red error was `nodeCrash`'s
  `crashed` instance (line ~120). Fix in the working tree (`letI : CrashGS GF := <old L>.goose_crashGS`), committed
  UNBUILT. Steps after it (idPfxInv_crash, allocs, `memberSliceK` framing, A's call) never yet elaborated.
- **Next:** targeted build of `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.EtcdBootCOff`; fix the
  rest; then full remote build, `tcb-report --check` (expect 331/0/74: no new axiom/sorry — `hF0e`, `hNT` are
  hypotheses), `tier-check --check`; packet §3 entry; STATUS line. Last green full build: S25's (20261204-180442-1520822).

## START HERE (S25, agent B4-S25, 2026-12-04; S24 below)

- **Task 1 done:** S24's `memberBackendF.law` (+ `_KeepB`/`_KeepBc`, `_hBF` in `EtcdBootCOff`) built green unchanged
  (targeted build of b8ef63bac9, fk-lean1 17:59).
- **Task 2 (the `blank = false`, `e = true` db bound) HARD STOP, false in Lean.** The tie "every datum of
  `cmtInvKc`'s body is the empty or meta-only image while `blank = false`" contradicts the payload: each datum `D` of
  the body has `srvKB k`, so `bkImgAny γ ρ D` (`bkPayload`), and **no image is empty or meta-only**:
  `bkImgAny_not_fresh` (`BackendImage.lean`, proved, built green 18:03): `bkRestAtL` fixes every rest bucket to the
  model's (`bkRestAtL_other`), and the model keeps `restBootBk`'s `members` bucket (`restModel_isSome`), absent from
  `∅` and `{meta ↦ ∅}`. Consequence: the crash-mode backend's open (`newBackend.lean`: `KB D D` at the opened file's
  `D`, `NewAlloc.lean:553`) at `KB = srvKB` needs the open's data to be an image, which a first start's data is not
  until `NewServer`'s constructors commit the rest buckets, after `wal.Create` (GQ-1). So `.first false false true`
  (`Kb k` = `KeepB` at `srvKB`, Go's backend open is before `Create`) is a row `hNS` cannot establish; F0 must not use
  its vacuity. Options for the coordinator: (a) a first-start payload `srvKBF k Dl Dn := srvKB k Dl Dn ∨ (a ghost
  pre-image flag ∗ ⌜Dl, Dn ∈ {∅, meta-only, …}⌝)` with the flag flipped once the constructors' commit makes an image
  (its `kbStepI`'s certificate `IC` must then say what commits before the flip write: a server certificate, not
  defined yet; and the window `Create` → constructors' commit holds non-image data at `blank = true`); or (b) move
  `e`'s flip (the slot's `KeepB`) after the first image commit and keep the open backend's crash record in the
  `e = false` row (`dbKeepF`) until then, which needs the backend's open in crash mode without `srvKB`.
- **Task 3 done:** packet §3 (`notes/etcd-restart-axioms-packet.md`, end of §3): `dataSubRow`; the row's WAL pure
  facts; `memberBackendF.law` with the open bound above.
- **Not started:** F0 at `e = false`. **Green:** full build of 9828a45acb = 20261204-180442-1520822 (fk-lean1, pin 8ca9); `tcb-report --check` 331/0/74; `tier-check --check` ok (204 known).

## START HERE (S24, agent B4-S24, 2026-12-04; S23 below)

- **Task 3 (done; targeted build of c2c855e231 GREEN on fk-lean1, 17:55):** the slot's `.first false` row (`SrvKeep.lean`)
  now holds `h.dir = srvWalDirOf dd ∧ InArea h.r h.dir "wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir ∧ (h.r, h.jr) ∈ h.R`.
  The root membership had no source in `walAreaFreshA`: `memberAreasLeft0`/`memberAreasFresh0` (`BootLeftS.lean`) now
  carry `⌜(a.r, a.jr) ∈ a.R⌝` (from `etcdWalAreas`' `hrj`, `WalAreas.lean`; re-given by `memberAreas_crashLeft` from its
  `hr`); `wal_bootResLeftD_splitK` gives the five facts. `memberSlotIds` already had snapLoc/idPfxOk/idPfxInv/nodeBootG.
- **Task 1 (done, same build):** `dataSubRow e q ms` (`SrvKeep.lean`): `dataSubClaims` at `e = false`; at `e = true` the
  `js` claim is `.except ["db"]`. `dataKeepF` uses it; `e = false` sites rewrite with `dataSubRow_false`. Packet §3
  entry still to write (statement of `hNS`'s obligation at `.first false _ true` changed).
- **Task 2 (written, NOT BUILT, WIP commit):** `bkImage.memberBackendF.law KeepB` (`BackendImage.lean`, after
  `memberBackend.law`): `KeepB L k ∗ crashed ∗ crashRest [] false ⊢ ∃ i0 D', ⌜V'.now.entry k.J "db" = file i0⌝ ∗
  crashRest [i0] false ∗ fileHoldsMDur (L') i0 D' ∗ osSharedInv (L) k.h.R ∗ ∃ h, osNames (L) k.J (.only ["db"]) 1 h`;
  proofs `memberBackendF_law_KeepB`/`_KeepBc` (`BackendKeep.lean`, copies of the first phases); new unused hypothesis
  `_hBF` of `memberFirstCrashF_law_holds`, passed in `EtcdBootCOff.lean`. Next: targeted build of `EtcdBootCOff`.
- **Decision 2's `k.Dn` bound looks false in Lean:** `KeepB`'s crash gives `D' ∈ {Dl, Dn}` of `cmtInvKc`'s own body,
  unrelated to `k.Dn`, so a row bound on `k.Dn` does not bound `D'` (for `dbLeft`'s `blank = false` arm). Also check in
  Go whether the backend gets buckets (membership) committed before `wal.Create` (would make `dbLeft`'s ∅/meta-only
  arm false of Go). For the coordinator.
- **Not started:** F0 at `e = false`; no full build, no tcb/tier check this session. Last full build: S23's.

## START HERE (S23, agent B4-S23, 2026-12-04; S22 below)

- **Built (targeted, fk-lean1 pin 8ca9):** `memberAreas_crashLeft` (`P/MemberWalBoot.lean`, no sorry): from the slot's
  `srvWalKeep h`, `walNoSaveF h blank`, `dataKeepF h dd blank false` (at `L`), `crashed`, `osInv` at `L'` and the crash
  rest at `[] false`: `memberAreasLeft0 dd` at `L'` (the WAL's three arms, each `⌜blank = …⌝` substituted into the
  data's `dataAreaLeftA0`), the WAL root's other names, `osSharedInv`/`osAboveInv` at `L'`, the call permissions of
  every root but `h.r` and `dd`, `⌜TreeWf ∧ V'.2 = []⌝`, the crash rest at `D1 true`. The old shared mode is read off
  `srvWalKeep`. Hypotheses still to source in F0: `hp` (`h.dir = srvWalDirOf dd ∧ InArea h.r h.dir "wal" ∧
  cleanAbsPath h.r ∧ h.Sio.path h.dir`), `hr : (h.r, h.jr) ∈ h.R`, `hrb`, `henc`, `walNotTornBoot.law`.
- **Task 2 (`e = true` db) HARD STOP, design step false in Lean:**
  (1) **The `.first false _ true` row is unsatisfiable once `member/snap` exists.** The slot holds `Kb k`
  (`KeepB`'s `srvDbName k`: `osNames k.J (.only ["db"]) 1`) beside `dataKeepF h dd blank true`'s
  `dataSubClaims ½ ms` (`osNames js (.except []) ½ hs`); with `k.h = h`, `k.J` is `dd/member/snap` = `js`, and two
  claims on different keys of one directory sharing a name give `False` (`osNames_disj`, `wal/CreatePre.lean:169`).
  The callee (`hNS`) can never establish the row; F0 must not use the vacuity. Proposed fix (internal defs, class
  (a)): at `e = true` `dataSubClaims` claims `js`'s names `.except ["db"]` (the backend's `srvDbName` holds `db`).
  (2) **`memberBackend.law` cannot give `dbLeft i true`:** F0.law has `KeepB` abstract, and the law exposes the file
  only through phase 2, which needs `memberDurOut` (raft's durable outputs: absent at `n = false`) and returns a
  path-based `backend.fileHolds` inside `memberImageRowsR`. `memberBackend_law_KeepB`'s first phase does reach
  `bbolt.fileHoldsMDurC` at `L'` at some `D'` (`BackendKeep.lean` ~l.330). Proposed: a proved first-start law
  `memberBackendF.law` (KeepB L k ∗ crashed ∗ crash rest ⊢ ∃ i0 D', entry ∗ crash rest `[i0]` ∗ `fileHoldsMDur` at
  `L'` ∗ the `db` name back), proved for `KeepB`/`KeepBc` from that first phase, a new hypothesis of
  `memberFirstCrashF_law_holds`. Then a data variant whose `dataLeft0_crash` takes `db` from it, and the WAL lemma
  with `D = [i0]` (needs `i0` not under the WAL area). `blank = false` at `e = true` needs the row's `k.Dn` bound
  (∅ or meta-only, §3.4 table), not in the slot. Awaiting the coordinator.
- **Task 3 (F0) not started:** besides (1)-(2), the slot's `.first false` row lacks `hp`/`hr` above (the WAL area's
  pure facts at allocation: `walAreaFreshA` has them, `srvKeepFirst_alloc` drops them), as it lacks §3.4's `snapLoc`,
  `idPfxOk`/`idPfxInv`, `nodeBootG` (S8 added `memberSlotIds`; check which remain). Next: add those pure facts to
  the row (internal), then F0 at `e = false` from `memberAreas_crashLeft` + `memberFirstL`'s slice rebuild.
- **Green:** full build of 5e73f1accc = 20261204-173830-1515360 (fk-lean1, pin 8ca9); `tcb-report --check` 331/0/74; `tier-check --check` ok (204 known).

## START HERE (S22, agent B4-S22, 2026-12-04; S21 below)

- **Built (targeted, fk-lean1 pin 8ca9):** `memberData_crashLeft` (`P/MemberWalBoot.lean`, no sorry): from the slot's
  `dataKeepF h dd blank false` (at `L`), `osSharedInv` at `L` and what `memberWal_crashLeft` gives back (osInv,
  osSharedInv, osAboveInv at `L'`, the perms map without the area's root, the `bootRest` claims, the crash rest at
  `D' ++ D`, `hfs` with `∀ i ∈ D' ++ D, InAreaDir`): `dataAreaLeftA0 {h.toWalA with W := W'} dd blank` (settled;
  `dataAreaLeftA0_A` gives `dataAreaLeftA`), the perms map without `dd`, crash rest at `D1 ++ (D' ++ D)`. Same `blank`
  as the WAL row; `memberWal_crashLeft`'s arms each fix `blank` as `memberAreasLeft` pairs them, so they combine.
- **New `etcdserver/DataLeftCrash.lean`** (defs): `dataLeft0_crash` (the core: `crashRest_region'` on `dataCl`'s
  halves → `K` → `dataLeftH`; new claims from `bootRest` via `mem_bootRest_desc`; `.touch` files by `touch_crash`;
  `db` by `dbKeepF_crash`), `crashRest_take_bare` (a new-generation file from the crash rest without old resources:
  a projection of `crashRest`, no trust), tree facts (`tDesc_of_taken`, `tDesc_two_roots`, `not_inAreaDir_desc`,
  `roots_snd_inj`), `permRest_take`.
- **Only `e = false`:** at `e = true` the `db` file is the backend keep's (T10's `memberBackend.law`), not the row's;
  a variant taking `dbLeft` from it is still to write.
- **Green:** full build of the Lean at eeda32937d = 20261204-172721-1511864 (fk-lean1, pin 8ca9);
  `tcb-report --check` 331/0/74 matches; `tier-check --check` ok (204 known).
- **Next:** `memberAreas_crashLeft` (combine `memberWal_crashLeft` and `memberData_crashLeft` into `memberAreasLeft0`
  at `L'`, per case of the WAL's three arms, the arm's `⌜blank = …⌝` rewriting the data's); then the `e = true` db,
  then F0.

## START HERE (S21, agent B4-S21, 2026-12-04; S20 below)

- **Green.** Full build of 5914b30e5b = 20261204-165424-1476239 (fk-lean1, pin 8ca9); `tcb-report --check` 331/0/74
  matches; `tier-check --check` ok (204 known). Targeted build (WalNoSaveCrash, MemberSlotAlloc, MemberWalBoot) green.
- **S20's two errors fixed:** `walDir_callKey` uses `IsUnder` (namespace `Perennial`, `GooseLang/Ext/Fs/Paths.lean`);
  `walHistH_genEq` (`storage/WalRecsHBlank.lean`) now `omit hG sem in` (the section's `go.Semantics` is over `hG`'s
  local context, which an explicit `⟨G, L⟩` cannot supply), so `walNoSaveF_gen`'s `rw` elaborates.
- **`memberWal_crashLeft` built** (`P/MemberWalBoot.lean`, no sorry, no change needed): the WAL area at a first start's
  crash in `wal.bootResLeftD`'s three-case form at the new generation `etcd_dist.atCtx L'`, with `walNotTornBoot.law`
  a hypothesis. Its consumer (F0's `memberFirstCrashF0.law`) not yet written.
- **Next:** F0's data half (`dataLeftH` via `crashRest_region'` and `RegionCrashed`'s `valAfter`, the claims from
  `bootRest`, `namesOf_nil_settled`) and the db row (`dbKeepF_crash`); then F0 composed from `memberWal_crashLeft`.

## START HERE (S20, agent B4-S20, 2026-12-04; S19 below)
## START HERE (S19, agent B4-S19, 2026-12-04; S18 below)

- **Done, targeted builds green (fk-lean1, pin 8ca9; no full build, coordinator: past budget):**
  - `WalFs.walNamed_crash_keep` (`storage/wal/Crash.lean`): `walCrashWal W W' -∗ walDiskAtI W dir i d -∗ walNamed W
    dir i -∗` both back `∗ walNamed W' dir 0` (`walCrash` drops only an unnamed WAL and keeps `named`).
  - `walHistH_crash_blank` (`storage/WalRecsHBlank.lean`): its present case also gives `walNamed (W := W') h.dir 0`.
  - `memberFirst_walCrash`: the blank arm now `⌜blank = true⌝ ∗ walNamed (W := W') h.dir 0` (was the old
    generation's `∃ i, walNamed (W := h.W) h.dir i`). Built at 9024250f31.
  - `memberWalArea_left` (`etcdserver/WalNoSaveCrash.lean`, hypothesis `walNotTornBoot.law`, `hkey`: the WAL dir's call
    key is the root's): crash view ∗ row ∗ area pieces at `W'` (walAreaOk, dirDurable r, osPathS r 1, walAreaRes,
    callPerm r 1, unlocked and crash tokens) ⊢ `walAreaFreshA ∨ (⌜blank = true⌝ ∗ walAreaBlankA) ∨ (⌜blank = false⌝ ∗
    walAreaUnnamedA)` at `{ h.toWalA with W := W' }`.
  - `memberCrash.memberWal_crashBoot` (new `P/MemberWalBoot.lean`, imported by nothing yet): `memberWal_crash` keeping
    the area: `walInv_crash` → `crashRest_treeS'` → `walBootCrash` (`bootFo_of` from the crash's facts). Gives W', the
    crash view, both tokens, walAreaOk/walAreaRes at `W'`, the root's other-names claim, `bootRest` claims, the new
    `osSharedInv`/`osAboveInv`/`osCallPerms`, `crashRest … true`. Premises: `(h.r, h.jr) ∈ h.R`,
    `ReceiptBoundLe GF (2^62)`, `walSrvMr.encState` bound (`henc`), the new generation's `osInv`.
  Builds of 25a53f433c green: WalNoSaveCrash, MemberWalBoot.
- **Not run:** full build, `tcb-report --check` (expect 331/0/74: nothing trusted, no axiom/sorry/opaque), tier-check
  (MemberWalBoot is defs-tier: it imports MemberCrash and BootCrash only).
- **Next (to finish `memberWal_crashBoot` → `memberWalArea_left`):** at the use site, get `dirDurable (W := W') h.r`
  (`dirDurable_crash_keep` from an old `dirDurable`: find its source, maybe `walAreaOk`/`walStart`), `osPathS h.R h.r 1
  h.jr` at L' (`osPathS_root`), `callPerm r 1` from `osCallPerms` (as `osCallPerms_two` in MemberBoot), `hkey`
  (`walArea_callKey_dir`), and discharge `hrb`/`henc`. Then F0's data half (`dataLeftH`, `crashRest_region'`,
  `namesOf_nil_settled`) and the `db` row (`dbKeepF_crash`).
- **Pairing gap (check before wiring):** `memberAreasLeft` pairs a fresh WAL area with `dataAreaLeftA _ _ false`, but
  `walNoSaveF`'s `o = none` arm leaves `blank` free: after `Discard` (WAL renamed away) the row may have `blank = true`,
  so the new generation has a fresh WAL area with `dataLeft _ true` leftovers. Needs either the row to say `blank =
  false` (or `db` removed) when the WAL is absent, or a lemma `dataLeft h true` with `db` gone ⊢ `dataLeft h false`.

## START HERE (S18, agent B4-S18, 2026-12-04; S17 below)

- **Green.** (aa93e9e9e2: bootstrapDist rebuilt green after the docstring edit.) Targeted build of bfee4e2148 (MemberSlotAlloc, MemberCrashBoot, WalNoSaveCrash) green, no fix needed.
  Full build of af7fadb222 = build 20261204-161847-1459998 (fk-lean1, pin 8ca9) green; `tcb-report --check` 331/0/74
  matches; `tier-check --check` ok (204 known); `dist-axiom-diff --check` ok (25 compared, 3 nosource).
- **Packet §3:** row "Case (C), a blank WAL whose name may not be durable": `wal.bootResLeftK` before/after,
  `walNoSaveF`'s left arm before/after, the proved lemmas touched, why.
- **Review merged** (`b4-axiom-review/2026-12-04`: `notes/axiom-review/b4-bootstrap-dist-three-case.md`, SOUND WITH
  CAVEATS; README index row). Caveat 3 applied: `bootstrap.wp_proof_dist`'s docstring (trusted, docstring only, own
  commit d8bfaab779) also names `renameWAL`'s `OpenDir` failure after the rename (`wal.go:376-379`, WAL left at
  `dir`) besides `cleanupWAL`. Recorded in `notes/etcd-crash-b4-trusted.md` §2 and the `notes/audit.md` row (Go tests
  of Upamanyu's condition 1 still pending). Caveats 1-2 are shared with (A)/(B): `NoIoErr`; #85 needs an `Unsaved`
  no-error form (spec gap of `wal.Unsaved.spec`, not an axiom defect).
- Next (unchanged): the old→new-generation `walNamed` transfer (`walCrash` keeps `named`; the row now carries the old
  generation's `walNamed`), `memberWal_crashBoot`, F0's data half.

## START HERE (S17, agent B4-S17, 2026-12-04; S16 below)

- **Trusted, own commit 0cc28fbe2d** (Frans 2026-12-04; Upamanyu #50 7416967665, conditional: Go tests and a fresh
  axiom review by other agents): `walAreaUnnamedA` (`walAreaBlankA`'s text, `walFilesR`'s parts but `walNamed`) and a
  third disjunct of `memberAreasLeft`, `walAreaUnnamedA ∗ dataAreaLeftA a d false`; `bootstrap.wp_proof_dist`'s
  docstring sentence (a widening of the 2026-12-04 text, interim until #85); `notes/audit.md` row; exact before/after
  in `notes/etcd-crash-b4-trusted.md` §2; `dist-axiom-diff --check` ok (allow line notes the case). Targeted build
  (BootLeftS, bootstrapDist, BootDist) green.
- **Internal (class (a)), WIP:** `walNoSaveF`'s left arm: `∀ d, o = some d → walNoSaveD d` ∗ (`o = none` ∨ `blank =
  true ∗ walNamed h.dir i` ∨ `blank = false`, the unnamed arm); `walAreaUnnamedK` (BootLeft) and case (C) of
  `wal.bootResLeftK` (hNS's fresh Pre) and of `memberAreasLeft0`; `walFilesR_splitK` also gives `walNamed`;
  `walHistH_named`; `memberFirst_walCrash` now: absent ∨ a `walNoSaveD` WAL ∗ (`blank = true ∗ ∃ i, walNamed (old W)
  h.dir i` ∨ `blank = false`); `walAreaUnnamedA_intro`; `walNotTornBoot.law`'s text unchanged (over `walNoSaveF`, so it
  covers the new arm; docstring says so). `cleanupWAL`'s `wal.broken.*` IS covered by `walAreaRes` (every `nm.<sfx>`,
  `BrokenSlot`).
- **Build:** targeted build of 734535912b: WalNoSaveCrash green; MemberSlotAlloc failed at :284 (case (B) `iright` →
  `iright; ileft`), fixed in the last commit, **not rebuilt** (budget). First: rebuild MemberSlotAlloc + MemberCrashBoot,
  then a full build, `tcb-report --check` (expect 331/0/74: the new definitions are not axioms/sorry/opaque),
  `tier-check --check`. Packet §3 before/after for `wal.bootResLeftK` (hNS fresh Pre) not yet written.
- Next (unchanged): the old→new-generation `walNamed` transfer (`walCrash` keeps `named`; the row now carries the old
  generation's `walNamed`), `memberWal_crashBoot`, F0's data half.

## START HERE (S16, agent B4-S16, 2026-12-04; S15 below)

- **Built green (targeted, fk-lean1):** `WalRecsHBlank`, `WalNoSaveCrash`, `MemberSlotAlloc`; full build of 6763593cd5 green (20261204-135601-1450554); `tcb-report --check` 331/0/74, `tier-check --check` ok (204).
- **Task 1 done:** `walHistH_crash_blank`, `memberFirst_walCrash` (now: absent ∨ `blank = true` ∗ a WAL at inc 0 with
  `walNoSaveD`), no sorry.
- **Gap 2 done (packet §3 entry "The slot's WAL row carries a blank WAL's facts"):** `walNoSaveD d` (H = [], cut 0,
  `walMetaEnc id cid` metadata, sized) in `walNoSaveF`'s left arm (was `walBlank`), the right arm also says `h.md =
  walMetaEnc id cid`; `walFilesR_splitK` gives `cut = 0`; `wal_bootResLeftD_splitK` (B) establishes it.
- **Gap 3 recorded as hypothesis** `walNotTornBoot.law` (WalNoSaveCrash; packet §3, OPEN internal obligation, WT-1
  route (1) later): `walCrashWal h.W W' ∗ walNoSaveF h blank ⊢ (both back) ∗ □ (walTornI (W := W') h.dir 0 -∗ False)`
  (apply before `memberFirst_walCrash`: the WAL crash lemmas consume the crash view).
- **Gap 1, last step proved:** `walAreaFreshA_intro`, `walAreaBlankA_intro` (+ `walFilesFactsC_noSave`,
  `walAbsentI_walAbsent`): the area at `W'` from its pieces. **Not done:** the `walBootCrash` composition
  (`walInv_crash` keeping `walStart`/boot files/tokens, the claims from `crashRest_treeS'`, `bootFo_of`), the data half.
- **HARD STOP (design step false in Lean), for the coordinator:** `walAreaBlankA_intro` needs `walNamed (W := W')
  h.dir 0`, which has **no source** when the WAL survived a crash in `Create`'s window between its rename and the
  parent's fsync: AbsDisk's trusted `walCrash` keeps `named = false` (`Impl.lean:197-203`; `walDurFresh` has `named :=
  false`), and only a write-mode `ReadAll`'s `"WalNamed"` step sets it. The row cannot exclude it (`hNS`'s callee
  passes through that state), and `walAreaFreshA` needs `walAbsent`. So F0's case (B) is unprovable for that state
  under the trusted `walAreaBlankA` (its `walFilesR` has `walNamed`). Options: (a) `walAreaBlankA` with a
  `walFilesR` variant without `walNamed` (trusted change; Go: `bootstrap` on a blank WAL `Discard`s it, a rename that
  needs no durable name; check the specDist proof's uses of `walNamed`); (b) a crash-boot naming step in AbsDisk
  (trusted semantics change: a name visible after a kill is in the page cache only, a power loss may revert it, so
  likely false); (c) F0 gives the restart image there (no). Decide before the composition.
- Next: the decision on named; then `memberWal_crashBoot` (walInv_crash → walBootCrash, keeping the area), F0's data
  half (S13's plan), `memberFirstL`'s rebuild. A's hypotheses unchanged (`hF0`, `hR`, `hNS`, `hServe`, `hCrashC`).

### S15 (agent B4-S15, 2026-12-04)

- **Full remote build of aa1a752aa0 green** (fk-lean1, 68799 jobs, report 20261204-133035-1442197): S14's DbKeep
  wiring builds everywhere (the `--leaves` of the files changed since c272034fe8 were nearly the whole tree, so the
  full build is the check). `tier-check --check` ok (204 known). `tcb-report --check` **not run** (coordinator: past
  budget; expect 331/0/74, nothing trusted changed since S13's check).
- **F0 WAL half: unbuilt draft, b1e3d6c00d** (started before the coordinator's stop; extend only once it is told to
  resume): `storage/WalRecsHBlank.lean` `walHistH_crash_blank` (walHistH h [] true across walCrashWal: absent, or
  the WAL at inc 0 with H = [], cut 0, h.md, sized), and `etcdserver/WalNoSaveCrash.lean` `memberFirst_walCrash`
  (walNoSaveF's arms → absent ∨ blank image ∨ the empty history). Both imported by nothing: build target
  `Proof.go_etcd_io.etcd.server.v3.etcdserver.WalNoSaveCrash` first; revert if it can't be fixed cheaply.
- **Gaps found reaching `wal.bootResLeftD`'s WAL area (possible hard stop, for the coordinator):** (1) the area at
  `W'` needs `walBootCrash` (`BootCrash.lean`, used by nothing yet) over `crashRest_treeS'`'s claims; (2) case (B)'s
  `walFilesR` needs facts `walNoSaveF`'s left arm lacks (metadata `walMetaEnc id cid`, `sized`, `H = []`), an
  internal strengthening of the row (and of whatever establishes it); (3) **`walFilesR`'s
  `□ (walTornI dir 0 -∗ False)` has no source at a new generation**: the torn authority is inside `walInv`, and
  `walTornRes_insert` (ValidSnapshotEntries' pin) may add `(dir, 0)` later, so a plain persistent wand is not
  provable without a new WAL ghost fact; the trusted `walAreaBlankA` asks for it. Decide before more F0 work.

## S14 (agent B4-S14, 2026-12-04)

- **`DbKeep.lean` builds, no sorry** (47fea6b9ac; fixes: `durSt` projections in `csStartRes`; `boltImageRcpt`'s
  persistence needs `go.Semantics` at `L`; `dbKeepF_alloc` now `-∗ |={E}=>`: `|==>` in a statement is not a
  modality for `imod`).
- **Wired (6fc5865708; packet §3 entry "The `db` file in the first start's slot"):** `snapLeftK` (BootLeftS:
  `snapLeft` without `dbLeft`), `memberLeftK` uses it (so `wal.bootResLeftK`, `hNS`'s fresh `Pre`, changes; trusted
  `wal.bootResLeftD` unchanged); `SrvKeep.dataDbRow e ms n blank`, `dataKeepF h dd blank e`, `srvKeepAt .first false s
  e` passes `e`; `MemberSlotAlloc.snapLeft_splitDb`, `dataLeft0_splitK (E) ⊢ |={E}=> … ∗ dataDbRow false ms 0 blank`.
- **Built:** targeted remote build of `crash.MemberSlotAlloc` green at 6fc5865708 (fk-lean1). **Not run (budget):**
  `etc/importers.py --leaves` of the changed files, the full remote build, `tcb-report --check` (expect 331/0/74),
  `tier-check --check`. Next agent: run those first (MemberCrashBoot unfolds `wal.bootResLeftK` but only moves it whole).
- **F0 (task 3), plan unchanged:** S13's bullet below (WAL half; data half with db at e=false from `dbKeepF_crash`,
  at e=true from `fileHoldsMDur_crash`/T10; `namesOf_nil_settled`; `memberFirstL`'s rebuild, §8; open point: the
  inode list `D` of `crashRest`, db's inode taken first or shown distinct).
- A's hypotheses unchanged: `hF0`, `hR`, `hNS`, `hServe`, `hCrashC`.

### S13 (agent B4-S13)

- **§12 decided: (a)** (keep `BootLeftS`'s settled copies; trusted text unchanged; recorded in §12).
- **Full build of aef27766ba green** on fk-lean1 (68797 jobs, report 20261204-131318-1435749). Checks at aef27766ba: `tcb-report --check` 331/0/74 matches; `tier-check --check` ok (204 known); `dist-axiom-diff --check` ok.
- **Task 2 (`e = false` db row), started before the coordinator's stop, UNBUILT:** de47eb3049 adds
  `etcdserver/DbKeep.lean` (defs tier, imported by nothing yet): `dbGoodI blank f` (a crash candidate is `initLeft`
  while `blank = false`, or a `boltImage` at ∅/meta-only, any D if `blank`, with `boltImageRcpt`), `dbStOk` (□ every
  `FileCrashedR` candidate of the `CState` is `dbGoodI`), `dbTie js hs n s` (at every K over `hs`'s entries below
  `n`, `db` naming a file means it is `sIno s`), `dbKeepF js hs n blank` (`ghostVar γk ½ s ∗ invResS s ∗ dbStOk ∗
  dbTie ∗ (thread half ∗ thrResS ∨ True)`), `dbKeepF_alloc` (from `dbLeft` at a settled claim, via
  `csStartRes_split`, `durSt_crashed` = `fileCrashed_dur` through `RunsSub`) and `dbKeepF_crash` (`metaRes_take` →
  `osFileStart` → `dbLeft i blank` at L'; receipt by `boltImageRcpt_gen`). First step: build target
  `Proof.go_etcd_io.etcd.server.v3.etcdserver.DbKeep` and fix it. If it can't be made to build, revert it.
- **Design choices for the row (to review):** keyed by the claim `(js, hs)`, not a path, so `csInv`'s `FileAt`
  root restriction does not apply (`member/snap` is not a root; no change to Proof/os). The ghost-name tie: the
  callee cannot share the row's existential `γk`, so the row holds the thread's half too (`∨ True` once it is lent
  out), and the callee takes it the first time it opens the slot. Wiring, not done: `dataKeepF` gains `e` and holds
  `dbKeepF js hs n blank` when `ms` has `js` and `e = false`. The callee's `dataLeftK`/`memberLeftK` then need a
  `snapLeftK` without `dbLeft`'s resources: a change to `wal.bootResLeftK` (Spec, the pre of `hNS`), so a packet §3
  entry. `dataLeft0_splitK` becomes `|==>` (it calls `dbKeepF_alloc`).
- **F0 (task 3), not started.** Pieces: the WAL half (`walInv_crash`, `walAbsent_crash_keep`,
  `walDiskAt_crash_blank_keep`, a crash lemma for `walHistH h [] true` from `walHistH_crash`); the data half
  (`crashRest_region'` on `dataKeepF`'s halves → `dataLeftH` gives the names; `.touch` from `fileStart`, as
  `trFile`; db at e=false from `dbKeepF_crash`, at e=true from `fileHoldsMDur_crash`/T10); `namesOf_nil_settled`
  for the new settled claims; then `memberFirstL`'s rebuild (§8's table). Open point: the inode list `D` of
  `crashRest` (db's inode must be taken before the others, or be shown distinct from them).
- A's hypotheses unchanged: `hF0`, `hR`, `hNS`, `hServe`, `hCrashC`.
- On fk-lean1 a `lean --server` (a `lean-check` of `MemberSlotAlloc` in our worktree, left by an earlier session)
  was still running: stop it with `etc/lean-check.py --stop` in `~/grove/wt-etcd-crash-b4-2026-12-04`.

### S12 (S12, agent B4-S12, 2026-12-04)

- **Hard stop (§12), nothing in Lean changed.** Option 2 (narrow only `wal.bootResLeftD`'s parts) is false in Lean at
  step 2: `wal.bootRes_bootResLeftD` has a user the plan missed, `etcd_dist.bootstrapContract_of_specDist`
  (`etcd/dist/BootDist.lean:122`), which derives `bootstrapContract` (pre `wal.bootRes cfg`, `InvBoot.lean:656`,
  shared with every non-dist line) from the axiom `bootstrap.specDist` (pre `wal.bootResLeftD cfg`). Narrowed, the
  axiom's pre needs the data directory's claim settled, which `memberAreasFresh` (any log) does not give: the bridge
  stops proving, and with it `bootPremiseDist_of_specDist`'s users (`dist/server/MainLogger.lean:158`,
  `dist/putgetk/Member.lean:332`, `dist/crash/MemberCrashBoot.lean:373`, the restart path). Options in §12.
- **Built state unchanged:** b51b76e231 (`MemberSlotAlloc` checks); the 34 leaves of `/shared/tmp/b4s11-leaves2.txt`
  over it: **green** (fk-lean1, commit 7dcd8231c8, exit 0, 13:11 UTC; log `/shared/tmp/b4s12-leaves-build.log`).
- **Not started:** option 2's steps (S11's text below), F0.

### S11 (agent B4-S11, 2026-12-04)


- **Done:** `MemberSlotAlloc` checks (fk-lean1 `lean-check -a --fast`, 0 errors; b51b76e231): S10's WIP fixed
  (`wal_bootResLeftD_splitK` now `|={E}=>`, a `|==>` in its statement was not a modality for imod; `osCommitLb_zero`
  needs `(L := hG.goose_localGS)`; `dataSubClaims`' match by `simp only`; `rw [e2]` after the refine). A remote build
  of the 35 leaves of `etc/importers.py --leaves --git c57a523e0c` (`/shared/tmp/b4s11-leaves.txt`, log
  `/shared/tmp/b4s11-leaves-build.log`) did not run: the list holds a non-target, `notes.axiom-review.c-i1-swap.SwapRev`;
  rerun with `/shared/tmp/b4s11-leaves2.txt` (34, that line dropped). So nothing past `MemberSlotAlloc` is verified.
- **Hard stop (§11), decided by the coordinator: option 2.** Narrowing `wal.bootRes` in place is false
  (`bootFs.touchData.law`'s post after `TouchDirAll`'s probe is not settled). Plan, not started:
  1. In `BootLeft.lean` put `namesSettled` (move it and `namesSettled_of_nil`, `namesOf_nil_settled` from
     `BootLeftS.lean` into `BootLeft.lean`) at the claim binders of `memberLeft` (`js, hs`), `dataLeft` (`jm, hm`)
     and `dataAreaLeftA` (`jd, h`): exactly S10's `memberLeft0`/`dataLeft0`/`dataAreaLeftA0` texts. Leave
     `wal.bootRes`/`memberAreasFresh`/`dataAreaLeft`/`dataAreaFresh` unchanged.
  2. Replace `wal.bootRes_bootResLeftD`/`memberAreasFresh_left` by the honest form: the fresh areas' body with the
     data claim settled `⊢ memberAreasLeft` (S10's `memberAreasFresh0_left0`'s proof), stated with the components
     (no new predicate). Fix `dataAreaFresh_left` (dataLeft_empty has no nested claim: unchanged).
  3. Delete `BootLeftS.lean`'s copies (`memberLeft0`, `dataLeft0`, `dataAreaLeftA0`, `memberAreasLeft0`,
     `wal.bootResLeftD0`, `memberAreasFresh0`, `wal.bootRes0` and their lemmas); keep `memberLeftK`/`dataLeftK`/
     `dataAreaLeftK`/`osNames_halves` (move to BootLeft or keep the file for them). Users: `WalAreas.lean`
     (`walAreasFresh_boot`: give `memberAreasLeft`/`wal.bootResLeftD` directly from the fresh facts and
     `namesOf_nil_settled V hV`), `MemberFirstShare.lean:54,136`, `MemberGen.lean:98,112,124` (`memberFirst` carries
     `wal.bootResLeftD`), `MemberBoot.lean:109`, `MemberSlotAlloc.lean` (`dataLeft0_splitK` → `dataLeft_splitK`,
     `wal.bootResLeftD0` → `wal.bootResLeftD`).
  4. The axiom docstring (`bootstrapDist.lean:119-121`, `Spec/.../bootstrapDist.lean:12-21,62`): "`wal.bootRes` is
     an instance" → "the deployment's fresh areas (claims with empty logs) are an instance, proved at the start".
  5. `notes/etcd-crash-b4-trusted.md` new section "Settled narrowing, 2026-12-04": exact before/after of
     `memberLeft`, `dataLeft`, `dataAreaLeftA` and the docstring, plus why; one separate commit "trusted: settled
     narrowing of wal.bootResLeftD (Frans 2026-12-04; Upamanyu pending, #50)".
  6. Rebuild `MemberSlotAlloc`, then the leaves, full build, `tcb-report --check` (331/0/74), `tier-check --check`,
     `dist-axiom-diff.py --check` (update the B4 line of `etc/dist-axiom-diff-allow.txt` if the axiom's text moves).
- **Not started:** F0 (as S10 below).

### S10 (agent B4-S10, 2026-12-04)

- **Done, built green:** §10.1's settled variant (commit after c57a523e0c; fk-lean1 targeted build of the 35-module
  cone, exit 0, 12:34 UTC). `etcdserver/BootLeftS.lean`: `namesSettled`, `namesOf_nil_settled`, derived
  `memberAreasFresh0`/`wal.bootRes0`, `dataLeft0`/`memberLeft0`/`dataAreaLeftA0`/`memberAreasLeft0`/
  `wal.bootResLeftD0` (each `⊢` its trusted original; trusted text unchanged: the claims are bound existentially, so
  "settled" sits at each claim's binder, not as one `∗`-conjunct). Threaded: `walAreasFresh_boot` (gives the settled
  form), `memberFirst` (`wal.bootRes0`), `memberFirstL`/`memberGen_boot.law`'s first arm (`wal.bootResLeftD0`).
- **WIP, unverified (last commit):** the data row wired. `dataKeepF` holds **half** of each claim (`dataSubClaims`);
  the callee's `wal.bootResLeftK` takes `dataAreaLeftK` (the other halves + the files), so the files tie to the
  slot's claims by `osNames_agree` (§10.1's open point, settled this way). `walNoSaveF h blank` (§10.3);
  `srvKeepAt`'s `.first false` = `∃ h blank, … walNoSaveF h blank ∗ dataKeepF h dd blank ∗ …`;
  `wal_bootResLeftD_splitK` (now `|==>`, from `bootResLeftD0`) builds `dataKeepF` at `n = 0` via
  `dataLeft0_splitK` (`MemberSlotAlloc.lean`). Packet §3 entry written (`etcd-restart-axioms-packet.md`, before §4).
  The one remote build (target `MemberSlotAlloc`) failed in `BootLeftS.lean:127` (`osNames_halves`: stuck instance);
  fixed by `(GF := GF)`, **not rebuilt**. Next: rebuild `MemberSlotAlloc`, fix what follows (likely in
  `dataLeft0_splitK`'s pure `rw`s, `snapLeft_pure`, splitK's `letI` scoping), then the leaves of
  `etc/importers.py --leaves --git c57a523e0c` (167 modules; SrvKeep's importers), full build, tcb (331/0/74), tier.
- **Not started:** F0 (WAL half, data half from `dataLeftH` via `crashRest_region'`, backend at `e = true`,
  `memberFirstL`'s rebuild, now settled: `namesOf_nil_settled`). **`e = false` db row:** coordinator chose route (c)
  (BB-1, `/shared/tmp/coord-03/bb1-open-crash.md`): the slot holds `dbInitKeep js` from minibolt's `csInv`
  (`Proof/os/CrashSt.lean:535`, `csInv_crash_keep`); risk: `csInv` needs `member/snap` a root (`FileAt`,
  `CrashFile.lean:181`). Not started; no `hDbInit` stated. A's hypotheses unchanged: `hF0`, `hR`, `hNS`, `hServe`,
  `hCrashC` (`hNS`'s fresh `Pre` and `hF0`'s target changed statement, packet §3).

### S9 (agent B4-S9)

- **S8 verified green** after one fix (6de8a4033e: `MemberCrashBoot`'s post takes `memberNmOk`'s `kvCongr` half,
  `nodeBootG` at `memberClD` by `iExactEq`): the 34 leaves of `/shared/tmp/b4s8-leaves2.txt` built on fk-lean1
  (exit 0, 11:56 UTC), including `MemberFirstShare`, `MemberCrashBoot`, `EtcdBootCOff`.
- **§7's data row: defined, not wired** (SrvKeep.lean: `DataSub`, `dataHs`, `touchP`, `dataLeftP` (the name shape
  at `valAfter K`), `dataLeftH` (at every `K` keeping the entries below `n`), `dataKeepF h dd blank` (the claims of
  `dd`, `member`, `member/snap` once made, `osCommitLb n`)). Not in `srvKeepAt`'s `.first false` row, because
  **`srvKeepFirst_alloc` cannot establish `dataLeftH` from `wal.bootResLeftD`** (§10.1): the fix is internal
  (carry the claims' settledness from the generation's start), a session of statements; not started.
- **F0's `e = false` `db` row: hard stop** (§10.2): bbolt has no crash promise for `Open` creating the file
  (`Open.spec` is a plain triple; `Open.specC` opens an existing file only).
- **Next:** §10.1's settled variant (`wal.bootRes0`/`wal.bootResLeftD0`, `memberFirst`/`memberFirstL`,
  `walAreasFresh_boot`'s `V.2 = []`), then wire `dataKeepF` with `walNoSaveF h blank` (the S9 draft of that wiring
  is in §10.3), then `srvKeepFirst_alloc` at `n = 0`, then F0's WAL half (independent of the data row: can go
  first). A's hypotheses unchanged: `hF0`, `hR`, `hNS`, `hServe`, `hCrashC`. Full build of 6808fec4d9 green on
  fk-lean1 (68795 jobs, report 20261204-120407-1393051); `tcb-report --check` 331/0/74, `tier-check --check` ok.

### S8 (agent B4-S8)

- **S7's trusted `snapLeft` change built** (46575a463e, targeted: `BootLeft`, `bootstrapDist`, `NewServerDistCanonical`,
  `MemberGen`, `EtcdBootCOff`; fk-lean1 exit 0, 11:50).
- **S8: §9 option 1 + `nodeBootG` written** (e09ec88576; packet §3 entry 2dbdca9cd1). `memberNmOk γk ρ` (kvCongr +
  `ids.gen`) in `memberKrOk`, `memberKeepR`, `memberRestart`, both arms of `memberGen_boot.law`; `memberBoot_ofK`/
  `_of_sliceK` and `memberRestartFacts_alloc` return the gen equation. `memberSlotIds C id γd L` (snapLoc, `idPfxOk`,
  `idPfxInv C.gen`, `nodeBootG`) in `memberGenSlot`'s booted arm, `memberKeepFOf`, `memberKeepFF`, `memberKeepF0`;
  the boot fills it at both arms (`MemberCrashBoot.lean`). `memberDistFacts c d boot i` holds `nodeBootG`.
  `idClusterN_sub_bootMask` moved to `MemberBoot.lean`. **Build: unverified.** The leaves build of 2dbdca9cd1
  (`/shared/tmp/b4s8-leaves2.txt`, 34 targets; `etc/importers.py --leaves --git 46575a463e`, minus the `notes.` one)
  failed only at `ClusterStartC.lean:55` (no `InvGS` for `nodeBootG`); fixed by a local `gooseInvGS` instance in the
  next commit (WIP), whose rebuild was started detached and not read (`remote-build.sh --status
  etcd-crash-b4/2026-12-04`). Modules after `ClusterStartC` (`MemberFirstShare`, `MemberCrashBoot`, `EtcdBootCOff`)
  were not reached; the etcdstart/`MemberKeepSlot`/`MemberBootHolds` side had not failed by then.
- **Next:** if red, fix (likely spots: `MemberCrashBoot.lean` new `memberSlotIds` blocks, `MemberFirstShare.lean`'s
  slice re-pack, `Alloc3`'s `memberBoot_of` tactic proof). Then §7's data row (`dataLeftH`, the `.first false` row,
  `srvKeepFirst_alloc`, `wal.bootResLeftK`'s data half) and F0's rows (§8 table); not started. B4R-1's design
  (`/shared/etcd-grove-b4r/notes/etcd-crash-b4r.md`) takes option (d) for B4-R and shares the `walNoSaveF` shape and
  this `idPfxInv` fix: coordinate. A's hypotheses unchanged: `hF0` (keep now has `memberSlotIds`), `hR`, `hNS`,
  `hServe`, `hCrashC`. No full build, tcb or tier check this session.

### S7 (agent B4-S7)


- **S7 done:** trusted `snapLeft` narrowing (own commit; Frans, Upamanyu #50): `snapLeft js hs blank` gains
  "no name outside `snap.snapDirNames` is a directory at any `valAfter js K`"; `etcd-crash-b4-trusted.md` §1/§2
  updated. No other user builds `snapLeft` (the fresh case uses `dataLeft`'s member-absent arm). Checked locally with
  `lean-check` on `BootLeft.lean` only (see the commit message for the outcome); **no remote build yet**: next agent
  runs the targeted build (`BootLeft` and its importers: `MemberGen`, `bootstrapDist`, `NewServerDistCanonical`).
- **§8's proposal does not go through as written (§9).** Not started: `memberGenSlot`/`memberKeepFOf` additions,
  `nodeBootG`, §7's data row, F0. A's hypotheses unchanged: `hF0`, `hR`, `hNS`, `hServe`, `hCrashC`.

## 12. S12 hard stop: option 2 breaks `bootstrapContract_of_specDist` (agent B4-S12, 2026-12-04)

Option 2's step 2 ("restate `wal.bootRes_bootResLeftD` for settled fresh areas only and fix its users") has a user
that cannot be fixed without a change beyond option 2: `etcd_dist.bootstrapContract_of_specDist`
(`Proof/.../etcd/dist/BootDist.lean:78-122`). It proves `bootstrapContract cfg U γ id ctxs N dir` (a defs predicate,
`etcdserver/InvBoot.lean:656`, whose triple's pre holds `wal.bootRes cfg`; also `bootstrapContractF`) from the axiom
`bootstrap.specDist` (pre `wal.bootResLeftD cfg`) by `iapply wal.bootRes_bootResLeftD $$ Hwal`. With
`dataAreaLeftA`'s claim `(jd, h)` settled, `wal.bootRes cfg ⊢ wal.bootResLeftD cfg` is false (`memberAreasFresh`'s
claim has `∀ b, h.cur !! b = none` and any log: §11's `.touch` example). Users of the bridge
(`bootPremiseDist_of_specDist`): `dist/server/MainLogger.lean:158` (the dist server), `dist/putgetk/Member.lean:332`,
`dist/crash/MemberCrashBoot.lean:373` (the restart path's `NewServer`). No top-level statement names
`bootstrapContract` (docstrings only), but `NewServerDist`'s `#Hboot` and every dist member's `NewServer` call do.

Also false: settling only the nested claims (`memberLeft`'s `js`, `dataLeft`'s `jm`), which keeps
`memberAreasFresh_left` true (a fresh directory has no nested claim): `dataLeft0_splitK` (`MemberSlotAlloc.lean:85`)
uses the outer claim's settledness (`hsd`, the `e1` rewrites) for `dataLeftH`'s `dd` level, and nothing about the
outer claim's crashes follows from `memberAreasFresh`.

**Coordinator's decision (etcd-grove-03, 2026-12-04, recorded by B4-S13): (a).** The trusted text stays unchanged;
the derived settled copies in `BootLeftS.lean` stay, each proved to imply its trusted original. Option 2's steps
(S11's plan) are dropped.

Options (as S12 listed them):
- (a) Keep S10's state (the trusted text unnarrowed; `BootLeftS`'s settled copies, each `⊢` its trusted original;
  b51b76e231 builds through `MemberSlotAlloc`). Cost: the derived copies (the "parallel predicates" objection).
- (b) Option 2 plus `bootstrapContract`'s pre settled: no, `bootstrapContract` is also produced from the axioms over
  `wal.bootRes` (`bootstrap.wp_proofOne`, `wp_proofUnserved`) and consumed with `wal.bootRes` from `NewServer`'s pre:
  a narrower pre there breaks its producers, a wider one its consumers.
- (c) Option 1 (narrow `memberAreasFresh` too, the deployment's start gives it; restate `bootFs.touchData.law`'s post
  and `touchMember.law`'s pre over an after-touch predicate): `bootstrapContract_of_specDist` then holds; §11's cost.
- (d) The dist line's `bootstrapContract` replaced by one whose pre is `wal.bootResLeftD` (the axiom's own), threaded
  through `NewServerDist`'s `#Hboot` and its producers (the dist line's areas come from `WalAreas`' start, settled):
  a larger restatement of the dist line's internal specs.

## 11. S11 hard stop: narrowing `wal.bootRes` in place makes a proved law false (agent B4-S11, 2026-12-04)

Frans's decision (2026-12-04): put `namesSettled` into the trusted definitions in place (`dataLeft`/`memberLeft`/
`dataAreaLeftA` under `wal.bootResLeftD`; `memberAreasFresh` under `wal.bootRes`), drop `BootLeftS`'s copies, keep
`wal.bootRes_bootResLeftD`. The `wal.bootResLeftD` half is consistent (its only producers are `memberAreasFresh_left`
and S10's settled copies). **The `wal.bootRes` half is false in Lean at one place:**

- `bootFs.touchData.law` (`BootParts.lean:347`, proved by `bootFs.touchData_law_holds`, `BootFsLaws.lean:39`; a
  hypothesis `h_etcdserver_bootFsTouchData` of the server's `Link`, through `bootstrap.wp_proof`, the proved
  non-crash `bootstrap`) has `wal.bootRes cfg` as **both** pre and post: after `TouchDirAll(cfg.DataDir)` the
  start again. The post's data-directory claim is the merge of `.touch`'s claim after `IsDirWriteable`'s
  `WriteFile`+`Remove` (`hM`): its log holds the create and the remove, so at a kept set `K` holding the create
  only, `hM.valAfter jd K ".touch" = some (.file _) ≠ none = hM.cur !! ".touch"`: **not `namesSettled`**. (True of
  Go: a crash between the two leaves `.touch`; that is why `touchLeft` exists.) Narrowing `memberAreasFresh` makes
  the law's post false, `touchData_law_holds` stop proving, and the `Link` hypothesis false (vacuous linked results).
- Nothing else breaks: the other producers of `memberAreasFresh`/`wal.bootRes` are the adequacy's
  (`lib/etcdstart/WalAreas.lean`, which already proves the settled form from `V.2 = []`) and `wal.bootRes_intro`
  users (`StartRes`, `MemberSplit`), which pass a `memberAreasFresh` through. The axioms over `wal.bootRes`
  (`bootstrap.wp_proofOne`, `wp_proofUnserved`) would only claim less; `bootstrap.wp_proof_dist` takes
  `wal.bootResLeftD`.

Options (decision needed; none applied):
1. Narrow both in place as decided, and restate the non-crash `bootstrap`'s after-touch state: `touchData.law`'s
   post and `touchMember.law`'s pre (an unproved hypothesis: a weaker pre, so it claims more, still true of Go) over
   a predicate for "the fresh areas after `TouchDirAll(d)`" = today's `memberAreasFresh` text without the settled
   conjunct, with `memberAreasFresh d ⊢` it. Honest (a different program point), but a second predicate beside
   `memberAreasFresh` differing by one conjunct (the "no parallel predicates" rule).
2. Narrow only `wal.bootResLeftD`'s parts in place; leave `wal.bootRes`/`memberAreasFresh` as they are; the
   deployment start (`walAreasFresh_boot`) gives `memberFirst` the narrowed `wal.bootResLeftD` directly (from the
   fresh facts and `namesOf_nil_settled`), so no fresh copy exists. Cost: `wal.bootRes_bootResLeftD` no longer
   holds as stated (a fresh claim with a non-empty log is not settled); the axiom's docstring "`wal.bootRes` is an
   instance" becomes "the deployment's fresh areas (empty logs) are an instance", proved at the start.
3. Narrow both, and let `TouchDirAll(d)`'s law consume the settled fact differently: no candidate found that keeps
   `wal.bootRes` as the after-touch state (any `∀ K` settledness fails on the probe's log).

## 10. S9 findings (agent B4-S9, 2026-12-04)

**10.1 `srvKeepFirst_alloc` cannot put the data claims in a `dataLeftH` row as §7 has it.** `dataLeft h blank`
(trusted, `BootLeft.lean`) speaks of the claims' current entries (`h.cur`) only; their histories (`h.boot`,
`h.ents`) are unconstrained, and a crash keeps only the committed entries, so `h.valAfter j K b` for a `K` holding
just the entries below a commit bound can differ from `h.cur !! b` (a name in `h.boot` removed by an uncommitted
entry comes back). At the allocation there is no `osCommitLb` past the claims' entries (no sync), so `dataLeftH` at
any `n` does not follow. What is true: at both places the claims arise their histories are empty: the deployment's
start (`walAreasFresh_boot`, `hV : V.2 = []`, `WalAreas.lean:125`) and a crash (`crashRest_treeS'`: `namesOf V'`
with `V'.2 = []`, `namesOf_nil_valAfter`, `os/CrashFile.lean:296`), and nothing writes `dd`'s names between the
generation's start and the allocation. **Fix (class (a), no trusted text):** an internal settled variant, each of
the three claims with `∀ K b, h.valAfter j K b = h.cur !! b` (`wal.bootRes0`, `wal.bootResLeftD0`, `⊢` the trusted
ones), carried by `memberFirst` (from `walAreasFresh_boot`, strengthened internally) and `memberFirstL` (F0 builds
it from the crash); `srvKeepFirst_alloc` then gives `dataLeftH … 0 blank` from `dataLeft`'s pure parts. Also open:
the `.touch`/`db` files' resources stay with the callee (`wal.bootResLeftK`'s data half, at the claims' current
entries) while the claims go to the slot; the K-half then needs a tie to the slot's claims (or the callee reads it
off the slot when it first opens it): to decide with the wiring.

**10.2 Hard stop: F0's `e = false` `db` row.** `dbLeft i false` at the crash needs `db`'s durable bytes (absent,
`initLeft`, or `fileHoldsMDur` at `∅`/meta-only). Before the backend's move (`e = false`) the file is `Open`'s
(`init` writes it). bbolt supplies `Open.spec` (`Spec/go_etcd_io/bbolt/Open.lean:61`, a plain triple; at `D = ∅` it
creates the file, and a crash inside it is not specified) and `Open.specC` (crash mode, an existing settled file
only). Missing: a crash-aware `Open` over an absent (or `initLeft`) file whose every step leaves the file absent,
`initLeft` with every byte durable, or a database `fileHoldsMDur` at `∅` (the shape `ApiInitLeft.lean`'s header
argues), as a keep the slot can hold (§7's `dbInitKeep`). A bbolt-side spec, provable from `Open`'s proof only if
that proof is made crash-aware; otherwise an axiom (trusted). Coordinator's call; F0's other rows do not depend on it.

**10.3 The wiring S9 drafted and reverted** (so the tree builds): `walNoSaveF (h) (blank : Bool)` with
`o = some d → … ∧ blank = true` in its left arm and `walHistH h [] true ∗ ⌜blank = true⌝` in its right one, and
`.first false`'s content `∃ (h : WalH GF) (blank : Bool), … ∗ walNoSaveF h blank ∗ dataKeepF h dd blank ∗ …`.
`wal_bootResLeftD_splitK` takes `blank = false` in case (A) (`o = none`) and `true` in case (B) (`walDiskAt_crash_blank_keep`
may keep a blank WAL at any `o = some d`, so the data must be a blank start's leftovers whenever a WAL may exist).

## 9. S7 finding: `idPfxInv` at the cluster's `gen` is not available at the restart arm's slot allocation

- `memberSliceK` at `L'` needs `idPfxTok C.gen pfx ∨ idPfxInv C.gen pfx`. The boot's `#Hpfxi` (`MemberCrashBoot.lean`
  first arm ~l.326, restart arm ~l.702) is `idPfxInv ρ.ids.gen ρ.ids.pfx`. `memberGen_boot.law` (`MemberBoot.lean:91`)
  relates `ρ` to the cluster only by `kvCongr ρ.rd.kv C.γk`, which has no `ids.gen` (nor `cnt`, `fs`);
  `restartNames` (`InvRestart.lean:1080`) has no `ids.gen` either.
- First arm: fixable locally: `memberGen_boot_law_holds` (`MemberBootHolds.lean:52`) can turn the slice's
  `idPfxTok ∨ idPfxInv` into `#Hpi` before `memberBoot_of_sliceK` (`memberSliceK` takes either), and the law's first
  arm can return `idPfxInv C.gen pfx` itself (a class (a) change to an internal law). `idPfxOk`: `idKeyFact_pfxOk`
  (`etcdstart/Restart.lean:178`) on `#Hidc`, `#Hidk` at mask `⊤ \ memberGenN` (`idClusterN_sub_bootMask`);
  `ρ.ids.key.1 = ρ.ids.pfx` by `IdNames.key`. `snapLoc`: `%Hsloc` (`{C.γ with reg := r}.snapLoc = C.γ.snapLoc`).
- Restart arm: the slot is allocated at `.restart false false` in the same `memberGenSlot` arm, and nothing stops
  its phase from being `.first _ _ _` at the crash (the phase is `hNS`'s to move; `srvKeepAt`'s `.first false` content
  does not mention the key). So the facts must be in the arm unconditionally, and the restart arm has no
  `idPfxInv C.gen _`. Options: (1) track `ids.gen = C.γk.ids.gen` through the restart chain: `memberKrOk` (add
  `k.ρo.ids.gen = γk.ids.gen`), `memberKeepR`'s and `memberRestart`'s pure part, `memberGen_boot.law`'s two arms,
  `memberRestartFacts_alloc` (`ρ.ids.gen = ρo.ids.gen`) and the restart crash proofs that build `memberRestart`
  (class (a), plumbing, many sites); (2) make `.first` phases impossible under a restart key (`srvKeyR` false at
  `.first`, `srvKeepAt`'s `.first` content stating the key admits the phase: needs a witness `SrvKN`, awkward);
  (3) split `memberGenSlot`'s booted arm by allocation kind: does not help (2's gap remains). Recommended: (1).
  Coordinator's decision.
- `nodeBootG`: `memberClusterFacts C` has no member id; the boot copies it out of `memberGen`'s `clusterFacts`,
  which has no `nodeBootG`. A per-member route: add `nodeBootG … (memberIdD d i) …` to `memberDistFacts`
  (`ClusterStartC.lean:50`, persistent, carried by `memberPcD` to every generation) and pass it to the crash
  handler beside `memberClusterFacts` (`memberKeepS_of_genSlot`, `memberKeepS`), filled from `clusterStartDCC`'s slices.

### S6 (done and built, agent B4-S6)

- **S6 done (b61fb5cbf4, targeted remote build green: `EtcdBootCOff` and its cone).** `hB4` split (packet §3 entry):
  `memberFirstCrashF.law` (keep `memberKeepFF`: facts ∗ `£ 1` ∗ slot at `.first n s e`), `memberFirstCrashF0.law`
  (its `n = false` case), `memberFirstCrashR.law` (keep `memberKeepRF`: facts ∗ (slot at `.restart false o` ∨
  `▷ memberGen`)). The pre-boot `▷ memberGen` left `memberKeepFOf` for `memberKeepS`'s third case (`memberKeepP`); P6
  takes `hB4` at `memberKeepFC C KeepF` and `hP` at `memberKeepP`. Proved: `memberFirstCrashF_law_holds` (F from F0,
  `n = true` by `memberFirstCrash_firstT_law_holds`), `memberFirstCrash_split` (F, R ⊢ P6's `hB4`, `hP`).
  `MemberKeepSlot.lean`, `MemberBoot.lean`, `MemberCrash.lean`.
- **A's hypotheses now:** `hF0` (B4-F at `n = false`), `hR` (B4-R), `hNS`, `hServe`, `hCrashC`.
- **Next: F0** (§8). Missing beyond §7's data row: `idPfxInv` at `L`, `⌜C.γ.snapLoc id = some γd⌝` (and
  `idPfxOk`), both available at the slot's allocation (`MemberCrashBoot.lean`, `#Hpfxi`, `%Hsloc`): add them to
  `memberGenSlot`'s booted arm and `memberKeepFOf`'s `∃` beside `memberKrOk`; and `nodeBootG` of the member, which only
  the cluster can give (`memberClusterFacts`, from `clusterStartDCC`'s slices). Then the rows: raft vacancy
  (`nodeCrash`), ids (`idPfxInv_crash`, `idIncarnation_alloc`), names (`newServerNames_allocL`), the WAL half
  (`walInv_crash`, `walNoSaveF`'s arms, a crash lemma for `walHistH h [] true`), §7's data row and its crash, the
  backend at `e = true`.
- **Checks (fk-lean1, ce8fe76fe4):** full build `20261204-044240-1078721` exit 0; `tcb-report.py --check` 0 (331/0/74,
  baseline unchanged); `tier-check.py --check` 0 (204 known).

### S5 (done and built, agent B4-S5)

- **Trusted §2.1 applied** (fb6fe64d08, "trusted: B4 widening …"): `bootstrap.wp_proof_dist`'s pre takes
  `wal.bootResLeftD cfg` (spec file imports `BootLeft`); header, axiom docstring (§3's Go argument) and `audit.md`'s row
  marked INTERIM ("retired by #85's proof of the first-start path over `bootResLeftD`"); `bootstrap.specDist_of_spec`
  dropped; `bootstrapContract_of_specDist` applies `wal.bootRes_bootResLeftD`; `etc/dist-axiom-diff-allow.txt` lists the
  new difference, `etc/axiom-tok-allow.txt`'s comment updated. Targeted build green (7 leaves).
- **S5 (0b467d2337):** `memberKeepFOf`'s slot disjunct has `⌜memberKrOk C.γk kr⌝` (packet §3 entry; weaker `hB4`).
  Proved: `memberKeepRK_of_firstT` (`.first true true true` is `memberKeepRK`), `memberFirstCrash_firstT_law_holds`
  (`memberFirstCrash.law` at `memberKeepFT` = cluster facts ∗ `£ 1` ∗ slot at `.first true true true`, from
  `memberKeepR_crash_law_holds`). `MemberKeepSlot.lean`.
- **(Done in S6.) B4-F's statement/split of `hB4`:** `memberKeepFOf` lacks the cluster facts and `£ 1` (`memberKeep` has
  them; the pre-boot case of `memberKeepS` has the facts, no credit): the split should state B4-F over
  `memberClusterFacts C ∗ £ 1 ∗ <slot .first>` (or take `memberKeep`) and keep `▷ memberGen` (pre-boot) and
  `.restart false _` (B4-R) separate.
- **`n = false` needs the data-directory row** (§7; recommendation (b), class (a): the slot holds the data directory's
  three name claims with a history-wide `dataLeftH`, lent atomically to the callee, as `walNoSaveF`; `hNS`'s callee
  maintains it; needs bbolt-crash's `Open`-init crash promise for `db` at `e = false`). Coordinator's decision. The
  WAL half of `n = false` (`walInv_crash` + `walNoSaveF`'s arms, `walHistH h [] true` needs a crash lemma) not started.
- **Checks (fk-lean1, e6344f7da2):** full build `20261204-042451-1073470` exit 0; `tcb-report.py --check` 0 (331 axioms,
  0 sorries, 74 opaques: baseline unchanged; it compares names, so the axiom's text change is not flagged);
  `tier-check.py --check` 0 (204 known); `dist-axiom-diff.py --check` 0 (local).

### S4 (done and built, agent B4-S45b)

- **S4 (commits dbfec46721..1883c6e3e0, targeted remote build green, the six modules).** `srvKeepAt .first n s e`
  (`SrvKeep.lean`) = `⌜s = n ∧ (n = true → e = true)⌝ ∗ if n then <.restart true true's content at k> else ∃ h,
  h.dir ∗ srvWalKeep h ∗ walNoSaveF h ∗ raftState init ∗ crash token ∗ ghostMapAuth γd 1 ∅ ∗ (if e then ∃ k, … Kb k)`.
  K forms: `walAreaFreshK` without `walAbsent`; `walAreaBlankK` over `walFilesRK`; `srvKeepFirst_alloc` gives
  `walNoSaveF h`.

### S3 (done and built, agents B4-S3/B4-S3b)


- **S3 (commit 261199f477, "B4 S3: memberFirstL ...").** Defined `memberSliceK` (any key `(pfx, n)`, `idPfxTok ∨
  idPfxInv`; `memberSlice_K`), `memberFirstL` (`MemberGen.lean`; `memberFirst_L`), `memberGen`'s first disjunct is
  `memberFirstL`. Re-proved: `memberBoot_of_sliceK` (`AllocN.lean`, over `memberBoot_ofK`, `srvMemberBoot_allocK`;
  the old names are corollaries at `n = 0`), `memberGen_boot_law_holds` (P3; the law's first case now gives
  `wal.bootResLeftD cfg`). `memberFirstCrash.law`'s target: `memberFirstL ∨ memberRestart` (F1).
- **K forms** (trusted note §2.2, exactly): `walAreaBlankK`, `dataAreaLeft`, `dataAreaFresh_left` (`BootLeft.lean`);
  `wal.bootResLeftK`, `wal.bootResK_bootResLeftK` (`NewServerDistCanonical.lean`). `hNS`'s fresh `Pre` is
  `wal.bootResLeftK` (packet §3 entry). P4: `wal_bootResLeftD_splitK` (replaces `wal_bootRes_splitK`),
  `srvKeepFirst_alloc` over `wal.bootResLeftD`; `MemberCrashBoot.lean` passes the disjunction whole.
- **Trusted §2.1 not applied** (S3 does not need it: `crashAware_dist.law` is proved nowhere). A's fresh arm will.
- **Build: green (agent B4-S3b).** Base GitHub lean `2c2543cd3f`. The last fix: `omit v3rpc_sem in` went before
  `memberSlice_K`'s docstring, not between it and the theorem (3a370cc11a). Targeted build (the six modules) exit 0;
  **full build** of 3a370cc11a on fk-lean1, `--pin 8ca9`, build `20261204-031243-957867`, exit 0, no new `sorry`.
- **Checks (fk-lean1, 3a370cc11a):** `tcb-report.py --check` 0 (331 axioms, 0 sorries, 74 opaques: the base's
  `etc/tcb-baseline.txt`, unchanged on the branch); `tier-check.py --check` 0 (204 known, baseline unchanged);
  `api-check.py etc/api/bbolt.txt --check` 0 (S1's `ApiInitLeft` the only `etc/` change since the base).
- **Next:** S4 after B4-S2 reports (slot rows `walNoSave`, "no snapshot in `.first`" in `srvKeepAt .first`; needs
  the WAL's history ghost fragment from B4-S2's WAL work), then S2's rest, S5.

### S1 (agent B4-2)


- **S1 decided the leftovers' text and drafted the trusted widening; nothing trusted changed.** Read
  `notes/etcd-crash-b4-trusted.md` (the definition, the exact before/after, the Go claim, the review, (D)).
- **Defined** (`Proof/.../etcdserver/BootLeft.lean`, defs, used by nothing): `dataLeft` (names in `d`/`member`/
  `member/snap` only `.touch`, `member`, `snap`, `db`; `db` absent, `bbolt.initLeft` bytes, `∅` or the meta bucket
  alone before `wal.Create`, any database after), `walAreaBlankA` (Create's WAL, history `[]`, not torn, with the
  crash token), `memberAreasLeft`, `wal.bootResLeftD`; proved `wal.bootRes_bootResLeftD`. bbolt's API gains the
  sealed `initLeft` (`Spec/go_etcd_io/bbolt/ApiInitLeft.lean`, `etc/api/bbolt.txt`: an additive API change).
- **Narrower than the design's §3.1 on purpose:** no torn first `Save` in the blank WAL (inside `NewServer` no
  `Save` runs). The P6 split (S6) needs the torn case: widen then, after S2 settles `Unsaved`'s completeness.
- **Review: survives** the attacks tried (by reading; table in the trusted note §4). **R1, R2 settled (B4-3):** a
  `wal.tmp` leftover is admitted (by `walAreaRes`, not `walAbsent`; Go's `Create`/`Discard` remove it); no `bootOk`
  row pins the backend file's txid or bytes (only `D`'s facts, which leftovers meet). §1/§2 unchanged.
- **(D): D2** (a restart-contract case inside t7's case-2 `mb` work), text in the trusted note §5.
- **No new `examples/osfs/semantics` example** needed (§6).
- **Build: confirmed (B4-3).** fk-lean1, `--pin 8ca9`, target `Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft`
  (builds `Spec.go_etcd_io.bbolt.ApiInitLeft`), commit 4d46736815, exit 0; no `sorry`. Fixes: `ApiInitLeft` imports
  `Perennial.GooseLang.Ext`; the lemma goes through `(wal.bootRes_iff cfg).1.trans` and takes `wal.bootRes`'s
  instances (`go.Semantics`, `etcdserver.Assumptions`). `api-check etc/api/bbolt.txt --check` and `tier-check --check`: 0.
- **Next:** the user reviews the trusted note's §2; the Go claim (§3) to Upamanyu on #50. Then S2 (the
  `Unsaved` completeness, the raft law `bootLen ≤ σ.commit`), S3 (`memberFirstL`, `wal.bootResLeftK`).
- The predecessor's design (B4-1) follows unchanged; §3.1's `dataAreaLeft` sketch is superseded by `BootLeft.lean`.

## The design (B4-1)


- **Most of option (i) is already on lean.** P4 put the first call's exclusive rows in the keep slot `srvKeepInv`
  (`SrvKeep.lean`), and the slot is never consumed. So a crash mid-call and an error return (whose post is
  `∃ ph, srvKeepPh ½ ph`) both reach the same obligation: B4's `memberFirstCrash.law` (`P/MemberCrash.lean:789`) at
  `KeepF = memberKeepFOf`, i.e. at the slot's `.first n s e` and `.restart false _` contents. Option (ii) adds nothing.
  Option (iii) is not needed: Go handles every crash point (below).
- **Finding F1 (our statement, not Go): the law is false as stated.** Its first-start target `memberFirst` requires
  `wal.bootRes cfg`: a data directory with no names (`dataAreaFresh`'s `∀ b, h.cur !! b = none`) and no WAL. After
  any crash past the first `TouchDirAll` that is no longer true. `memberSlice` also fixes the id key `(pfx, 0)` and
  the prefix token `idPfxTok`, which the first generation used up.
- **Finding F2 (our statement): the `.restart false _` case is false as stated too.** The slot comment says a crash
  before `newRaftNode` "restarts from the image". But in that phase `bootstrap` changes the image: the WAL's torn
  tail is cut, the `SnapDrop` record is written, `catchUpWithBackend` may `Save`, `<k>.snap.db` may be renamed onto
  `db`. Meanwhile the slot holds neither the WAL files nor `walInv` (`srvKeepAt`'s own note). This is the restart
  side, not the first call; split it off as **B4-R** (§3.4).
- **Go: no bug found.** The next boot sees one of four disk states (§1). (A) no WAL: the first-start branch over
  leftovers. (B) a WAL with nothing saved: `Unsaved` is true, the fork removes `db` durably and `Discard`s the WAL,
  then the first-start branch. (C) a WAL past its first `Save`: a restart with `σ.commit ≥ bootLen`. (D) a WAL with a
  snapshot record but no state record: Go restarts on an empty log. (D) only arises after `NewServer` has returned,
  and needs a snapshot in the member's first `Ready`, which raft's protocol excludes. Inside `NewServer` only (A)
  and (B) arise. Go handles each without a panic, given etcdSQ, the bbolt init fix and W1. No `issues/` file.
- **Recommendation, (i′): one target, "a first start over leftovers", reached from both sides.**
  1. Define `memberFirstL` (§3.1): `memberFirst` with any incarnation key, the prefix's invariant in place of its
     token, and `wal.bootResLeftD`: the WAL area fresh or holding a blank WAL, the data area holding a first
     start's leftovers.
  2. **B4-F** (`memberFirstCrash.law`'s first case): `.first` phases go to `memberFirstL`. This needs two new
     slot rows: the WAL history is Create's, and the snapshot map is `∅`.
  3. **The crash law (P6, t7) splits on the crash image's WAL.** A blank WAL goes to `memberFirstL`; anything else
     goes to `memberRestart`, with `bootLen ≤ σ.commit` added. So t7's CS-26 (3) gets no new restart-contract case.
  4. The fresh arm and `bootstrap`'s fresh contract accept `wal.bootResLeftD`.
- **Classified changes (§3):**
  - (a) internal: `memberFirstL` and the re-proof of `memberGen_boot.law`; the slot rows; the B4-F and P6 split
    proofs; `wal.Unsaved.spec`'s completeness clause; a raft law that a saved hard state's commit is at least
    `bootLen`.
  - (c) needs the user, with a Go claim to post on #50 (b): widening the precondition of the trusted axiom
    `bootstrap.wp_proof_dist` (and of `hNS`'s fresh arm) from `wal.bootRes` to `wal.bootResLeftD`, with C-I3
    extended to data leftovers; or retiring that axiom's fresh branch by proof first.
  - (a) or (b), undecided: case (D), by a raft protocol law (hard) or a restart-contract case.
- **Estimate:** 9–13 sessions for B4-F with the P6 split and the trusted widening. B4-R is extra, 4–6 sessions.
  Riskiest step first: the data-leftover predicate and the trusted widening (§5, S1).

## 1. Crash points inside the first `NewServer`, and what the next boot does

Call order (first start, `haveWAL = false`): `NewServer` `etcdserver/server.go:296` → `bootstrap` `bootstrap.go:52`.

| # | Step (file:line) | Disk effect | Disk after a crash here | Next boot's branch |
|---|---|---|---|---|
| 1 | `TouchDirAll(DataDir)`, `(MemberDir)` `bootstrap.go:63,67` | dirs, parent synced | maybe `dd/`, `dd/member/` | (A): `TouchDirAll` accepts existing dirs |
| 2 | `bootstrapSnapshot` `:242-282`: `TouchDirAll(SnapDir)`, removes `tmp*`, `db.tmp*`, `*.snap` | `member/snap` | + `member/snap` (empty) | (A); its removals clear any such leftover |
| 3 | `wal.Exist` `:76` (false) | none | | |
| 4 | `bootstrapBackend` `:102` → `OpenBackend` (`storage/backend.go:35`, `backend/backend.go:218`) → bbolt `Open`/`init`; `CreateMetaBucket` `:319` | `member/snap/db` created; the meta bucket committed by the backend's batch timer (100 ms) at any later point | `db` absent, init-partial, or committed with the meta bucket only (bootstrap defrag is off: `bootCfgFresh`) | (A). The fork's `needsInit` re-initializes an init-partial file (`issues/bbolt-init-not-crash-safe.md`, fixed in the fork; `Open/InitPartial.lean`). `beExist` → `schema.Validate` (`storage/schema/schema.go:35`): no storage version and term 0 gives a warning, `nil` |
| 5 | `bootstrapCluster` → `bootstrapNewClusterNoWAL` `:379,425`: `isMemberBootstrapped` (network) | none | as 4 | (A). `isMemberBootstrapped` is false: the member publishes only after `Start`, past its first `Save` |
| 6 | `bootstrapStorage` → `bootstrapNewWAL` `:229,869` → `wal.Create` (`storage/wal/wal.go:131`): removes `wal.tmp` `:141-147`, writes `0-0.wal` (metadata, CRC and snapshot index 0 records), syncs `wal.tmp` `:217`, `renameWAL` `:360` (removes `wal`, renames), syncs the parent `:269` | `member/wal` | before the rename is durable: a `wal.tmp` leftover; after: a **blank** WAL | before: (A), and `Create` removes `wal.tmp`. After: (B) |
| 7 | `cluster.Finalize` `:560`: `SetBackend` → `MustCreateBackendBuckets` (`api/membership/cluster.go:247`) | membership buckets, batched | (B) with more in `db` | (B): the fork removes `db` |
| 8 | `bootstrapRaft` `:580` → `newRaftNode` `:615` → `raft.StartNode` | no disk effect; raft's state is read through the AU | | (B) |
| 9 | lessor, `mvcc.New`, `NewAuthStore`, `restoreAlarms`, transport `tr.Start` (`server.go` ~345-440) | buckets created, batched | (B) | (B) |
| err | any error after `bootstrap`: the `defer` calls `b.Close()` (`server.go:304`), which closes the backend (a final commit); `MainLogger` returns (`examples/etcd/dist/server/server.go:178`) | | as at the failing step | (A) or (B) |
| — | after the return: `Start` → the raft loop `raft.go:179`. The apply thread gets the first `Ready`'s committed entries (`raft.go:252`) **before** `Save` (`:276`). A snapshot `Ready` calls `SaveSnap` (`:269`, `storage/storage.go:59`: snap file, then WAL `SaveSnapshot`, synced) before `Save` | the backend may hold the applied boot entries (ci ≤ bootLen) while the WAL is blank | (B), or past `Save` (C), or (D) | §2 |

**The next boot's probe** (`bootstrap.go:76-100`). If `wal.Exist`, it calls `wal.Unsaved` (`storage/wal/unsaved.go:36`).
`Unsaved` is true iff the first segment is `0-0` and holds no state or `SnapDrop` record, no snapshot record above 0,
and no entry record followed by another record. When true, Go calls `removeBackendDurably` (`:285`: removes `db`,
syncs `member/snap`) and then `wal.Discard` (`unsaved.go:103`: renames `wal` to `wal.tmp`, syncs the parent), so
`haveWAL = false`. Either order of crash between the two steps leaves (B) again, or (A) with no `db`. If `Unsaved`
returns an error, Go **keeps** the WAL (`:90-91`) and restarts on it (see §2, "Unsaved's other arms").

**Why (B) comes back cleanly** (the comment at `bootstrap.go:79-88`, checked). Before its first durable `Save` the
member has sent nothing: a follower sends after `Save`, and its first `Ready` precedes every tick, since ticks come
only from the raft loop. So peers never saw this incarnation. What the backend applied (the boot entries) is fetched
again. No `Save` happens inside `NewServer`.

**Why (D) does not arise in Go.** A `Ready` carries a snapshot only after the leader has sent `MsgSnap`. The leader
sends it only after the follower rejected a `MsgApp`, and that rejection was sent after a `Save`, which makes the WAL
non-blank (a state record). A non-blank WAL is never discarded. So a first-start incarnation's first `Ready` has no
snapshot. This is a protocol argument; the raft proof's model of incoming messages may not have it (§4).

## 2. Each next-boot case: which contract covers it today

| Case | Arises | Covered today by | Gap |
|---|---|---|---|
| (A) no WAL, data leftovers | crash in `.first` (steps 1–6), or an error before `Create` | nothing. `memberFirst`/`specArmF_distK` take `wal.bootRes` (fresh). C-I3's `wal.bootResLeft` (`CrashInterim.lean`, a `.law` used by nothing) still requires `dataAreaFresh` and leaves data leftovers undefined | the data-leftover predicate; the fresh contract over it |
| (B) blank WAL (± a torn first `Save`'s entries), any `db` | crash in `.first` after step 6; an error after step 6; crash at `.restart true true` before the first durable `Save` | C-I3's `walAreaUnsaved` (stated over `walFiles … walFresh`, which its own docstring calls too wide), unused; on the restart side nothing: both restart cases ask `bootLen ≤ σ.commit` (CS-26's second gap) | the same as (A), plus `Unsaved`'s completeness |
| (C) WAL with a state record | crash after the first durable `Save` | the restart contract: case 1 (`bootLen ≤ i`, restored on lean) and t7's case 2 (`i < bootLen ≤ σ.commit`, CS-26 (2), GC-1: Go correct) | `bootLen ≤ σ.commit` is not in `wal.crashImageR`; it follows from a raft law (§3.3) |
| (D) snapshot record (index > 0), no state record | only if the first `Ready` carries a snapshot (not in Go, §1) | nothing. Go: `Unsaved` false, restart, `ReadAll` drops the snapshot (commit 0; the fork records `SnapDrop`), `RestartNode` on an empty log with the backend's ConfState | exclude it by a raft law, or add a restart case (§4) |
| `.restart false _` crash | a restart's `NewServer` before `newRaftNode` | B4's restart disjunct, which assumes the image unchanged: false (F2) | B4-R (§3.4) |

**`Unsaved`'s other arms.** `wal.Unsaved.spec` (`Spec/.../wal/Unsaved.lean:47`) claims only `true → walBlank`.
Restart's probes have the converse for commit > 0 (`bootstrapRestartBranch.lean`, G13). Nothing yet says a blank WAL
gets `(true, nil)`. Without that, the proof of (B) would have to follow Go's "keep it" arm: a restart on a blank WAL,
where `ReadAll` would meet the same records. Needed: the completeness clause (a). It holds if the decoder reads a
torn first `Save` as `io.EOF`/`ErrUnexpectedEOF` (`isTornEntry`), which is the same fact restart's `ReadAll` already
relies on for torn tails (W1 and the extension's write granularity). If it does not hold, that is a Go finding to
file (a member that never restarts after a torn first `Save`).

## 3. Design (i′): the proposed statements

### 3.1 `memberFirstL` (a, defs tier, `P/MemberGen.lean`)

```lean
/-- A first start's data area after crashes of earlier first starts (T3). -/
def dataAreaLeft (d : GoString) (blankWal : Bool) : IProp GF := …
--   dataAreaFresh's instances, roots and ownership of `d`'s names, but the names may hold:
--   `member/`, `member/snap/` (any files: bootstrapSnapshot removes `tmp*`, `db.tmp*`, `*.snap`; no `<k>.snap.db`,
--   no `<k>.snap`, since no snapshot was received before a Save), and `member/snap/db`:
--     if ¬blankWal: absent, init-partial (`bbolt.initPartial`), or a committed bbolt file holding the meta bucket only
--       (no consistent index, no storage version, no other bucket);
--     if blankWal: any bbolt-shaped file (Go removes it: `removeBackendDurably`).
def wal.bootResLeftD (cfg) : IProp GF :=
  ⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
  ((walAreaFresh (srvWalDirOf cfg.DataDir') ∗ dataAreaLeft cfg.DataDir' false) ∨
   (walAreaBlank (srvWalDirOf cfg.DataDir') ∗ dataAreaLeft cfg.DataDir' true))
-- walAreaBlank: C-I3's walAreaUnsaved restated over the history, as its docstring asks: Create's records, then
-- at most a torn first Save (entry records only, no record after them); `walAreaFresh` allows a `wal.tmp` leftover.

def memberFirstL (C) (cfg) (id) : IProp GF :=
  ∃ (key : IdKey) (x : GName) (γs …) (cok rev reg : GName), ⌜key.1 = idPfxOf (W16 (uint.Z id)) ∧ x = γs.slog⌝ ∗
    memberSliceK C.γ C.ps C.ctxs C.bl C.cnt C.wn C.fs C.gen key x γs cok rev reg id ∗   -- the key generic,
    (idPfxTok C.gen key.1 ∨ idPfxInv C.gen key.1) ∗                                   -- token or invariant
    wal.bootResLeftD cfg
```

`memberFirst` is the instance at key `(pfx, 0)`, `idPfxTok` and `wal.bootRes` (`wal.bootRes ⊢ wal.bootResLeftD`).
`memberGen`'s first disjunct becomes `memberFirstL`. The fresh arm already takes a generic key (`ρ.ids.key`,
`idShare ρ.ids`, `#Hpfxi` persistent: `NewServerDistCanonical.lean:212-221`), so only `memberBoot_of_slice` and
`memberGen_boot.law`'s proof (P3) change. Its `wal.bootResK` becomes `wal.bootResLeftK`.

### 3.2 B4-F: `memberFirstCrash.law`, first case (a, proof, after the slot rows)

Statement: the current text restricted to the `.first` phases and `▷ memberGen`, with target `memberFirstL`:

```lean
abbrev memberFirstCrashF.law C cfg id KeepB KeepBc Q : Prop :=
  ∀ L L' V', … ⊢ memberKeepFOfF C cfg id KeepB KeepBc L -∗ £ 1 -∗ crashed -∗ crashRest Q … [] false V' -∗
      idIssueCrashStart … -∗ osInv (L := L') ={⊤}=∗ memberFirstL (hG := ⟨G, atCtx L'⟩) C cfg id
```

where `memberKeepFOfF` is `memberKeepFOf`'s `.first` part (`.restart false _` goes to B4-R; `▷ memberGen` is kept,
since a crash before the slot gives `memberGen` back: `memberFirst ⊢ memberFirstL` and `memberRestart` unchanged, so
the target stays `memberGen` with its first disjunct widened). Proof route, row by row:
- **WAL**: `srvWalKeep h` → T5's `walInv_crash` → the area at `L'`. A WAL in it has history Create's (new slot row
  `walNoSave h`, a fragment the callee holds at `.first` and drops when it moves the phase to `.restart`), so the
  crash image is blank or absent → `walAreaBlank ∨ walAreaFresh`.
- **raft**: `n = false`: `raftState init ∗ nodeCrashTok` → raft's `nodeCrash` gives `nodeVacant`. `n = true`:
  `srvDurKeep` → T2's `rnDurK_crash.law` at a blank history gives `raftState init` and the vacancy.
  `nodeBootG` is persistent: keep it in `memberClusterFacts` (a, defs).
- **snapshot map**: `s = false`: `ghostMapAuth γd 1 ∅`. `s = true`: T6's `snapDir_crash.law` in a first-start form
  that returns the map at `∅` (the old B4 note's T6 item). Its premise is a new slot row: no snapshot saved in a
  `.first` phase.
- **data**: the `TouchDirAll` names (durable or not) and, at `e = true`, `Kb k`'s crash (T10's
  `memberBackend.law` at `KeepB`, proved) give `db`'s image. Before `Create` that image is init-partial or the meta
  bucket only; after it, any image. This is `dataAreaLeft`. The slot must record whether the WAL exists, through
  `walNoSave`'s area state.
- **ids**: `idPfxInv_crash` (`idutil/PfxCrash.lean:34`) consumes `idIssueCrashStart`; `idIncarnation_alloc`
  (`idutil/Defs.lean:1069`) gives a fresh key with its entry, wait token and key fact; the store's fresh names are
  allocated again.

### 3.3 The P6 split, and the fresh contract (composition with t7: §4)

- `memberGen_crash.law` is unchanged in text (its target is `memberGen`). Its proof `memberGenS_crash_law_holds`,
  at `memberKeepR`, splits on the crash image's WAL history. If blank: as B4-F's rows (`rnDurK_crash` at a blank
  history, `nodeCrash`, `snapDir_crash` at `∅` (no snapshot without a state record, given (D) excluded), the
  backend's image any) → `memberFirstL` at `blankWal = true`. Otherwise → `memberRestart` as today.
- **Raft law** (a, raft API, sealed, a law of `Api.lean`): a WAL history holding a state record has
  `bootLen ≤ σ.commit`. `StartNode`'s first `HardState` commits the boot entries, and the commit is monotone. Add
  it to `wal.crashImageR` or to `srvCrashImageRest` as a pure row. This closes CS-26's second gap.
- **`wal.Unsaved.spec` completeness** (a): `walBlank` on the history and its torn-first-`Save` extension give
  `b = true`. Prove it in the WAL tree, with the decoder's torn-frame facts.
- **The fresh contract** (c, with a Go claim for #50): `bootstrap.wp_proof_dist`'s (and `bootstrapContract`'s)
  `wal.bootRes cfg` becomes `wal.bootResLeftD cfg`, post unchanged (`bootOk`). This is C-I3 extended. The Go claim:
  on (A) Go takes the fresh branch, and `bootstrapBackend` opens the leftover `db` as an empty backend (validated
  `nil`); on (B) Go removes `db` durably, `Discard`s, then does as on (A). `hNS`'s fresh arm (A's hypothesis, a
  `.law`) widens the same way: its `Pre` becomes `wal.bootResLeftK`. Alternative that keeps the trusted text: prove
  the dist fresh branch from code (#34's in-process `bootstrap` proof plus the network part), then widen only
  proved specs (all (a)). That costs more sessions; the coordinator's call.

### 3.4 B4-R (the `.restart false _` case), separate

As stated it needs `memberRestart`'s `srvCrashImage` of files that `bootstrap` has changed, with no `walInv` in the
slot. Two routes:
- (R1) the restart's WAL and backend rows join the slot at the boot. P3 runs T5's `walBootCrash` on `walFilesC`, so
  every `bootstrap` repair (`ReadAll`'s cut, `SnapDrop`, `catchUpWithBackend`'s `Save`) is a `walInv` step, as in
  the old B4 note's D-B4-5. The `.restart false` content gains `srvWalKeep` and `Kbc`.
- (R2) the restart crash contract states that a crash inside the restart branch leaves an image satisfying
  `srvCrashImage` again. This is a Go claim about `bootstrap` (b).

R1 is internal (a), but it changes `NewServer.crashAware_dist.law`'s `.crash` pre (`srvCrashImageRest` loses the WAL
rows). That pre is a `.law`, (a). Estimate 4–6 sessions. Not designed further here.

## 4. Composition with t7 (`σ.commit < bootLen`, partial membership)

- **t7 keeps case 2** (`i < bootLen ≤ σ.commit`, CS-26 (2), GC-1: in-memory membership a prefix, raft restarted
  from the backend's voters). B4 does not touch it.
- **CS-26 (3) (`σ.commit < bootLen`) is resolved by B4, not by a third restart-contract case.** Under the fork and
  with (D) excluded, `σ.commit < bootLen` holds exactly when the WAL is blank (raft law, §3.3). Blank images go to
  `memberFirstL` in the crash law, and Go's discard branch runs under the fresh contract over leftovers. That is the
  same contract B4-F needs, so the case is designed once. t7's `specRAtK` then never sees a blank WAL.
- **(D) is the residue** (a snapshot record without a state record: the first `Ready` carries a snapshot). Pick one:
  - (D1) a raft protocol law: a node's first durable record after `StartNode` is a state record. This rests on "no
    `MsgSnap` to a node before its first ack". It is probably not provable in raft's current model, which steps
    arbitrary messages, so it would become a trusted protocol claim (b).
  - (D2) a fourth restart-contract case: `Unsaved` false, the snapshot dropped, `RestartNode` on an empty log with
    the backend's ConfState (possibly empty, as GC-1's empty prefix). This is the restart contract's text (S5's
    worker; a statement change). It is close to case 2's generalization (`mb ⊆ memBoot` with `mb = ∅` and
    `σ.commit = 0`), so t7 could design it inside case 2's `mb` work.

  Recommended: D2, folded into t7's case-2 generalization. Decide before t7 restates `specRAtK`.
- **The slot's move to `.restart true true`** at `NewServer`'s return stays. Blank images after it are handled by
  the P6 split, so the first call's phases need no extension past the return.

## 5. Staged plan (riskiest first)

| Stage | Content | Class | Sessions |
|---|---|---|---|
| S1 | `dataAreaLeft`/`walAreaBlank`/`wal.bootResLeftD` texts; the Go claim for `bootstrap.wp_proof_dist`'s widening, with an `axiom`-skill review (the `examples/osfs/semantics` example for "leftover `db` with the meta bucket only" if the extension needs one); decide (D) (D1/D2) and the trusted route vs the prove-from-code route | (c)+(b): user, #50 | 1–2 |
| S2 | `wal.Unsaved.spec` completeness (prove it, or file the Go finding); the raft law `bootLen ≤ σ.commit` for saved histories | (a) | 1–2 |
| S3 | `memberFirstL` and `memberSliceK`; `memberBoot_of_slice` and `memberGen_boot.law` (P3) re-proved over leftovers and a generic key; `hNS`'s fresh `Pre` widened | (a) | 2 |
| S4 | slot rows `walNoSave` and "no snapshot in `.first`" in `srvKeepAt .first`; the slot allocation (`srvKeepFirst_alloc`) and P4's slot uses updated; T6's first-start `snapDir_crash` form | (a) | 1–2 |
| S5 | B4-F proved (`memberFirstCrashF.law`), `hB4` split into B4-F (discharged) and B4-R (still a hypothesis of A) | (a) | 2 |
| S6 | P6 split (blank → `memberFirstL`) in `memberGenS_crash_law_holds`; `bootLen ≤ σ.commit` passed to t7's restart arm | (a) | 1–2 |
| S7 | `bootstrapLeftContract` proved for the in-process `bootstrap` over leftovers (retires C-I3), if the prove-from-code route is taken | (a) | 2–3 |
| later | B4-R (R1) | (a) | 4–6 |

Total for B4-F and the split: 9–13 sessions (S7 included if taken). A's `hB4` shrinks to B4-R.

## Findings for the coordinator

- F1, F2 (above): our statements, not Go. `memberFirstCrash.law` cannot be proved as written: its first-start
  target needs a fresh data area, and its restart case assumes an image `bootstrap` has changed.
- No Go bug. Two things to watch. First, `wal.Unsaved`'s error arm keeps a WAL; it is harmless iff the decoder reads
  a torn first `Save` as EOF (S2 settles it). Second, case (D) is excluded only by raft's protocol, not by etcd's
  code.
- `CrashInterim.lean`'s header still says the pin lacks the torn-`Save` fix (it cites pin `bc2b5f4d0`). The pin is
  now `d60ae0595`, which has `Unsaved`/`Discard` and `removeBackendDurably`, so the "backend holding applied entries
  beside an unsaved WAL" concern in C-I3's docstring is answered by the fork. Restate both when S1 lands.

## 6. S4 finding (agent B4-S45, 2026-12-04): what each `.first` row needs from the ghost state

Where each piece lives during a first `NewServer` (slot phase `.first n s e`, `SrvKeep.lean`):

| piece | before `wal.Create` | `Create` .. `newRaftNode` | after `newRaftNode` |
|---|---|---|---|
| WAL dir's disk fragment `walDirIsI h.dir i o` | `walAbsent` in `walAreaFreshK` (code's) | inside `walHistH` (code's; `CreateSrv`) | inside `walHistH` inside `rnDurInvK`'s body |
| WAL history `Hs` | none | `walHistH h [] true` | `rnDurBodyK` (∃ Hs) |
| snapshot map `γd` | slot (`s = false`: `ghostMapAuth γd 1 ∅`) | slot, or `snapDirKeep`'s body once `snapDir_init` ran | idem |

- A crash loses the code's resources, so a row the crash law can use must be in the slot. After `newRaftNode` the
  history is in an invariant the slot only points to (`srvDurKeep`); `rnDurK_crash.law` gives *some* prefix
  `Hs.take j` with raft's state, nothing pins `Hs`. Holding the loop's view half (`rnWalViewK`, which
  `rnDurK_save`/`rnDurK_saveSnap` need) blocks saves but gives no logical `Hs = []` without a body row.
- Alternative to (2), not recommended: add a "no save yet" half mark to `rnDurBodyK` (body: `(mark ½ ∗ ⌜Hs = Hs0⌝) ∨
  mark discarded`, the discarded mark inside `rnWalViewK`); touches every step law's proof, `rnDurK_alloc`'s
  statement, `newRaftNode`'s proof. Estimate 2 sessions; (2) costs nothing now and reuses S6.
- Risk in (2): `.first`'s `srvDurKeep γ` and `snapDirKeep … γd (srvImageM γ.authOn γ)` are at the slot's `γ`, while
  `memberKeepR` is at the witness's `k.γ = {γ with reg := r'}` and `k.γd`: needs the restart facts' registry
  independence (as `srvKNOk_reg`), and `γ.snapLoc id = some γd` at the slot (P4 allocates at it).


## 7. S5 design: the data directory at `n = false` (agent B4-S5, 2026-12-04; a draft, not implemented)

**The gap.** `memberFirstL` at `L'` needs `wal.bootResLeftD cfg`, whose data half is `dataAreaLeftA a dd blank`
(`BootLeft.lean`): the root `(dd, jd) ∈ a.R`, `osPathS`, the root's whole call permission, the whole claim
`osNames jd (.except []) 1 h` and `dataLeft h blank` (nested `memberLeft`/`snapLeft`: names among `.touch`/`member`,
`.touch`/`snap`, `.touch`/`db`; `.touch` files given whole; `db` absent, `initLeft` bytes or `fileHoldsMDur` at
`∅`/meta-only, any data when `blank`). The slot's `.first false s e` holds no data row. What the fs extension gives
at a crash, for any part of the tree: `crashRest_treeS'` gives `osShared (L := L') R V'`, every directory's whole
claim **at `namesOf V' j`** and every root's call permission (the restart case uses exactly this,
`MemberBoot.lean:198ff`: `osCallPerms_two`, `snapClaims_new`); `crashRest_region'` (`TreeSharedCrash.lean:81`) gives
`RegionCrashed cl n V'.now` for claims `cl` **the old generation still holds at the crash** (any fraction) with a
commit lower bound (`nameCrash_crash` is its one-name form, used for `db` by `srvDbName`). So the roots, the call
permissions, the claims at `L'` and the files' `fileStart`s come from the crash for free; what does not is *which*
names `V'.now` has under `jd` and what `db`'s durable bytes are. Those are facts about the history of names whose
claims `bootstrap` (the callee) holds during the call, and a crash loses the callee's resources.

**(a) The crash returns the claims, plus a tracking invariant.** `osShared` at `L'` as above, and a separate
invariant `dataTrack dd jd` stating `dataLeftH` of `dd`'s subtree in the global history. Exact form: no invariant can
constrain the history inside `osSharedInv` without owning the claims the writers need, so `dataTrack` must hold the
three claims (or fractions of them) and the writers must update it atomically: this *is* (b). Without the claims, the
only source of the fact is a promise about the crash states of Go's `bootstrap`: "at every step of a first start over
leftovers, `dd`'s durable subtree satisfies `dataLeft _ blank`", a crash-time Go claim, i.e. a crash-aware form of
`bootstrap.wp_proof_dist`. Class (c) (trusted text, Go claim: true by §3 of the trusted note, step by step:
`TouchDirAll`/`IsDirWriteable` make the directories and `.touch`, bbolt's `Open` writes `db`'s `init`,
`CreateMetaBucket` the meta bucket, and only after `wal.Create` anything else).

**(b) A slot row kept by the first start's steps** (class (a) today; recommended). `srvKeepAt`'s `.first false s e`
gains, beside `walNoSaveF h`:
```lean
-- the data directory's claims, lent atomically to the steps that write it, with every state of their histories a
-- first start's leftovers (`dataLeftH`: `dataLeft`'s name shape at every prefix `valAfter` of the three histories)
∃ (jd jm js : Ino) (hd hm hs : NamesH) (n : Nat),
  ⌜(dd, jd) ∈ h.R ∧ dd ≠ h.r ∧ cleanAbsPath dd ∧ dd.length < 4096 ∧ dataLeftH jd jm js hd hm hs (walBlankOf h)⌝ ∗
  osNames jd (.except []) 1 hd ∗ (osNames jm (.except []) 1 hm if member exists) ∗ (… js …) ∗ osCommitLb n ∗
  (if e then <`Kb k`, with the row `k.Dn ∈ {∅, meta-only}` while the WAL is absent> else dbInitKeep js)
```
(`walBlankOf h`: the WAL arm of `walNoSaveF h`, absent or blank; `dbInitKeep`: bbolt's crash promise for `Open`'s
`init`, `ApiInitLeft`'s `initLeft` image, from bbolt-crash.) The crash law: `crashRest_region'` on the three claims
gives the entries of `V'.now` at `jd`/`jm`/`js` as some `valAfter` of their histories, so `dataLeftH` gives
`dataLeft (namesOf V' jd) blank`'s pure part; `osShared` gives the claims at `L'`; `fileStart` gives the `.touch` files
(`trFile`) and, at `e = false`, `db`'s bytes with `dbInitKeep`; at `e = true` T10's `memberBackend.law` at `KeepB`
gives `db`'s image (`fileHoldsMDur`), meta-only by the row. **Who maintains it:** the callee of the slot, the
`NewServer` of `hNS` (`NewServer.crashAware_dist.law`'s `.fresh` arm, a `.law`, a hypothesis of A, proved nowhere),
exactly as S4's `walNoSaveF` (the callee runs `Create`'s AU and `Discard` against the slot's fragment). So the
statement change is internal (a): `srvKeepAt`'s `.first false` content (defs), `srvKeepFirst_alloc` (P4 moves
`dataAreaLeftA`'s claims from `wal.bootResLeftD` into the slot, as it moves `walAbsent`/`walDiskAtI`), and
`wal.bootResLeftK`'s data half losing those claims (as `walAreaFreshK` lost `walAbsent`). **The clash** (bootstrap
owns the directory during the call) is not new: since S4 `hNS`'s fresh `Pre` already lacks the WAL fragment the
interim axiom asks, so `hNS` is not provable from `bootstrap.wp_proof_dist` as a plain triple whichever way the
data row goes; its proof needs a crash-aware first-start contract that opens the slot at each write, i.e. #85's
proof of the first-start path (crash-aware, over `bootResLeftD`) or a crash-aware restatement of the interim axiom
(which is (a)'s class (c)). (b) moves no trust now and states what #85 must maintain.

**(c) Alternatives considered.** (c1) Widen `dataLeft` to "any names" so no tracking is needed: changes the approved
trusted text again (class (c)), and its Go claim is outside what §3 argued (an arbitrary name under `dd`, e.g. a
`member/wal` or `member/snap/<k>.snap`, is not shown harmless to the fresh branch; a new review would be needed).
Not recommended. (c2) Restrict the F law's `n = false` case to crash points
before `TouchDirAll` (target `memberFirst`): false, the slot moves to `.first false` before `bootstrap` runs. (c3) A
half mark on the claims (fractional `osNames` in the slot, the callee the rest): `crashRest_region'` accepts any
fraction, but a write needs the whole claim, so the callee still opens the slot at each write: (b) with more ghost
state.

**Recommendation: (b)**, class (a), one session for the statements (the row, `dataLeftH`, P4's allocation moving the
claims, `wal.bootResLeftK`'s data half; packet §3 entry), one or two for the crash lemma (`dataLeft` from
`crashRest_region'` + `osShared` + `fileStart`; the `.touch` and `db` conversions), the `e = false` `db` row depending
on bbolt-crash's `Open` init promise (check it exists as a crash keep before stating; if not, that is a bbolt-side
item). Coordinator's decision.

## 8. S6: what B4-F's `n = false` case (`memberFirstCrashF0.law`) needs (agent B4-S6, 2026-12-04)

The target `memberFirstL` at `L'` is `memberSliceK` at some key `(pfx, n')` ∗ `wal.bootResLeftD cfg`. Against
`memberKeepF0` (facts ∗ `£ 1` ∗ slot at `.first false s e`), row by row:

| `memberFirstL` row at `L'` | source | status |
|---|---|---|
| fresh key's entry, wait token, key fact at `x = γs.slog` | `idIncarnation_alloc` (needs `idClusterInv` from the facts, `idPfxOk pfx`) after allocating `γs` | provable (`idPfxOk`: a pure fact to carry, below) |
| `idPfxTok ∨ idPfxInv` | `idPfxInv_crash` from `idPfxInv` at `L` + `idIssueCrashStart` | **missing at `L`**: the boot has `#Hpfxi` when it allocates the slot (`MemberCrashBoot.lean`, the `memberBoot` destructuring), but neither the slot nor `memberGenSlot` keeps it |
| `nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl` | persistent, in `memberFirstL`'s slice at the boot | **missing**: P3 turns it into `nodeBoot` (`memberBoot`), and nothing keeps `nodeBootG`; `hboot`'s first arm does not say the generation was `memberFirstL`, so it must come from the cluster: `memberClusterFacts` (or a per-member fact beside it) with `nodeBootG` from `clusterStartDCC`'s slices (§3.2 "raft" bullet, not done) |
| `raftState init ∗ nodeVacant` | slot's `raftState init`, `nodeCrashTok` + `nodeCrash` (`isCluster` from `srvRaftLogInv` in the facts) | provable |
| `∃ γd, ⌜C.γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 ∅` | slot's `ghostMapAuth γd 1 ∅` | **missing pure fact**: the boot's `%Hsloc` at slot allocation, kept nowhere |
| store names, `cok`/`rev`/`reg` maps | `newServerNames_allocL [id]` | provable |
| `wal.bootResLeftD cfg`, WAL half | `srvWalKeep h` → `walInv_crash`; `walNoSaveF h`'s arms → `walAbsent_crash_keep`/`walDiskAt_crash_blank_keep`; `walHistH h [] true` needs its crash lemma (from `walHistH_crash`, `WalRecsH.lean:159`) | not started |
| `wal.bootResLeftD cfg`, data half | §7's row (decided: option (b)) | not started: the row, `dataLeftH`, `srvKeepFirst_alloc` moving the claims, `wal.bootResLeftK`'s data half; then `crashRest_region'` |
| backend at `e = true` | T10's `memberBackend.law` at `KeepB` (proved) → `fileHoldsMDur`, meta-only needs the row's `k.Dn` bound | not started |

Proposed for the three missing facts (all class (a), no Go claim): `memberGenSlot`'s booted arm and `memberKeepFOf`'s
`∃` gain, beside `⌜memberKrOk C.γk kr⌝`, the pure `⌜C.γ.snapLoc id = some γd ∧ idPfxOk pfx⌝` and the persistent
`idPfxInv C.gen pfx` (the boot has both when it closes the generation slot), and `memberClusterFacts` gains `nodeBootG`
of the member (persistent; `clusterAllocN`'s slices have it). These are statement changes to internal definitions;
§7's data row is the larger part. bbolt: `Spec/go_etcd_io/bbolt/ApiInitLeft.lean` gives the `initLeft` image as a
precondition shape, not a crash keep for `Open`'s `init`; whether the `e = false` `db` row needs a new bbolt crash
promise is open until the row is written (if it does and it is not provable from bbolt's proved `Open`, hard stop).
