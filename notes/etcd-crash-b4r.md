# B4-R: a crash in a restarted member's `NewServer` before `newRaftNode` (design, 2026-12-04)

Agent B4R-1 of etcd-grove-03. Branch `etcd-crash-b4r/2026-12-04` (off `etcd-crash-b4/2026-12-04` `46575a463e`).
**Design only, no Lean.** Go: the etcd pin `d60ae0595` (clone `/shared/tmp/b4go/etcd`; paths under `server/`).
`P/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`. Read with `etcd-crash-b4.md` (§3.4, F2)
and t7's `etcd-crash-t7.md` (T7-S1, T7-M6, CS-26, GC-1).

## START HERE

- **The law.** `memberFirstCrashR.law` (`P/MemberKeepSlot.lean:380`) has two cases: the slot at `.restart false o`,
  and the pre-boot `▷ memberGen` (`memberKeepP`). Both are false today for the same reason. The image's durable rows
  (the WAL directory's fragment, the backend file, the area's crash token) are held by code: by `NewServer`'s
  restart arm, which passes them into `bootstrapCrashContract`, or by the not-yet-started generation. That contract
  is a plain triple, so a crash loses them, and `crashRest` returns the files with no knowledge of their contents (§2).
- **Go (§1): no bug, no `issues/` file.** Inside the contract's two cases, `bootstrap` changes the image only in
  four ways. Each leaves an image the next restart's same contract case covers:
  1. `.touch` files;
  2. the snapshot directory's cleanup;
  3. backend commits that rewrite the same `(ci, term)` and add the `consistentIndexRaftTerm` key;
  4. the history becoming `walRestartHist Hs` (`Repair` does not change it, `RecordSnapshotDrop` appends the drop
     record).

  In case 2 there is also the `<j>.snap.db` rename onto `db`, after which the next start is case 1 at `j`.
  `catchUpWithBackend` writes only outside both cases (`σ.commit < i`).
- **Recommendation: (d), "the image in keep form, lent".** It has three parts:
  1. The restart image carries its durable rows in crash-surviving form (`srvCrashImageAtK`, §3.1). That form is
     the WAL fragment with t7's `srvCrashRows`, and the backend as T10's closed keep.
  2. P3 puts those rows into the slot at `.restart false false` (§3.2).
  3. `bootstrap` borrows them through the atomic updates the libraries already take (§3.3). The WAL's `Open`,
     `ReadAll`, `Repair` and `RecordSnapshotDrop` are AU specs over `walDiskAtI`/`walDirIsI`. The crash-mode
     `OpenBackend` takes `fileHoldsMDurC` by an AU (`newFileM .crash`).

  One crash lemma, `srvImageK_crash` (§3.4), then proves B4-R's slot case, its pre-boot case and the core of the
  `.restart true` law. It also absorbs t7's `srvCrashRows_areaHeld`/`_filesRT`/`_restartDirs`.
- **Rejected:** (a) alone. A non-crash triple says nothing at a crash, so an invariant needs the code to go through
  it, which is (b). Plain (b). The WAL's history handle leaves the slot at `openWALFromSnapshot`'s return, so it must
  come back as `walHistH` (the `walNoSaveF` shape). (c) as a `wpc` crash post. This repository does crash through
  keep invariants (`srvKeepInv`, `cmtInvKc`), not crash posts; (d) is (c) done that way.
- **Classified changes (§4):**
  - (a) internal: everything except the next item.
  - (a), proved but S5/S6's text: the restart crash contract's file rows become a lent form. Post the text on #50
    for Upamanyu's worker before editing.
  - (b) and (c): none. Every library spec used already exists: the WAL's AUs (proved) and the crash-mode
    `OpenBackend` (an existing axiom, G1 (β), reviewed).
- **Checks before Lean (R1):**
  - the image predicate admits the `consistentIndexRaftTerm` key (`imageRestAt`/`mvccImage`/T10's `bkPayload`);
  - `walRead (walRestartHist Hs) = walRead Hs`, and `walFilesFactsC` with the newest valid pair is kept;
  - the crash-mode open's `Qc` fits the slot's flip to `o = true`;
  - `durNamed` after the non-synced rename (case 2).
- **Estimate: 8–13 sessions** (§5), riskiest first: R1 texts and checks (1); R4, the contract's lent form, S5/S6's
  core re-proved (3–5). B4's earlier 4–6 omitted the borrowing.
- **Composition (§6):**
  - t7: tie 7c's `srvCrashRows` moves into the slot, `Kw := emp`, and t7's three row sorries go into §3.4's lemma;
  - S6's torn arm: no new case;
  - CS-26 (3): the row's predicate is read-equivalence only;
  - B4-F: shares the `walNoSaveF` shape and the pre-boot leftover crash;
  - §9 (`idPfxInv`): the same input as the `.restart true` law.

## 1. Crash points of a restart before `newRaftNode`, and the next start

The order is `NewServer` (`etcdserver/server.go:297`), then `bootstrap` (`etcdserver/bootstrap.go:52`, `haveWAL` true),
then `newRaftNode` (`server.go:321`), where the slot moves to `.restart true _`. "Same case" below means the same
`bootstrapCrashContract` case (`.kept`: `σ.b ≤ i ≤ σ.commit`, `bootLen ≤ i`; `.recover`: `i < σ.b`, `bootLen ≤ σ.b`)
on the next start, with the image's rows as stated.

| # | Step (file:line) | Durable effect | After a crash here, the next start sees | Covered by |
|---|---|---|---|---|
| 1 | `TouchDirAll(DataDir)`, `(MemberDir)` `:63,67` → `IsDirWriteable` (`client/pkg/fileutil/fileutil.go:36`): writes and removes `.touch` | maybe a `.touch` in `dd`, `dd/member` | the image, with `.touch` leftovers | same case; `srvRestartDirs` accepts `.touch` in any state (t7's `_restartDirs` takes its `trFile` from `crashRest`) |
| 2 | `bootstrapSnapshot` `:242-282`: `.touch` in `member/snap`, removes `tmp*`, `db.tmp*`, `*.snap` | snap dir names | the image minus those leftovers | same case; under `snapDirKeep` (the slot holds it today) |
| 3 | `wal.Exist` `:76`, `wal.Unsaved` `:89` (false: commit > 0, G13) | none | the image | same case |
| 4 | `bootstrapBackend` `:308`: `OpenBackend` `:312` (bbolt `Open`; the fork's `needsInit` only on an init-partial file, not a restart's), `CreateMetaBucket` `:319`, and from now on the backend's batch timer (100 ms) commits with the hooks' `OnPreCommitUnsafe` → `ci.UnsafeSave` (`cindex/cindex.go:142`): rewrites the loaded `(ci, term)`, plus `consistentIndexRaftTerm = (ci, hs.Term)` once `SetRaftTerm` (`:724`) ran | `db`: the same buckets, the meta keys rewritten to equal values, the raft-term key added | `D` or `D'` (bbolt's commit atomicity, A1) | same case, if the image predicate admits the raft-term key (check R1-c1; `InvStore.lean:110` already treats `raftTermKeyBytes` apart) |
| 5 | `recoverSnapshot` `:331,502`: `ValidSnapshotEntries` (read); `.recover` case only: `RecoverSnapshotBackend` (`storage/backend.go`) closes the old backend (a final commit, as 4), `os.Rename(<j>.snap.db, db)` (`storage/backend.go:71`, no directory sync), opens the new backend (as 4) | `db` → `Ds` | before the rename: as 4. After it: `db` = `Ds` (+ 4's rewrites) at index `j`, `<j>.snap.db` gone. If the rename is not yet durable, the old `db` and `<j>.snap.db`, possibly with the new backend's commits | after: `.kept` at `i = j` (`σ.b = j ≤ j ≤ σ.commit`, `bootLen ≤ j` from G12b, `D ≠ ∅`). Rename lost: `.recover` again |
| 6 | `IsDirWriteable(WALDir)` `:109` | `.touch` in `member/wal` | the image + `.touch` | same case; the WAL area's own protocol (`BootFo`: files only) |
| 7 | `openWALFromSnapshot` `:824`: `Open`, `ReadAll`; on `ErrUnexpectedEOF`: `Close`, `wal.Repair` `:845` (truncates the torn tail), again | torn tail cut | the image, untorn or still torn | same case (S6's torn arm: `srvFilesRTA` admits torn); `Repair.spec`'s AU commits `o` unchanged, so the history does not change |
| 8 | `RecordSnapshotDrop` `:854` (if `ReadAll` left a drop pending) | `SnapDrop` record appended and synced | history `walRestartHist Hs` (`OpenWalDefs.lean:58`); the read is unchanged (R3-38: the dropped records stay out) | same case, if `walRead (walRestartHist Hs) = walRead Hs` and the files' facts are kept (check R1-c2) |
| 9 | `catchUpWithBackend` `:683,759` | none in either case: `ci ≤ σ.commit` returns at once (case 1 premise; case 2 `j = σ.b ≤ σ.commit`) | — | outside the cases (`σ.commit < i`) it writes `SaveSnapshot`+`Save`; the next start is `.kept` at the new commit. Not B4-R's (CS-26's uncovered case) |
| 10 | `bootstrapCluster` `:121` (no writes); `Finalize` `:130,561`: `SetBackend` → `MustCreateBackendBuckets` (batched, as 4); `Recover` (reads); `RemoveAll(db)` `:570` only if `!beExist` (excluded: G7 `D ≠ ∅`, case 1 by reachability) | as 4 | as 4 | same case |
| 11 | `buildConfStateFromV3store`, `bootstrapRaft` `:583` (`RestartNode` config; memory only) | none | as 4 | same case |
| err | any error return: `be.Close()` (final commit, as 4); `NewServer`'s `defer` | as 4 | as at the failing step | same case; the error post `∃ ph, srvKeepPh ½ ph` reaches the same law |
| — | `Fatal`/`Panic` (`openWALFromSnapshot`, `recoverSnapshot`) | — | excluded by the contract's premises (`snapOpensOk`, `walReadFacts`, ...) | — |

**Go finding: none.** Every state that can come next is either one of the contract's two cases at the same or a
later index, or (step 9) the existing uncovered case `σ.commit < i`, where Go is correct (GC-1, F2). A rename the
crash loses (step 5) only redoes the recovery. If the new backend's commits went to the inode still named
`<j>.snap.db`, the redone recovery renames that newer file, and the image's index is its stored index. Go then
handles it (catch-up if it is ahead of the commit). Lean must model it: `durNamed` after the rename (R1-c4).

## 2. Why the law is false today, exactly

- The slot's `.restart false o` (`SrvKeep.lean:262`) holds `raftState γ.cl id Sr`, the vacancy's crash token and
  `snapDirKeep`. It does not hold the WAL directory's fragment (inside `walFilesC`, held by code), the area's crash
  token (t7's `srvCrashRows`, relayed by code through the contract's `Kw`), the backend file (`backend.fileHolds`,
  held by code), or the image's persistent rows (`σ`, `Hs`, `i`, `A`, `D`, `m` are not even bound).
- Other generations' crash rests return files as `fileStart hL' i f` (`GooseLang/Ext/Fs/CrashTok.lean:183`) with no
  content facts. A content fact must come from an invariant over the old generation's durable state: `walInv_crash`
  for the WAL area, T10's closed or open backend keep for `db`, T6 for the snapshot directory. All three take a
  crash token, which only the keep can hold.
- The pre-boot case (`memberKeepP`, `▷ memberGen`) fails the same way. `memberRestart`'s `srvCrashImage` holds
  `srvFilesCH` in plain form (`walFilesC` without the area's token in today's lean form, and `fileHolds`, not
  durable), which no crash lemma consumes. Today's crash laws produce that plain form *from* keep form
  (`memberKeepR_crash_law_holds`, `P/MemberBoot.lean:200`), and the conversion cannot be undone.
- The restart path is proved, not trusted: `wp_bootstrapCrashContract` (server `Link.lean:4139`) comes from
  `bootstrapCrashContract_of_core` (`Spec/.../bootstrapRestartBranch.lean:338`). Its writes are proved, but as a
  plain triple over exclusive files.

## 3. The design (d): the image in keep form, lent to `bootstrap`

### 3.1 `srvCrashImageAtK` (a, defs, `InvCrashImage.lean`)

This is `srvCrashImageAt` with its files row replaced by the crash-surviving rows. Draft:

```lean
/-- The WAL row of an image in keep form: the area's crash rows (t7's `srvCrashRows`: `walCrashTok`, geometry, spine)
and the directory's fragment, at a history read-equivalent to `Hs`, nothing purged (`cut = 0`), maybe torn. -/
def walImgRow (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (cid : w64) (iw : Nat) (dw : WalDur), ⌜a.dir = srvWalDirOf dd ∧ dw.cut = 0 ∧
      walFilesFactsC id cid σ (walSrvHist dw.H) dw ∧ walSrvHist dw.H ∈ [Hs, walRestartHist Hs]⌝ ∗
    WalFs.walDiskAtI a.dir iw dw ∗ srvCrashRows dd a ∗ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r)

/-- The backend row in keep form (T10's closed keep, witness-free): the durable file and the name `db` in the
snapshot directory `J` with its crash promise, as `KeepBc` holds them (`BackendKeep.lean`). -/
def bkImgRow (dd : GoString) (J i0 : Fs.Ino) (D : backend.Data) : IProp GF :=
  iprop(onFs (bbolt.fileHoldsMDurC i0 D) ∗ bkDbName dd J i0)   -- bkDbName: KeepBc's osNames/nameCrash rows

def srvCrashImageAtK γ ρ id dd S σ i A D m M : IProp GF :=
  (srvCrashImageAt's rows but the files row) ∗
  (∃ (Hs : WalHist) (a : WalA GF) (J i0 : Fs.Ino), walImgRow dd id σ Hs a ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs ∗
     bkImgRow dd J i0 D)
```

`memberRestart` is restated over `srvCrashImageK` (the `∃` of it). That is a defs change, (a).
`srvCrashImageAtK ⊢ srvCrashImageAt` is kept as a lemma for the graceful users: `walImgRow` gives `walFilesC`, and
`bkImgRow` gives `fileHolds`.

### 3.2 The slot at `.restart false o` (a, defs, `SrvKeep.lean`)

```lean
  | .restart false o => iprop(∃ (ρo : ReqNames) (γm γd' : GName) (Dn : backend.Data) (σ : StorContents) (Hs : WalHist)
        (i : w64) (A : List EntryModel) (m : Membership) (a : WalA GF) (J i0 : Fs.Ino),
      ⌜γ.snapLoc id = some γd' ∧ srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
      raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ snapDirKeep (config.snapDirOf dd) γd' … ∗
      □ srvImgP γ ρo id dd Sr σ i A Dn m ∗          -- the image's persistent rows (srvCrashImageAt's persistent part)
      walRowF dd id σ Hs a ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs ∗
      (if o then bkOpenRow dd J i0 Dn else bkImgRow dd J i0 Dn))
```

- `walRowF` has `walNoSaveF`'s two-state shape (`SrvKeep.lean:119`). Before `openWALFromSnapshot` returns, it is
  `walImgRow`. From then until `newRaftNode`, it is the open WAL's history handle `walHistH h (walRestartHist Hs) true`
  (with `h`'s area `a`) beside `srvCrashRows dd a`. `newRaftNode` moves the handle into `rnDurInvK` with the phase,
  as the first start does.
- `bkOpenRow` holds the crash-mode commit invariant `cmtInvKc` at the backend's names, its token and the `db` name.
  These are `KeepB`'s rows without the witness `k : SrvKN`; the slot cannot name `k` before the WAL handle exists
  (P4-6).
- Case 2's rename changes `(i, A, Dn)` to `(j, Ls, Ds)`. The binders are existential, so the rename's step
  re-establishes `□ srvImgP` at `j` from `snapHeld`'s image certificate (`srvImageM j Ds`, persistent). Note `Dn`
  is the key's (`srvKeyAt`). The key fixes the closed backend's data only at `.restart _ false`, which the rename
  passes through with `o = true`. Check that `srvKeyR`'s `k.Dn = D` clause is not needed at `.restart true true`;
  it is phase-indexed, `SrvKeep.lean:218`.
- `srvKeepRestart_alloc` (`P/MemberSlotAlloc.lean:178`) takes these rows from `srvCrashImageK` at P3's restart arm.
  `srvCrashImageRest` (`NewServerDistCanonical.lean:552`) loses them.

### 3.3 The restart contract's lent form (a, proved: S5/S6's text and core; post on #50 first)

Both cases of `bootstrapCrashContract` (`InvCrashImage.lean:154,220`) replace
`srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp)` by a provider over an invariant name `Nk`.

```lean
/-- The image's rows lent: at every mask containing `Nk`, the WAL row (or, after the open, its handle) and the
backend row can be taken and must be put back in the same atomic step, at a read-equivalent history and an image
backend (the row predicates of §3.2). The graceful instance is exclusive ownership (`srvFilesLent_own`). -/
def srvFilesLent (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) (a : WalA GF)
    (Nk : Namespace) : IProp GF :=
  □ (|={⊤, ⊤ ∖ ↑Nk}=> ∃ R, srvRowsAt dd id σ Hs D a R ∗ (∀ R', ⌜srvRowStep R R'⌝ -∗ srvRowsAt dd id σ Hs D a R' ={⊤ ∖ ↑Nk, ⊤}=∗ True))
```

- `srvRowStep` allows only the steps of §1: the history to `walRestartHist Hs`, the backend closed→open (by the
  crash-mode `OpenBackend`'s AU: `newFileM (.crash i0 KB …)`, whose `Qc` is the open row's token), and the
  `.recover` rename. In Lean the provider is the keep slot's invariant (`srvKeepInv`), opened with `notCrashed`.
- The AUs it feeds are those the libraries already take. The WAL's are proved specs: `wal.Open.spec`
  (`Spec/.../wal/Open.lean:51`), `WAL.ReadAll.spec` (`:74`), `wal.Repair.spec` (`:57`),
  `WAL.RecordSnapshotDrop.spec`. The backend's is the existing axiom `storage.OpenBackend.spec` in crash mode
  (`Spec/.../storage/OpenBackend.lean`; G1 (β), `notes/axiom-review/openbackend-crash.md`). So no new Go claim.
- The masks: every AU above is at `walAuMask` or `⊤ ∖ ↑(dbNs path)`. `Nk = srvKeepN` must be disjoint from both.
  Check it in R1.
- `openWALFromSnapshot.spec` (`Spec/.../etcdserver/openWALFromSnapshot.lean`) and `wal.restartOk` change so that
  the history handle stays with the provider: post `walReopened` without `walHistH`.
- The graceful contract `bootstrapRestartContract` stays an instance: a provider from exclusive ownership, by a
  fresh invariant, `srvFilesLent_own`. Its users do not change.
- t7's relay `Kw` (T7-M6: pre `Kw a`, post `bootOkR … (Kw := Kw)`) becomes unnecessary: `srvCrashRows` is in the
  slot from the start. Keep the parameter at `Kw := emp` until a cleanup.

### 3.4 One crash lemma (a, defs/proof, `P/`)

`srvImageK_crash`: at generation `L`, given
- `crashed`, `crashRest Q … []`, W1 and A1 from `Q`;
- `raftState γ.cl id S` with the vacancy's crash token, `snapDirKeep`;
- `walRowF … a` (or `walImgRow`), `bkImgRow` or `bkOpenRow`;
- `□ srvImgP …` and the restart facts with the new generation's `idPfxInv` (§9's input, as `memberRestartFacts_gen`);

it gives `memberRestart` at `L'` in keep form (`srvCrashImageK`, from `walBootCrash` at the new area, which also
gives `walAreaHeld`).

It is today's `memberKeepR_crash_law_holds` (`P/MemberBoot.lean:200`) without raft's durability. The WAL history
comes from the fragment (`walDiskAt_crash_keep`), not from `rnDurK_crash`, and the raft state is the slot's ghost
`Sr`. The backend closed case uses T10's closed-keep phase, and the open case the open-keep phase
(`memberBackend.law`, whose payload `bkPayload` makes every data a crash leaves an image). Users:
- B4-R's `.restart false o` case;
- B4-R's pre-boot restart disjunct (its rows are `srvCrashImageK`'s, already in keep form);
- the `.restart true` law, whose image construction becomes this lemma after T2's `rnDurK_crash` gives the WAL
  history;
- t7's `srvCrashRows_areaHeld`, `_filesRT` (`cut = 0`: `walImgRow` states it, and the producer gets it from T7-S1's
  `d.pur = 0` plan) and `_restartDirs`, which are the same construction (§6).

The pre-boot first-start disjunct (`memberFirstL` at `L`, then `L'`) is B4-F's leftover crash (`etcd-crash-b4.md` §7).
It is not this lemma.

## 4. Proposed statements and their classes

| Statement | File | Change | Class |
|---|---|---|---|
| `walImgRow`, `bkImgRow`, `srvCrashImageAtK`, `srvCrashImageK` | `InvCrashImage.lean` | new defs (§3.1) | (a) |
| `memberRestart` | `P/MemberGen.lean:127` | over `srvCrashImageK` | (a) |
| `srvKeepAt .restart false o`, `walRowF`, `bkOpenRow` | `SrvKeep.lean` | rows added (§3.2) | (a) |
| `srvCrashImageRest`, `NewServer.crashAware_dist.law`'s crash arm | `NewServerDistCanonical.lean:552,596` | rows moved into the slot; a `.law` (theorem A's `hNS`) | (a) |
| `srvKeepRestart_alloc` | `P/MemberSlotAlloc.lean:178` | takes the rows | (a) |
| `srvFilesLent`, `srvRowStep`; `bootstrapCrashContract.kept`/`.recover` pre | `InvCrashImage.lean` | lent form (§3.3); proved contract, S5/S6's text | (a); **post on #50 first** (Upamanyu's worker) |
| `openWALFromSnapshot.spec`, `wal.restartOk` | `Spec/.../etcdserver/`, `WalApi.lean` | handle stays lent | (a) |
| `srvImageK_crash`, `memberFirstCrashR_law_holds` | `P/` new module | §3.4 | (a) |
| `walRead_restartHist` (+ files' facts) | `WalHistLemmas.lean` | new lemma (R1-c2) | (a) |
| image predicate and the raft-term key | `InvImage.lean`/`BackendImage.lean` | only if R1-c1 fails | (a) |

No (b) and no (c). The trusted texts used (`storage.OpenBackend.spec` in crash mode, bbolt's A1, the WAL's W1) are
used as they stand.

## 5. Staged plan (riskiest first)

| Stage | Content | Class | Sessions |
|---|---|---|---|
| R1 | Texts of §3.1–3.3. Checks c1 (raft-term key in the image predicate and `bkPayload`), c2 (`walRead (walRestartHist Hs) = walRead Hs` and `walFilesFactsC`/newest pair kept), c3 (masks; the crash-mode open's `Qc` and the flip to `o = true`), c4 (`durNamed` after the non-synced rename: ext4 config C commits it with the next journal commit; the `Closed` cut of `crashShared`). Post §3.3 on #50 | (a) + review | 1 |
| R4 | The contract's lent form: S5/S6's core over `srvFilesLent` (`Exist`, `Unsaved`, `IsDirWriteable`, `ValidSnapshotEntries`, `Open`, `ReadAll`, `Repair`, `RecordSnapshotDrop` fed from the provider; the backend in crash mode; the rename's slot step); `openWALFromSnapshot`/`wal.restartOk` handle lent; `srvFilesLent_own` for the graceful instance | (a) | 3–5 |
| R2 | `srvImageK_crash` (with t7's `walBootCrash` row work: one stage); B4-R's closed case and the pre-boot restart case | (a) | 2–3 |
| R3 | Producers: the crash laws return keep form; `memberRestart` restated; P3's slot allocation with the rows; `srvCrashImageRest` shrunk; `Kw := emp` | (a) | 1–2 |
| R5 | B4-R's open-backend and rename states; `hNS`'s crash arm restated; theorem A's `hR` discharged | (a) | 1–2 |

Total 8–13. R4 is riskiest (proofs of another worker's contract, the WAL handle's ownership through
`openWALFromSnapshot`). R2 can start in parallel after R1, since it needs only §3.1–3.2's texts.

## 6. Composition (nothing designed twice)

- **t7's crash arm.** Tie 7c's image row `srvFilesCHA … a ∗ srvCrashRows dd a` is `walImgRow`'s plain shadow.
  §3.1 replaces it by the keep form, and t7's three remaining row sorries (`NewServerRAt.lean`: `_filesRT`,
  `_areaHeld`, `_restartDirs`) become outputs of `srvImageK_crash` (§3.4). Do them once, in R2. The `Kw` relay is
  superseded (`Kw := emp`). `srvCrashImageAt_disk`'s graceful use goes through `srvCrashImageAtK ⊢ srvCrashImageAt`.
- **S6's torn arm.** `walImgRow` admits a torn file (no `□ (walTornI → False)`), as `srvFilesRTA`. `Repair` leaves the
  history unchanged, so a crash before or after it gives back the same case. No new case.
- **CS-26.** Case (2) (`i < bootLen ≤ σ.commit`, t7's `mb` generalization) needs nothing here. The row predicate is
  stated over the image, whatever its case. Case (3) (`σ.commit < bootLen`) is B4's P6 split, and so is
  `σ.commit < i`, if the contract later covers it. `catchUpWithBackend`'s writes then extend `srvRowStep` (a new
  read `σ'` and raft state). Until then `srvRowStep` is read-equivalence, which the contract's premises make the
  only reachable step.
- **B4-F.** `walRowF` reuses `walNoSaveF`'s shape (fragment, then `walHistH`). The pre-boot `memberFirstL` disjunct
  uses B4-F's leftover crash (§7 of `etcd-crash-b4.md`). The `.first true true true` case is already the restart
  law, so it uses §3.4's lemma after R2.
- **§9 (`idPfxInv` at `C.gen`).** B4-R needs the restart facts at `L'` exactly as the `.restart true` law does
  (`memberRestartFacts_gen`'s input). Whatever route §9 takes (`nodeBootG`) serves both.

## Findings for the coordinator

- No Go bug in the restart's `bootstrap` (§1).
- The F2 of `etcd-crash-b4.md` is wider than stated. It reaches the pre-boot restart case too: `memberRestart`'s
  image is in plain form, which no crash consumes. So `srvCrashImage` itself must carry keep form (§3.1), not only
  the slot.
- The `Kw` relay T7-M6 merged is superseded by this design. Decide before t7 spends more on it.
