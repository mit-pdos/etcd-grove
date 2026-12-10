# H7's composition: `bootstrap.wp_proofFirstK : bootstrap.specFirstK` (plan, 2026-12-08)

Status: **plan only**, written read-only against `nomode-n3-h7/2026-12-08` at `bfa79afde8`. Nothing was built or
checked with Lean; every file:line below was read at that head. It covers: the proof of `bootstrap`'s first start in
crash mode against `bootstrapContractK` (`FirstContractK.lean`), its Link entry, and the dist lemma that gives
`bootstrap.firstK.law` (theorem A's `hBK`). It relies on the decided texts N1-N8, B2, T3 and T4 rev. 2
(`notes/n3/h7-specs.md`, `h7-n4-specs.md`, `coord03/t4-slot-answer.md`, ledger "hNS H7 …").

**Read §0 first. Obligation (i) fails for `Discard`'s rename as the slot stands.**

## 0. Findings that block or change the plan

### 0.1 Obligation (i): the rename steps and the slot's crash law. FAILS for `Discard`, holds for `Create` up to the lend.

The slot's crash law is generic: `srvKeepInv_crash` (`SrvKeep.lean:560-579`) returns `£2 ∗ ▷ srvKeepAt … ph` for some
`ph`. For `.first`, the WAL row is the else branch at `:431-434`, which is `walNoSaveR` (`:113-114`):
`if e && blank then walNoSaveF1 else walNoSaveF0`. The crash consumer is `memberFirst_walCrash`
(`WalNoSaveCrash.lean:53-135`).

1. **No lent arm (Discard and Create both).** `walNoSaveF0` (`SrvKeep.lean:73-76`) holds the *exclusive* fragment
   `walDirIsI dir i o`. `memberFirst_walCrash` consumes that fragment (`WalNoSaveCrash.lean:53-62`). The fragment
   therefore sits in the row, and code needs it to commit `Discard`'s AU₁ and `Create`'s rename AU.
   - Both AUs are **plain**. `osAUnc`'s accessor (`Proof/os/SharedAu.lean:133-136`) consumes `notCrashed` before the
     step, which is why N8 and N6 decided AU₁ and the rename AU plain.
   - So code cannot open the slot at the commit. `srvKeepInv_acc` (`SrvKeep.lean:583-600`) needs `notCrashed`.
   - The fragment must therefore be *lent* out of the row across the step. But the row has no lent form, and a fragment
     held by code is lost at a crash.
   - `srvFilesLent` (`InvCrashImage.lean:499`) is a lend for the restart slot, not for this row.
2. **No clean token after `Discard`'s AU₁.**
   - After AU₁ the WAL is at incarnation `ic+1`, unnamed (`Spec/.../wal/Discard.lean:55-79`).
   - `walNoSaveF0` requires `walCleanI dir i` whenever `o` is present. The next generation needs it too:
     `walAreaUnnamedK` (`BootLeft.lean:214`) and `walAreaUnnamedA_intro` (`WalNoSaveCrash.lean:230`).
   - Nothing mints `walCleanI dir (ic+1)`. `Discard`'s spec gives none, and `walTornAuth_bump` (`Ghost.lean:1927`)
     drops `dir` from the clean set `Cc`.
   - Without a fix, a crash between AU₁ and AU₂ has no row to land in.
3. **`Create`'s rename is admitted, up to the lend.** At `blank = false`, `walNoSaveF0`'s arms are:
   - `o = none`;
   - the unnamed `ExistFalseOk` WAL, at `blank = true` with `walNamed`. That arm is unreachable once we flip `blank`
     early, which is fine because arm 3 covers it;
   - arm 3, `blank = false`, which admits any `o` that has `walCleanI`.

   The rename AU's post gives `walDiskAtI fresh ∗ walCleanI` (`CreateSrv.lean`). Both namings therefore fit arm 3,
   once code can commit at all (item 1).

**Proposed fix (needs etcd-grove-03, the slot's owner, and a ledger entry before any edit):**

- **(F1) A lent arm for the WAL row.**
  - Change `walNoSaveR`'s `F0` case to `walNoSaveF0 … ∨ walLentF γl`. In `walLentF γl`, the row holds
    `cinv_own γl ½` and `cinv walLentN γl (∃ i o, walDirIsI dir i o ∗ walNoSaveD-facts ∗ (walCleanI dir i if o present))`.
    Code holds the other `cinv_own γl ½`.
  - Code's plain AU opens the cinv with its own half and does not need `notCrashed`.
  - At a crash, `memberFirst_walCrash_lent` opens the cinv with the row's half. It takes the fragment and applies the
    same keep-lemmas `memberFirst_walCrash` uses (`walDiskAt_crash_*`, `walAbsent_crash_keep`, `Crash.lean:1290-1414`,
    `DiscardCrash.lean:62`, all of which return the old fragment), then closes it. The keep-lemmas are what make this
    work.
  - The lend ends (cinv cancelled, both halves together) at the next crash-aware step, inside a slot open:
    `Discard`'s AU₂, or `Create`'s end AU.
- **(F2) `Discard`'s AU₁ mints the clean token for `ic+1`.**
  - Given `walCleanI dir ic`, AU₁'s post adds `walCleanI dir (ic+1)`. The source is `walTornAuth_mint` (`Ghost.lean:2128`)
    in `Inv.lean:1338-1346`, as `Create` does.
  - This is a WAL-package change to `Discard`'s spec (an N8 revision): ledger entry first, then the `interface/` diff.
  - Alternative, if F2 is refused: AU₂ is crash-aware, so the row could take the unnamed WAL at `ic+1` without a clean
    token, through a new `walNoSaveF0` arm (`o.isSome ∧ d.named = false ∧ d.H = []`, no `walCleanI`). That arm would
    need a new crash lemma and a new `walAreaUnnamedK` variant without `walCleanI`, and it touches `BootLeft.lean`.
    F2 is smaller.
- **(F3) Flip `blank` to `false` *before* `Discard`, not at AU₂ (this differs from N8's text).**
  - Do it right after `removeBackendDurably` (N3), whose `dbDurOk` first disjunct says `db` is durably gone.
  - Then both namings sit in `walNoSaveF0`'s `blank = false` arm 3 throughout `Discard` and `Create`, and the row's
    `blank` stays `false` until `Create`'s end AU flips it to `true` (Q-D 1).
  - Check with etcd-grove-03: `dataKeepF`/`dbKeepF … blank` must accept `blank = false` with `db` gone
    (`dbStOk false none = True`, `DbKeep.lean:48-50`, so yes for the `db` row).

### 0.2 `FsNoErrOn` has no source in `bootstrapContractK`

N1 (`Unsaved`'s fourth conjunct, `Spec/.../wal/Unsaved.lean:70-71`), N3 (`removeBackendDurably`, to refute
"`err = nil` with `db` still there") and `Discard` (premise on `dir`, `dir.tmp`, `r`) each need `FsNoErrOn` of the paths
they touch.

- `WalA`'s `Sio` (`WalRecs.lean:138-157`) covers all inodes, `a.dir` and `dir`'s children. It does not cover `r`, the
  backend path or `member/snap`.
- `walAreaOk` (`CreateDefs.lean:119`) has no `Sio` facts either.

**Fix (cheap):** give `specFirstK` the binder `[backend.FsNoErrAll]` (`InvBbolt.lean:143`).
- `fsNoErrAt_of_all` (`Proof/runtime/RootClaim.lean:236`) then gives `FsNoErrAt` of any fitting path, as
  `bootstrapBackendExistNamed.lean:49` does.
- The `Fs.DirFits cfg.DataDir'` of `bootCfgFresh` (`InvBoot.lean` ~705) gives the fits for `dd`, `member`, `member/wal`
  and `member/snap/db`. A small pure lemma is needed for the children, possibly already in `BootFsLaws`.
- Dist discharges the binder from `etcdFsExts_sat` (`examples/lib/etcdstart/FsExts.lean`, already used for
  `FsNoErrAll` by `CrashImageKRFHolds.lean`).
- This is an instance binder on a spec, so it strengthens what dist must give (MEMORY: "generic binders strengthen
  axioms" applies to axioms; here the binder is on a proved spec and adds no axiom). Still, name it in the ledger entry.
- Without it, the `¬ FsNoErrOn` branch of N3's success arm leaves `db` possibly present, and the `blank` flip (F3) is
  impossible.

### 0.3 N7 is still needed

`bootstrappedCluster.Finalize`'s spec is at tag `none` only: `newPostK` = `newPostKM … none` (`InvNew.lean:170/185`),
and `bootNewPostIn` (`BootFinalizeR.lean:80`) hard-codes `isStopChansM … none`. The crash-mode backend is opened at the
tag `t = some …` (T4), so Finalize must be generalized to `tg`: `Finalize.specM tg`. Its proof is a re-index of the
existing one. `bootstrapRaft` takes no backend and needs no tag.

### 0.4 Q-D (obligation (ii)): satisfiable with the plan below

- **Q-D 1, the `γc` tie across the blank flip.** At `Create`'s end AU (crash-aware), the composition opens the slot. It:
  - cancels the WAL lend (F1);
  - replaces `walNoSaveF0` by `walNoSaveF1` at the new handle `h'` (same `toWalA`);
  - flips `blank` to `true`;
  - shoots `γc` (`own 1 none ↦ discard (some (srvOpenKey k'))`, with `k' := {k with h := h', …}`) and moves `Kb` to
    `k'` by (O2) `srvRehandleKbLaw` (`FirstContractK.lean:107-109`);
  - keeps the persistent shot for the post.

  The tie at `SrvKeep.lean:440-444` (`if e`: `own 1 none` at `blank = false`, the shot at `blank = true`) holds on both
  sides, because `e = true` already (the e flip after `bootstrapBackend`).
- **Q-D 2, a crash after the end AU and before `Create` returns.** The row is `walNoSaveF1` at `e ∧ blank`.
  `memberFirst_walCrash` covers it (`WalNoSaveCrash.lean:123-135`, `walHistH_crash_blank_clean`), and it is the same
  state as at `bootstrap`'s return.
- **Q-D 3.** `dbDurOk` is as in N3. Its first disjunct is what F3 uses.
- **Q-D 4.** Scope `.first` only. `bootstrap.specFirstK` fixes `haveWAL = false`, so the `:135-147` branch is refuted by
  `wal.Exist`'s post plus `walAreaFreshK`/`bootResLeftK`.

## 1. The statement

`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapFirstK.lean` (spec tier):

```lean
abbrev bootstrap.specFirstK : Prop :=
  ∀ [backend.FsNoErrAll]  -- §0.2
    (cfg …) (X L γph γt kr KbL KbcL …),
  bootstrapContractK-premises (O1-O3, srvOpenLeftLaw (T4 O4)) →
  {{ isPkgInit etcdserver ∗ ∃ H, bootNetOk H cfg U ∗ bootstrapContractK.pre … }}
    bootstrap #cfg
  {{ … bootstrapContractK.post … }}
```

The statement follows the pattern of `bootstrap.specCrashContract` (`bootstrapRestartBranch.lean` ~405): for all
deployment names, `isPkgInit ⊢ contract`.

`bootstrapContractK` must first take T4 rev. 2's additions, which are **not yet in Lean**: `token γt` in the pre,
`srvOpenLeftLaw` (O4), `γt = kp.γo`. This is a prerequisite edit of `FirstContractK.lean:142-189`. The network premise is
N5's `∃ H, bootNetOk H cfg U` (`BootNet.lean:38`).

## 2. Per step

Notation:
- **Mode**: `P` means plain, `C` means crash-aware (the callee's AU commits with `notCrashed`).
- **Row**: the slot row touched. `SrvKeepPh` is `.first node snap be` (`SrvKeep.lean:357`); `blank` is the row's existential, not a phase field (§4 R2/R3).
- **Ghost**: the ghost steps.
- **Left**: the three leftover cases of `wal.bootResLeftK` (`KeepSlotRows.lean:72-76`): (A) fresh, no WAL; (B) a blank
  named WAL; (C) an unnamed blank WAL.

The starting phase is `.first false false false`.

| # | Go (bootstrap.go) | callee spec, mode | row | ghost | (A)/(B)/(C) | post / error |
|---|---|---|---|---|---|---|
| 1 | `:63` `TouchDirAll(DataDir)` | N2's lent `TouchDirAll.spec` (h7-specs N2-os), P | the slot's data row is the lender (`osNamesLend`'s `Ld := ghostVar γdr ½ x`, T4 rev. 4: code's half of the row's state ghost; G-S13), code holds `½` of `jd`'s claim | **B2 DirCl split**: `osNames_splitAt jd` (h7-specs N2 rev. 8, lemma (a)): code's `½ .except []` → `.only [.touch]` ⊎ `.except [.touch]`, merged back after (lemma (b)) | same in all three | err `:64` → error post with `∃ph` = `.first false false false`, code's halves merged back (lemma (b)), `fmt.ErrorfWrap` as in the plain proof |
| 2 | `:67` `TouchDirAll(MemberDir)` | same, P | as 1 (`jm`'s claim; `Ld` at `γdr`) | DirCl split/merge on `jm` | same | err `:68` → as 1 |
| 3 | `:70` `bootstrapSnapshot` | `bootstrapSnapshot.spec` in its `.lent` form (h7-specs N2-os; open hyp `h_etcdserver_bootstrapSnapshot`), P; `Fatal` on `TouchDirAll` error (`:242-282`), so no error return | `dataKeepF`'s member-directory claim `(jm, .only [snap])` lent by DirCl (lemma (c)), the lender state code's `γdr` half (T4 rev. 4; G-S13) | DirCl split on `jm` at `snap` (B2; `js` stays whole; corrected 2026-12-09, was "split on `js`") | same | ok: `snap` dir present, durable spine (`osSpineDur`, `InvCrashImage.lean:66`) |
| 4 | `:71` `NewRoundTripper` | `rafthttp.NewRoundTripper` spec (N5: from `bootNetOk H`), P | none | none | same | err `:72-73` → error post at `.first false false false` |
| 5 | `:76` `wal.Exist` | `wal.Exist.spec` (`Exist.lean:55`), AU is C (`notCrashed -∗ AU`) | **open/close** the slot (needs `notCrashed`), read `walDirIsI dir ic o` in `walNoSaveF0`, commit unchanged | `au_frameR` (`Exist.lean:73`) | (A) `o = none` → `b = false` by `FsNoErrAt dir` (§0.2) · (B) named blank, `b` arbitrary · (C) `ExistFalseOk` | `haveWAL := b`; `b = true` in (B) or (C) (`ExistFalseOk` constrains only `b = false`; ledger "N3 rev. 6 (G-S7)") |
| 6 | `:89` `wal.Unsaved` (only if `haveWAL`) | `wal.Unsaved.spec` (`Unsaved.lean:51`) with `cl := true` and the row's `walCleanI` (persistent: copy), C | open/close, unchanged | — | (B) and (C) (ledger "N3 rev. 6 (G-S7)": case (C) reaches here too): N1 gives `(true, nil)` (empty history, clean) | `:90-91` `uerr` → warn, keep (`haveWAL` stays, `b = true` by N1 forces the Discard branch) |
| 7 | `:93` `removeBackendDurably` | N3 spec (`Spec/.../removeBackendDurably.lean`), P (its renames/removes are on `db`, lent by `dbKeepF_take`, h7-n4-specs) | `dbKeepF` lend (T4: `dbOpenF` not yet) | — | (B) and (C) (ledger "N3 rev. 6 (G-S7)": case (C) reaches here too) | err `:94` → error post (`∃ph`, `.first false false false`), `dbKeepF` back. ok: `dbDurOk` first disjunct (needs §0.2) → **F3: open slot, `blank := false`** (phase stays `.first false false false`; `blank` is the row's existential, §4 R2) |
| 8 | `:96` `wal.Discard` | N8 (`Discard.lean:55-79`, + F2), AU₁ **P**, AU₂ **C** | **F1 lend** of the WAL row before AU₁ (slot open: `walNoSaveF0 ↦ walLentF`); AU₁ inside the cinv; AU₂ inside a slot open: cancel the lend, row `walNoSaveF0` at `walAbsentI (ic+2)` (`o = none`, arm 1) | F2: `walCleanI (ic+1)` at AU₁ | (B) and (C) (ledger "N3 rev. 6 (G-S7)": case (C) reaches here too) | err `:97` → error post; the lend must be closable at every error point: AU₁ done or not, AU₂ done or not (the cinv holds either) — `walLentF_close` lemma below |
| 9 | `:99` `haveWAL = false` | — | — | — | (B) joins (A)/(C): `walNoSaveF0` at `o = none` or `ExistFalseOk` | — |
| 10 | `:102` `bootstrapBackend` | first arm (h7-n4-specs: BModeF, `Fx/mf/D0/Qc0/Qo0/xb`, `newFileM`), at tag `t` (T4), C at its open commit | `dbKeepF` → `dbOpenF` (T4 rev. 2: token `γt` code→row→`Kb`; `γc own 1` pre→row(`dbOpenF`)→tie) | **e flip**: `srvKeepFirst_flipE` (`E/SrvKeepFlipE.lean`, h7-n4-specs): `.first false false false ↦ .first false false true` (`be`), `dbKeepF_take`; `srvDbName ½` from the flip only | all | err `:104` (`err ≠ nil ∧ xb`) → error post with the row at `dbOpenF` (Validate's error leaves it at `.first false false false`, t4-slot-answer pitfall) |
| 11 | `:121` `bootstrapCluster` | as in the plain proof, P | none | — | all | err `:123-124` → `backend.Close` **crash-mode at tag `t`** (h7-n4-specs), error post at `.first false false true` |
| 12 | `:128` `bootstrapStorage` → `:231-240` `bootstrapNewWAL` → `wal.Create` | N6 layer 2 `wal.Create.specSrv` (`CreateSrv.lean`; open Link hyp `h_wal_Create_Srv`); rename AU **P**, end AU **C** | **F1 lend** before the rename AU; `walAreaFreshAK` assembled from the lent row + area pieces (lemma `walAreaFreshAK_of_left` below); rename AU inside the cinv (arm 3, `walCleanI` from the AU's post); **end AU inside a slot open**: cancel the lend, `walNoSaveF0 ↦ walNoSaveF1` at `h'`, `blank := true`, **γc shot**, `Kb` by (O2) — Q-D 1 | γc shot; phase stays `.first false false true` | all | `bootstrapNewWAL` has no error return (it `Fatal`s); a crash after the end AU: Q-D 2 |
| 13 | `:130` `Finalize` | **N7** `Finalize.specM t`, P | none | — | all | err `:131-132` → `Close` at `t`, error post at `.first false false true`, `γc` shot (the error post's `∃ph` admits it) |
| 14 | `:150` `bootstrapRaft` | as in the plain proof (no tag), P | none | — | all | — |
| 15 | `:151-157` return | — | phase `.first false false true` (R2/R3) | — | — | `bootOkK … (some k.i0) (hw := some h')` (`InvBoot.lean:365`): `Hwal` at the tag, `Hsdo/Hsfree True`, `HrDirs` = `dataHalfK` (T3, `InvBoot.lean:143`) assembled from the DirCl halves; `cmtInvKc`; `γc` shot |

Every error post (`FirstContractK.lean:142-189`) is `∃ ph, srvKeepPh γph ½ ph ∗ …`. The composition only has to return
its phase half, plus `dataHalfK`-free resources (the error post drops the data halves into the row). A **`walLentF`
outstanding at an error return is not allowed**: steps 8 and 12 must cancel the lend before every return. `Discard` and
`Create` have no early return between their AU₁/rename and AU₂/end except `Discard`'s error after AU₁, which needs
`walLentF_cancel_any` (below).

### 2.1 Steps 5-12 and the success post under (p)+(p′) and γw (n4b, 2026-12-09; ledger "hNS H7 (p)", "(d) + F1" (α))

Notation: `S` = the slot (`srvKeepInv`, `srvKeepN`), `L` = its generation (`hG.goose_localGS = {L with …}`, so the
specs' `notCrashed (hC := hG.goose_localGS.goose_crashGS)` is `L`'s), `a = kp.h.toWalA` (code's area by (p)), `γw = kp.γw`.
Code holds `ghostVar γw ½ (.own i o)` from the pre. "Open S" = `srvKeepInv_acc` with `notCrashed` (inside a crash-aware
AU: the AU's; elsewhere: `wp_notCrashed_acc` before the next step), `▷` stripped by `later_exists_except0` (the rows used
are timeless; the row's `inv walLentN` copy is dropped, code has its own). Masks: `walAuMask = ⊤ \ osfs \ osfsShared \
walfs`; `srvKeepN`, `walLentN` are `nroot.@"srvKeep"`, `nroot.@"srvWalLent"`: in `walAuMask`, disjoint.

- **5 `Exist` (C, ic := i from code's γw half).** In the AU: open S, the row's arm is `.own` (code's `.own i o` agrees:
  not lent, not `walNoSaveF1` since `e = false`); `walNoSaveF0I h blank i o` gives `walDirIsI dir i o`; commit unchanged,
  close. `Q o` records `o` (with the row's pure facts: `walNoSaveD`, clean, the `blank` tie), which code keeps as pure
  facts: the row cannot move without code's half.
- **6 `Unsaved` (C, (B) and (C), `cl := true`).** As 5; `walCleanI dir i` from the row (persistent copy) at step 5.
- **7 N3 + F3.** Unchanged (no WAL row).
- **8 `Discard` ((B), `ic := i`).** Lend (open S at `wp_notCrashed_acc`, `blank = false` after F3): `walNoSaveF0I h false i o
  ↦ walLentF h γl γs` with `ghostVar γs` allocated at `(i, o)` (inv's ½ and code's ½), both γw halves `.own i o ↦ .lent
  γl`. AU₁ (P): `walLent_acc` (mask `walAuMask → walAuMask \ walLentN`), γs agrees `(i, some d)`, give `walDiskAtI dir i d`,
  get `walDiskAtI dir (i+1) {d with named := false}`, update both γs halves to `(i+1, some d')`, close the inv (`noSave`
  kept: `d'` is `d` unnamed; `walCleanI (i+1)` by F2's COMM). AU₂ (C): open S, cancel (`walLentF_cancel`: row's `½ γl`
  (γl agreed by γw) and code's `½`, content with γs agreeing `(i+1, some d')`), give `walDiskAtI (i+1) d'`, get
  `walAbsentI (i+2)`; the row back to `.own (i+2) none` (both γw halves), `walNoSaveF0I h false (i+2) none`. Errors: before
  AU₁ / after AU₁ without AU₂: cancel at `wp_notCrashed_acc` (state in γs), row `.own` at γs's state: `walNoSaveF0I` holds
  at `blank = false` (arm 3) for any `o` with `noSave` and clean.
- **10 the `e` flip.** Unchanged (no WAL row).
- **12 `Create`.** Lend as in 8 (at `.own i o`, `blank = false`). `walAreaFreshAK a dir` from code's pieces at `a` (item 9:
  `bootResLeftKA a` case (A) directly; (B) after Discard and (C): `walAreaBlankAK`/`UnnamedAK`'s pieces less the blank
  WAL's, now absent or unnamed; `osCallPerm (callKey a.R a.r) 1` from its halves). Rename (P): `walLent_acc`, γs agrees,
  `⌜ExistFalseOk o⌝` from the facts code recorded (5, 8): (A) `none`, (B) `none` after `Discard`, (C) the unnamed blank
  (`H = []`, `named = false`); get `walDiskAtI i' fresh ∗ walCleanI i'`; both γs halves `(i', some fresh)`; close;
  `Q1 i' := walCleanI dir i' ∗ ghostVar γs ½ (i', some fresh)`. End AU (C, at `i'`, `h'` with `h'.toWalA = a`, `h'.γ.inc
  = i'`, `h'.md = walMetaEnc id cid`): open S, cancel (γs agrees `(i', some fresh)`): `walDiskAtI a.dir i' fresh`; commit:
  `walHistH h' [] true`; row: `walNoSaveR h' true true γw = dirDurable ∗ walNoSaveF1 h' true` (`walHistH h' [] true ∗
  walCleanI h'.dir i' ∗ ⌜blank ∧ h'.md = walMetaEnc id cid⌝`); `blank := true`; the row's `h ↦ h'` (`srvWalKeep`,
  `dataKeepF`: `toWalA` fields only, to check in Lean); `k' := {k with h := h', cid}`: `srvKPayEq k' kp` (cid free,
  `toWalA` by (p)), `srvKNOk` (`h'.md = walMetaEnc id k'.cid`: `Create`'s `id` is the slot's, to check), `Kb k'` by (O2),
  `γc`: `own 1 none ↦ discard (some (srvOpenKey k'))`, a copy to code; the tie `⌜blank = true⌝ ∗ shot`. Code's γw half
  is dropped (the row's `walNoSaveF1` arm holds none).
- **15 success post.** `∃ k h`, `k := k'`, `h := h'`: `srvKPayEq`, `k.h = h`, `srvKNOk`, `kr (.first false false true) k'`
  (the key's `∀ k, srvKPayEq k kp → kr ph k`), `γc`'s shot, the phase half.

### 2.2 Item 8's stop and the packet for E (n4b, 2026-12-09)

**The stop.** Create's end AU is at `WalFs.walAuMask = ((⊤ \ osN) \ osShN) \ walN`. Q-D 1's blank flip must also flip the
data row (`dataKeepF h dd false true → … true true`). `dataKeepF_blankOn` (`SrvKeepBlankOn.lean`) proves that flip from
the row's spine, but it needs `osNames_overlap` (`↑osShN ⊆ E`) when the row's `cd`/`cm` is `.whole`. Nothing in the row
pins the shape, so item 8 is unprovable at that mask from the row as it stands.

**(C) Consumers of the data row at `e = true`:**
- `srvKeepFirst_lendN` (passes it to `srvFirstPend` at `true true`, after refuting `blank = false`).
- `srvFirstPend` (`dataKeepF k.h dd true true`).
- `memberFirstCrashF0e_law_holds` (`memberAreas_crashLeftG … blank true`: the data at the WAL row's `blank`, the
  leftovers' case).
- `MemberFirstFT` (through `srvFirstPend`, `true`).

None needs the data flag to equal the WAL's flag except F0e, which can lower `true` to `false` by the pure
`dataLeftH_blankOff`.

**Proposed text (A″)**, in `srvKeepAt`'s `.first` row: `dataKeepF h dd (blank || e) e γc γo`. From the backend's move on,
the data row is at `true`.
- The e flip (`srvKeepFirst_flipE`, at ⊤) raises it by `dataKeepF_blankOn`, with the spine from `bootstrapSnapshot`
  and code's `osSharedInv`.
- Item 8 then moves only the WAL row.

**(u)** The row's e-arm witness `k0` is unpinned between the e flip and Create's end. The post needs `k.i0` = code's
open inode. Proposed: a one-shot `γk` (`SrvKN` field, pinned by `srvKeyF` and `srvKPayEq`, allocated with the slot,
pending in the contract's pre beside `γc`). The e flip shoots it to `some k0.i0`, and the e-arm holds
`dghostVar k.γk DFrac.discard (some k.i0)`.

**(v)** The post's `srvKPayEq k kp ∧ srvKNOk γ id dd k` forces `γ.snapLoc id = some kp.γd`. The contract has
`γ.snapLoc id = some γd` for its own `γd`, and nothing equates `kp.γd` with `γd`. Proposed: the premise `kp.γd = γd`.

**Sketch change (n4b, 2026-12-09, after (t)/(u)/(v″)): one lend, at `e = false`.**

At `e && blank` the WAL row's `walNoSaveF1` arm holds no γw half, so a lend at step 12 (e = true) cannot refute it. The WAL
row is therefore lent once, while `e = false` (no F1 arm there):
- (A)/(C) after step 5; (B) after F3, where the lend lemma re-applies `dataKeepF_blankOff`/`walNoSaveR_blankOff` from
  code's post-N3 halves.
- It stays lent through step 8 (both of Discard's updates served from the lend: AU₁ needs F2′, AU₂ at `(ic+2, none)`),
  step 9, the e flip (which does not touch the WAL row) and Create's rename.
- It is cancelled at Create's end (item 8, F1 refuted by `walHistH` exclusivity) or at an error return (unlend at ⊤).

Under (t), item 8 moves only the WAL row (the data row is at `true` from the e flip on). Under (u), the e-arm's γk discard
pins `k0.i0` to code's. Under (v″), `kp.γd` is the key's.

**F2′ (pending ruling).** `wal.Discard.spec`'s AU₁ gives `walCleanI dir (ic+1)` in its post (the proof mints it before the
commit, `DiscardR.lean:432`). The lend invariant needs it at the commit.

### 2.3 (s9): item 8's post under a generic `kr`, the audit (n4b, 2026-12-09)

**Setting.** `bootstrap.firstK.law` quantifies over the key `kr` (`BootFirstK.lean:49`). The proof may use only the
contract's premises, and of `kr` only `hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k`; no `srvKeyF` fact. What it gets
from the slot is what `srvKeepAt`'s rows give at an open, plus ghost agreements with code's halves.

#### The revised proposal (x′): three row additions, no contract premise

Each addition is set at `srvKeepFirst_alloc`, where `kr = srvKeyF …`, or at the `e` flip, which is code's step with
code's witness. The first two use the same shape as the existing γw/γc/γo ties.

- **(x1) γk tie**, in the `.first` `n = false` row: `(∃ γk, ⌜∀ k ph, kr ph k → k.γk = γk⌝)`.
  - Against (u) as ruled ("a SrvKN field tied like γc", one-shot shot at `i0`): no change to the ruled text; it adds
    the tie that "like γc" names and `89f3fe9382` left out.
  - Alloc: `srvKeyF`'s `k.γk = γk`.
- **(x3r) γ/γd tie**, in the same row, replacing the premise (x3): `⌜∀ k ph, kr ph k → (∃ r, k.γ = {γ with reg := r}) ∧
  γ.snapLoc id = some k.γd⌝`. These are exactly the two `srvKNOk` fields that depend on the payload. Here `γ` and `id`
  are `srvKeepAt`'s own parameters.
  - Against (v″) (`srvKeyF … ∧ k.γd = γd`, the bare premise `kp.γd = γd` rejected): (v″) unchanged. The contract's
    pre is unchanged from (p).
  - Alloc, at `MemberCrashBoot.lean:367-372`:
    - `srvKeyF` gives `k.γ = {(memberClD c d boot).γ with reg := r}`, which is the slot's `γ` (`= {γ with reg := γ.reg}`).
    - `srvKeyF` gives `k.γd = γd`, and memberBoot's `%Hsloc` gives `γ.snapLoc id = some γd`.
    - `srvKeepFirst_alloc` gains the hypothesis `γ.snapLoc id = some γd` and two conjuncts in `hkr`.
- **(x4) rehandle closure**, in the `.first` row's `e` arm, at the witness `k`: `⌜∀ (h' : WalH GF) (c : w64) ph,
  h'.toWalA = k.h.toWalA → kr ph {k with h := h', cid := c}⌝`. It mirrors `srvRehandleKbLaw` (O2).
  - It is new text, not covered by any ruling.
  - Set by the `e` flip: code's witness `k0` has `srvKPayEq k0 kp`. A rehandle changes no payload field (`toWalA`
    is kept), so `hkr` gives the closure.
  - Why it is needed: at Create's end the row's witness must become `{k0 with h := h', cid}`, which needs
    `kr (.first false false true)` of it. A generic `kr` gives that only through `srvKPayEq … kp`. That in turn
    needs every payload field of `k0` tied to `kp`'s: `ρo`, `sd`, `γm`, `γi`, `γq` and `γpf` are untied, and `srvKeyF`
    pins none of `γm`, `γq`, `γpf`, so alloc cannot tie them.
- **(x2) dropped.** `J` needs no pin: the post's witness takes `J` and `jd` from the row's witness.

#### The success post, conjunct by conjunct

The open is at Create's end update (mask `walAuMask`), with the slot opened by the update's `notCrashed`. Notation:
- `k0` is the row's `e`-arm witness at this open;
- `h'` comes from Create's end update: `⌜h'.toWalA = a ∧ h'.γ.inc = i ∧ h'.md = walMetaEnc id' cid⌝`, with
  `a = kp.h.toWalA` from the pre's `bootResLeftKA kp.h.toWalA`;
- `i0c` is code's open inode;
- `γB` is code's backend name.

The post's witness is `k := k1 = {kp with h := h', cid := cid, i0 := k0.i0, J := k0.J, jd := k0.jd, γb := γB.db}`, a
witness built for the post (not the row's). Sources:

| Conjunct | Source |
|---|---|
| `srvKPayEq k1 kp` | By construction: only non-payload fields change, and `toWalA` is `a` (Create's update and the pre). |
| `k1.h = h` | `h := h'`. |
| `kr (.first false false true) k1` | `hkr`. |
| `srvKNOk`: `∃ r, k1.γ = {γ with reg := r}` | (x3r) at `kp` (`hkr` with `srvKPayEq kp kp`). |
| `srvKNOk`: `h'.dir = srvWalDirOf dd` | The row: `srvKNOk k0`, and `k0.h.toWalA = a` (the row's `toWalA` tie at `kp`). |
| `srvKNOk`: `h'.md = walMetaEnc id cid` | Create's update, if `id' = id`. **Open check (already in §2.1): Create's `id` is the contract's `id`.** |
| `srvKNOk`: `γ.snapLoc id = some kp.γd` | (x3r) at `kp`. |
| `srvKNOk`: `theFs`, `(dd, k0.jd) ∈ R`, `(r, jr) ∈ R`, `r ≠ dd`, `IsUnder r dir`, `snapDirOf`, `PathFits` | The row: `srvKNOk k0`, read through `toWalA` (`R`, `r`, `jr`, `dir` are `WalA` fields). |
| `bootOkK … (some k1.i0) (hw := some h')` | Code's record at `i0c`. `k0.i0 = i0c` comes from the row's `dghostVar k0.γk □ (some k0.i0)` against code's copy `dghostVar kp.γk □ (some i0c)` (from the `e` flip), with `kp.γk = k0.γk` by (x1). |
| `∃ γB P W Pk, ⌜γB.db = k1.γb⌝ ∗ cmtInvKc … k1.i0 …` | Code's, at `i0c`, with `k1.γb := γB.db`. |
| `dghostVar kp.γc □ (some (srvOpenKey k1))` | The row's γc, `own 1 none` (the tie's `blank = false` arm; `blank = true` is refuted by `walHistH` exclusivity), shot at `srvOpenKey k0''` with `k0'' = {k0 with h := h', cid}`. `srvOpenKey k1 = srvOpenKey k0''` by construction (`walHKey h'`, `cid`, `k0.i0`, `k0.J`, `k0.jd`). `kp.γc = k0.γc` by the existing γc tie. A copy goes to code. |
| `srvKeepPh γph ½ (.first false false true)` | Code's half; the phase does not move. |

**The row after the commit.** The witness is `k0''`:
- `srvKNOk k0''`: from `srvKNOk k0` through `toWalA`, plus `h'.md` (the same `id` check).
- `kr (.first false false true) k0''`: (x4).
- `k0''.h = h'`.
- `osSpineDur k0.jd … k0.J`: kept.
- `Kb k0''`: O2.
- γk shot: unchanged.
- The tie: `blank = true ∗ γc shot at srvOpenKey k0''`.
- The WAL row: `walNoSaveF1 h' true` (`walNoSaveR_createEnd`). The data row: at `true` (t).
- The other rows' `h`: from `h` to `h'` (`srvWalKeep`, `dataKeepF` read `toWalA` only; to check in the Lean).

#### The error posts

`R ∗ ⌜err ≠ nil⌝ ∗ ∃ ph, srvKeepPh γph ½ ph`. `R` is the frame, and the phase half is code's. Nothing else is
required. The row may stay lent: the crash law reads the lent arm (`walNoSaveR_F`, `memberFirst_walCrash`), so error
returns need no unlend. Code's γw, γl and γs halves are dropped.

#### (x3) as a premise, for comparison (not proposed)

No existing caller instantiates `bootstrapContractK`'s premise:
- `MemberCrashBoot.lean:416` builds `bootPremiseDistK_of_firstK` from the law.
- `hNSF` (`MemberCrashBoot.lean:508`) is a hypothesis; `NewServer.arm.law` at `(.gen, .fresh)` is unwritten.

Its discharge there would come from `srvMemberDir`'s `⌜kr = srvKeyF … γd ∧ γ.snapLoc id = some γd⌝`
(`MemberDir.lean:165-166`) at `kp`: `hkr kp rfl` makes `srvKeyF` give `kp.γ` and `kp.γd`.

The row tie (x3r) needs no caller: its truth is set once, at alloc, from dist's own key. That is why (x′) takes it.

**Reach** (`logs/h7/n4b/walk14.log`, 202 roots): `srvKeepAt`, `SrvKN`, `srvKeyF`, `srvKPayEq`, `bootstrapContractK` and
`srvMemberDir` are reached by `etcdBootCOff_holds` (theorem A), `clusterStartDCC` and `bootstrap.firstK.law` only. No
axiom, no TopLevelRobustness spec. `wal.Discard.spec` reaches none.

## 3. Missing lemmas (statements in outline)

Defs tier unless marked.

1. `walLentF` and `walNoSaveR'` (the row with F1's arm), in `E/WalRowLend.lean`, and the matching edit of
   `SrvKeep.lean:113-114`. **Slot-owner change.**
2. `memberFirst_walCrash_lent`, the crash law of the lent arm. Statement as `memberFirst_walCrash`
   (`WalNoSaveCrash.lean:53`), from `walLentF γl` (the row's half) instead of `walNoSaveF`. Same conclusion. Proof: open
   the cinv, apply the keep-lemmas, close. Then thread it through `srvKeepInv_crash`'s consumers
   (`memberWalArea_left :325`, `walRowLeft :266`). Estimate 300-500 lines.
3. `walRow_lend` (open the slot at `notCrashed`, needs `£`):
   `srvKeepInv … -∗ srvKeepPh γph ½ (.first e false d) -∗ notCrashed ={⊤}=∗ ∃ γl, cinv_own γl ½ ∗ walLentInv γl ∗ notCrashed ∗ srvKeepPh …`
   It also gives `walLentInv`'s content to code's plain AU through the cinv.
4. `walLentF_cancel`: the slot open at a crash-aware commit, with code's `cinv_own γl ½`. It gives back
   `∃ i o, walDirIsI dir i o ∗ walCleanI…` for the AU and closes the row at the AU's post. There are two instances:
   - Discard's AU₂ (row back to `walNoSaveF0` at `walAbsentI`);
   - Create's end (row to `walNoSaveF1`, Q-D 1).
5. `walLentF_cancel_any`, for error returns: the same, closing the row at whatever the cinv holds (`walNoSaveF0` at
   `blank = false`, arm 3).
   **F1 under encoding (b), statements only (n4b, 2026-12-08; to write once ruling (l) comes; items 1-5 above are
   the cinv version):**
   - Defs: `walLentN := nroot .@ "srvKeep" .@ "walLent"` (disjoint from `srvKeepN`);
     `walLentI h γl := (∃ i o, walDirIsI h.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ walCleanI h.dir i))
     ∨ dghostVar γl (own 1) ()`; `walLentF h γl := dghostVar γl (own ½) () ∗ inv walLentN (walLentI h γl)`;
     `walNoSaveR h blank e := dirDurable h.r ∗ if e && blank then walNoSaveF1 h blank else (walNoSaveF0 h blank ∨ ∃ γl,
     walLentF h γl)`. No new camera: `dghostVar` on `Unit`, `inv` only.
   - (2) `memberFirst_walCrash_lent`: `walLentF h γl ={⊤ ∖ ↑srvKeepN}=∗ <walNoSaveF0's crash content at blank = false>`,
     the same conclusion as `memberFirst_walCrash` (`WalNoSaveCrash.lean:53`); proof: open `inv walLentN`; the right arm
     is excluded by the row's `½` (`own 1` with `own ½` is invalid), so the left arm gives `walNoSaveF0`'s content at
     arm 3. It needs the crash to be allowed to open `walLentN`: check that `srvKeepInv_crash`'s mask contains it.
   - (3) `walRow_lend`: `walNoSaveF0 h blank ={E}=∗ ∃ γl, walLentF h γl ∗ dghostVar γl (own ½) ()` (allocate
     `dghostVar γl (own 1) ()`, split, put the WAL disk content in the invariant's left arm): the row keeps `walLentF`,
     code keeps the other `½` as its key. No `notCrashed` needed (a ghost allocation and an `inv` allocation).
   - (3') `walLent_acc`: code's `dghostVar γl (own ½) ()` and `walLentF`'s `inv` give, at a plain AU (mask ⊇ `↑walLentN`),
     `∃ i o, walDirIsI h.dir i o ∗ …` with its closing wand (`inv_acc`; the key shows the left arm holds while the
     token is out).
   - (4) `walLentF_cancel`: inside a slot open, the row's `walLentF h γl` and code's `½` give back the left arm's
     content (open `inv`, swap in `dghostVar γl (own 1) ()`, joined from both halves, close): then the row is closed
     at `walNoSaveF0` (Discard's AU₂, at `walAbsentI`) or `walNoSaveF1` (Create's end, Q-D 1).
   - (5) `walLentF_cancel_any`: the same at an error return, the row closed at `walNoSaveF0 h false` (arm 3), whatever
     the content is.
6. (F2) `wal.Discard.spec` AU₁ revised: `walCleanI dir ic ∗ AU₁ … COMM walCleanI dir (ic+1) -∗ Q₁`, and its proof's
   commit through `walTornAuth_mint`. WAL package (`Proof/.../storage/wal/Discard*.lean`), proof tier, 100-200 lines,
   plus the `interface/` diff.
7. `srvKeepFirst_blankOff` (F3): inside the slot at `.first false false false`, the row's `blank := false` at `dbDurOk`'s first disjunct, with
   `dataKeepF`/`dbKeepF` at `blank := false`. Needs `dbKeepF`'s `blank` monotonicity in the false direction, true by
   `dbGoodI` (`DbKeep.lean:41`), because `blank = false` admits only more shapes only when `db` is absent. (`blank` is the row's existential, not the phase: §4 R2.)
   **Design (b), done (n4b, 2026-12-08; `Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvKeepDbOff.lean`, defs tier, no row text change):** pin by agreement,
   redone at each slot open. `dataKeepF_agree` (code's halves of `jd`'s and `jm`'s `DirCl` claims naming `member`,
   `snap` as `jm`, `js` in the all-kept view, code's half of `js`'s claim, `(dd, jd) ∈ h.R` with `RootsOk h.R`: the
   row's `jd`, `ms = some (jm, cm, some (js, hsc))`; through `osNames_overlap`, TODO: move beside `NamesCoh`).
   Step 7 in two lemmas, both at the row's `h` instances (the composition converts code's halves by `theFs_eq`):
   - `dataKeepF_dbRemoved`: the row at `blank = true` (case (B)) gives its `½` of `js`'s claim for N3's AU and takes
     back the outcome's claim `rmOutH js i hsc o` (`rmFileOutN_claim`), keeping `dataLeftH`, `dbDurOk` (second
     disjunct above `n`) and the `db` state's tie. The state is **not** reset here, as first planned: a crash dropping
     the unlink still finds the file, which the tie needs the state for.
   - `dataKeepF_blankOff`: after the `Fsync`, given code's `½` at `hsc` with `hsc.cur !! db = none` and `hsc.next ≤ n'`
     (`osCommitLb n'`, N3's post): bound `max n n'`, `dbDurOk`'s first disjunct, the `db` state a fresh `none`
     (`dbKeepF_blankOff`), `blank := false`. With `walNoSaveR_blankOff` (`walNoSaveF0`'s third arm) for the WAL row.
8. `srvKeepFirst_createEnd` (Q-D 1): the combined update of step 12's end AU. It goes from
   `walLentF γl ∗ cinv_own γl ½ ∗ dghostVar γc (own 1) none ∗ srvKeepPh ½ (.first false false true) ∗ (O2)` to
   `walNoSaveF1 h' ∗ dghostVar γc discard (some (srvOpenKey k')) ∗ srvKeepPh ½ (.first false false true)`. It is the
   crash-aware AU's commit. 150-250 lines.
9. `walAreaFreshAK_of_left`: `walAreaFreshK` (`KeepSlotRows.lean:43`) pieces plus `walLentInv` give `walAreaFreshAK`
   (`specSrv`'s pre), with `callKey R dir = callKey R r`. 80-150 lines.
10. DirCl split/merge glue: `osNames_splitAt`/`osNames_mergeAt` per directory, packaged as
    `dataHalves_split`/`dataHalves_merge` producing T3's `dataHalfK` at the end. 100-200 lines (h7-specs N2 rev. 8
    lemmas (a)-(c), if not landed yet).
11. **N7** `bootstrappedCluster.Finalize.specM (tg)` and `bootNewPostInM tg`: re-index the proof. 60-120 lines.
12. The T4 rev. 2 text in `FirstContractK.lean` (`token γt`, (O4) `srvOpenLeftLaw`, `γt = kp.γo`). Spec edit, ~30 lines.

## 4. Risks and open points

- **R1 (high): F1 is a change to the keep slot's row.** It is owned by etcd-grove-03 and decided texts reference it
  (T4 rev. 2, G7 (A)). Every consumer of `walNoSaveR` must accept the new arm: `memberFirst_walCrash`,
  `srvKeepFirst_lendN` (`SrvKeepFlip.lean:44`, which reads `walNoSaveF1` at `e ∧ blank`; it is unaffected if the lend
  is cancelled by then), and the alloc. Do not start the composition before F1 and F2 are decided.
- **R2/R3 (settled by reading `SrvKeep.lean:357, 424-445`):** the phase is `.first node snap be`; `e` is `be`, and
  `blank` is *not* in the phase: it is existential inside the row (`∃ h blank, … walNoSaveR h blank e ∗ dataKeepF h dd
  blank e ∗ …`). So the phases are: start `.first false false false`, after the e flip (step 10) `.first false false
  true` (= the post's, and `srvKeepFirst_lendN`'s pre), unchanged by `Create`'s end (only the row's `blank` and `γc`
  move). In the table read "phase `.first true …`" as `.first false false true`. `blank` is free while `e = false` (the
  `if e` tie is `True`), so (B) starts at `blank = true` and F3 is a row-internal re-choice; at the e flip the tie needs
  `blank = false ∗ γc own 1`, which F3 has already arranged — F3 is therefore *required* before step 10 anyway.
- **R4: the error post after the e flip.** The row holds `dbOpenF` and the backend is at tag `t`. `Close` in crash mode
  at `t` (h7-n4-specs) must return the row to a state the error post's `∃ph` and theorem A's restart accept.
- **R5: `FsNoErrAll` binder (§0.2).** It is cheap, but it is a new premise on the spec theorem A consumes, so it needs a
  ledger line. Dist has it (`etcdFsExts_sat`).
- **R6: open Link hypotheses.** `h_wal_Create_Srv` (N6 layer 2), `h_etcdserver_bootstrapSnapshot` (N2) and N3 may stay
  open (coordinator Q-L). `wp_bootstrapFirstK` is then conditional, like `wp_bootstrap` (`Link.lean:4525`). The dist
  lemma inherits them as hypotheses until they close.
- **R7: proof size.** The plain `bootstrap` proof is 339 lines. The crash-mode one adds slot opens at 5 points, two
  lends and the flips, and its error arms multiply by the phase reached. Split the proof into helper triples per segment
  (steps 1-4, 5-9, 10-11, 12-15) as defs-tier lemmas over the callees' specs, so `lean-check --split` keeps edits cheap.

## 5. Modules and tiers

| module | tier | content | est. lines |
|---|---|---|---|
| `Spec/.../etcdserver/bootstrapFirstK.lean` | spec | `bootstrap.specFirstK` | 60 |
| `Proof/.../etcdserver/FirstContractK.lean` (edit) | defs | T4 rev. 2 additions | +30 |
| `Proof/.../etcdserver/E/WalRowLend.lean` | defs | `walLentF`, lemmas 3-5, 8 | 400-600 |
| `Proof/.../etcdserver/SrvKeep.lean` (edit, slot owner) | defs | F1 arm in `walNoSaveR` | +20 |
| `Proof/.../etcdserver/WalNoSaveCrash.lean` (edit) | defs | lemma 2 | 300-500 |
| `Proof/.../etcdserver/E/SrvKeepFlipE.lean` | defs | e flip (h7-n4-specs) + lemma 7 | ~400 |
| `Proof/.../etcdserver/E/BootFirstKParts.lean` | defs | lemmas 9, 10; segment helpers (R7) | 400-700 |
| `Proof/.../storage/wal/Discard*.lean` + spec | proof/spec | F2 | 100-200 |
| `Spec/.../bootstrappedCluster__Finalize.lean` + proof | spec/proof | N7 | 60-120 |
| `Proof/.../etcdserver/E/bootstrapFirstK.lean` | proof | `bootstrap.wp_proofFirstK` | 1000-1500 |
| `etc/link-lean-first-server.txt` + `Link.lean` (generated) | linking | `etcdserver_bootstrap+FirstK: etcdserver_bootstrapSnapshot wal_Create+Srv bootstrappedCluster_Finalize+M …` (next to `+CrashContract`, ~:1265; `bootstrapSnapshot` is one spec generalized in place, no `+Lent` variant: corrected 2026-12-09; it stays the open hypothesis `?`, R6), regenerate with `etc/gen-link.py --server` | 5 + generated |
| `Proof/.../examples/etcd/dist/BootFirstKLinked.lean` | linking | `bootstrap_firstK_law_holds : bootstrap.firstK.law` from `wp_bootstrapFirstK` + `bootNetOk` from `bootRTOk` (`raftHttpNet_membersOk` + `urlHostOk`) + `FsNoErrAll`; fed into `bootPremiseDistK_of_firstK` (`BootFirstK.lean:100`) and to the `hBK` hypotheses (`ClusterStartCC.lean:146-148`, `MemberCrashBoot.lean:200-205`, `EtcdBootCOff.lean:106-122`) | 100-200 |

Total: about 3-4.5k lines, including the slot and WAL changes. The composition alone is about 1.5-2k.

Order:
1. Ledger entries (F1, F2, F3, §0.2) and sign-off from etcd-grove-03 and the coordinator.
2. T4 text, then N7, then F2.
3. F1 with lemma 2.
4. The flips (e, blank, createEnd).
5. The segment helpers.
6. The composition, the Link, the dist lemma.
7. `etc/tier-check.py --check`, `etc/api-check.py` (raft API untouched), `etc/gen-interface.py` for the changed specs.

Note that no module passes `wp_bootstrapCrashContract` into dist yet either. The `hCrashC` analogue is the same
missing linking step, and `BootFirstKLinked.lean` can host both.
