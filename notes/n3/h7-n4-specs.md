# hNS H7 N4: the crash-mode first open of the backend, spec texts (step 1, survey; no Lean edited)

H7 helper n4, 2026-12-08. Branch `nomode-n3-h7-n4/2026-12-08` (worktree `/shared/etcd-grove-wt/nomode-n3-h7-n4`).
Plan: `/shared/tmp/zeldovich-coordinator/nomode-n3/hns/h7-plan.md` §1 row 8, §3 N4. **Every text here is proposed and
awaiting OK.** Go = `.lake/go-src/etcd.proph/server/etcdserver/` (`bootstrap.go:102`, `:308-358`).

Abbreviations: `B/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`, `S/` = `Proof/go_etcd_io/etcd/server/v3/storage/`,
`E/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`, `SE/` = `Spec/go_etcd_io/etcd/server/v3/etcdserver/`,
`C/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`.

## 0. Summary

The plan's N4 ("`newFileM` generalized so the name may be absent, `i0` chosen at bbolt's commit; the `e` flip as an
AU at the open's commit") does not go through as written. Six findings. F-N4-1 to F-N4-3 and F-N4-5 force text
changes outside N4's three functions.

- **F-N4-1 (the claim split; blocking).** bbolt's crash-mode `Open` (`Spec/go_etcd_io/bbolt/Open.lean`, holder
  `.inv qo r Q`) can create the file only if the caller keeps a share of the name's claim **outside** the update.
  That is `osCrSplit h b (some q) r`, and `osCrSplit … none` needs `h.cur !! b = some (.file _)`: the `EINTR` retry,
  `Spec/os/OpenFileS.lean:73-78`. The share is keyed `(j, .only [b])` (`osCrOwn`).
  - Code holds half of the snapshot directory's claim, keyed `(js, .except [])` (`dataAreaLeftK`'s `memberLeftK`,
    `BootLeftS.lean:140`). The slot holds the other half (`dataSubRow false`).
  - The key `(js, .only [db])` exists only after a split of the **whole** claim (`osNames_split`). In T2/T3 that split
    is at the `e` flip, which comes after the open.
  - So no caller of `Open` at the `db` name can present `osCrOwn js b h (some q)` while the slot is at `e = false`.
- **F-N4-2 (the flip cannot be at bbolt's commit; blocking).** Law (O1) (`srvOpenKbLaw`, `FirstContractK.lean:98`)
  builds `Kb k` from two things that do not exist at bbolt's commit:
  - `cmtInvKc γB … k.i0 …`, which `New`'s batch-lock step allocates after `bolt.Open` returns (`cmt_alloc_crash`,
    `NewAlloc.lean:554`, from the handoff `recInv`);
  - `srvDbName k`, whose crash promise is `durNamed k.i0`. At an absent name the commit is `os.OpenFile`'s create
    (`Open.spec`, B7), and the create's entry is committed only by `Open`'s later `fdatasync` (`openDur`). Between the
    two, a crash may drop `db`: `pendNamed`, not `durNamed` (`FileDur.lean:232-235`).

  So the `e` flip is a ghost step **after** `OpenBackend` returns. At bbolt's commit the `db` row moves to an "opened"
  form: the record's handoff `bkRecAt`, as B4-R's `bkOpenRow` (`InvCrashImage.lean:530`), with `e` still `false`.
  That form is a new arm of the slot's `dataDbRow false`, which the slot owners decide (§4, T4).
- **F-N4-3 (the mode's inode is the open's).** `BMode.crash i0 …` fixes the inode before the call. `newPostKM … t`,
  `cmtInvKc … i0` and `kbIcM` read it. At a create the inode is the outcome of `os.OpenFile`. The fix keeps one spec
  per function: a mode without the inode (`BModeF`) and the inode existential in the posts (`∃ i0`, `md.at i0`). It
  is generalized in place through `newFileM`, `newOutM`, `openPre`, `openOutM`, `backend.newBackend.spec`,
  `backend.New.spec` and `storage.OpenBackend.spec`. `bootstrapContractK` already quantifies its certificate law
  over the inode (`□ ∀ i0, bootIcLaw … (srvFirstMd … i0)`); `srvFirstMd … i0 = (BModeF.crash …).at i0` holds by `rfl`.
- **F-N4-4 (the row's file versus `Open`'s input).** The crash-mode `Open` takes the file as `openFileC h b D`
  (`fileHoldsMDurCI`: settled, or `fileInitC`).
  - The `db` row holds the file in the crash-aware CState form (`dbKeepF`: `invResS`/`thrResS` of `durSt m bs` from
    `dbKeepF_alloc`). No lemma turns that back into `osMeta ∗ osBytes`. One is needed: `dbKeepF_take`, the inverse
    of `csStartRes_split` at an idle `durSt`.
  - `dbGoodI`/`dbLeft`'s first arm (`blank = false ∧ initLeft bs`, `DbKeep.lean:42`, `BootLeft.lean:73`) is not
    `fileHoldsMDurCI`. In theorem A nothing produces it: every open is crash-mode, and its crash leaves `fileInitC`.
    But the row admits it, so N4 must either refute it or have `Open` accept it. Options in §5.
- **F-N4-5 (`token γt`).** (O1) consumes `token γt` for the open's crashed side. `bootstrapContractK`'s pre has no
  `token γt`, and the contract binds `γt` (the inner `□ ∀ … γt …`), so the proof cannot allocate it. Either the pre
  gains `token γt` (its caller, `hNSF`/dist, allocates it), or `γt` becomes the contract's choice. This is an H3 text
  question; §6 gives both options.
- **F-N4-6 (the payload at the open).** `newFileM`'s update carries `KB D D` in its atomic pre.
  - The composition turns `Ki` into `KB D D` by (O3) before it builds the update. `D` is the leftover's data, read
    off the row (pure), and `bkPreImage D` holds.
  - The update owns `KB D D` and gets it back on abort (`osAUnc_coiter`).

  No text change.

Recommended route: **option A** for F-N4-1 (§3), T4 for F-N4-2 (§4), `BModeF` for F-N4-3 (§1), §5's option (iv)
for F-N4-4 and (a) for F-N4-5.
- With option A the slot's keys do not change before the flip, and the flip still splits `(js, .except [])` at the
  whole claim (as T3 assumed).
- T4 adds one arm to `dataDbRow false` and one law (O4) to `bootstrapContractK`, discharged by dist as KeepB's crash
  law is now (`srvKBF_tie_dbLeft`).

## 1. `backend.New` and the layers under it: one spec each, generalized in place

### 1.1 Vocabulary: `BModeF` (new, `B/InvBackend.lean` beside `BMode`, `:2275`)
```lean
/-- (hNS H7, N4) **A backend open's mode before the file's inode is known**: `BMode` without the crash mode's inode,
which the open fixes (the file the name holds, or the one `os.OpenFile` creates). `at i0`: the mode at the inode. -/
inductive BModeF (hlc : HasLC) (GF : BundledGFunctors) where
  | plain : BModeF hlc GF
  | crash (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
      (gic gout : GName) (γt : GName) (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) :
      BModeF hlc GF

def BModeF.at : BModeF hlc GF → Fs.Ino → BMode hlc GF
  | .plain, _ => .plain
  | .crash KB IC Out gic gout γt h hK, i0 => .crash i0 KB IC Out gic gout γt h hK
```
`BMode` and everything stated over it (`newPostKM`, `kbIcM`, `cmtInvM`, `isStopChansM`, `bClosedM`, the frozen
`bootOkK`) are unchanged. `srvFirstMd` (`FirstContractK.lean:83`) becomes `(BModeF.crash KB IC Out gic gout γt rfl
hKB).at i0`, by `rfl` (a one-line lemma, `srvFirstMd_at`).

### 1.2 `newFileM` (`B/InvNew.lean:452`), in place
Before: the `newFileM` definition, `InvNew.lean:452-465`, quoted in full in the file. Its crash arm takes the whole
claim inside the update, `h.cur !! b = some (.file i0)`, `fileHoldsMDurCI i0 D`, `Qc : IProp GF`.

After (crash arm, option A of §3: the claim at any name set `N ∋ b`; `Qc` and the new `Qo` see the outcome):
```lean
def newFileM (path : GoString) (noFsync : Bool) (D : Data)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (P : BParams)
    (W Pk : BNames → IProp GF) : BModeF HasLC.hasLC GF → IProp GF
  | .plain => fileHolds path D
  | .crash KB IC Out gic gout γt _ _ => iprop(⌜noFsync = false⌝ ∗
      onFs iprop(∃ (j : Fs.Ino) (b : GoString) (N : Fs.NameSet) (h : Fs.NamesH) (qo : Option Qp) (r : Qp),
        ⌜N.Mem b ∧ osCrSplit h b qo r ∧ ∀ J, h.cur !! b ≠ some (.dir J)⌝ ∗
        nameDirF path j b ∗ osCrOwn j N b h qo ∗
        -- the caller's update: its share `r` of the claim and the file as a crash leaves it (`openFileC`: at an absent
        -- name nothing, `D = ∅`), with the payload; committed (first use of the file, or the create) with the record's
        -- handoff at the inode the outcome names
        Fs.osAUnc iprop(Fs.osNames j N (DFrac.own r) h ∗ bbolt.openFileC h b D ∗ KB D D)
          (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno b h x.1 x.2⌝ ∗
            bkRecAt x.2 D KB IC Out gic gout γt P W Pk ∗ crOut j N b h (DFrac.own r) x.1))
          Qc ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑Fs.osN) \ ↑Fs.osShN) ∗
        -- after the open: the caller's part of the claim as the outcome left it, and the create committed, to `Qo`
        (∀ x, Qc x -∗ osCrOutO j N b h qo x.1 -∗
          (match x.1 with | some (y, _, _) => Fs.osCommitted y | none => emp) -∗ Qo x)) ∗
      kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out)
```
- At `qo = none, r = 1, N = .only [b]` and a named file, this is today's crash arm. `crIno` pins the outcome's inode
  to the name's, the outcome is `none`, and `Qo := fun _ => Qc_old`.
- The plain arm ignores `Qc` and `Qo`.

### 1.3 `newOutM` (`B/InvNew.lean:472`) and `storage.openOutM` (`S/InvOpen.lean:167`), in place
After (both alike; the inode is a parameter):
```lean
def newOutM (path : GoString) (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (i0 : Fs.Ino) : BModeF HasLC.hasLC GF → IProp GF
  | .plain => iprop(bPath γ.db path ∗ (⌜noFsync = false⌝ -∗ dbOpts γ.db))
  | .crash KB IC Out gic gout γt _ _ => iprop(cmtInvKc γ P (W γ) (Pk γ) i0 KB IC Out gic gout γt ∗
      (∃ oc, Qo (oc, i0)) ∗ onFs iprop(∃ (j : Fs.Ino) (b : GoString), nameDirF path j b))
```

### 1.4 `backend.New.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/backend/New.lean:36`), in place
Changed lines only (the rest verbatim):
```lean
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
  {{ …
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      …
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗ kbIcM P W Pk (md.at i0) γ) ∗
      threadTok }}
    (App (Val (@! New)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino),
        ⌜r = #(interface.mkOk (go.GoType.PointerType backend.ty) #b)⌝ ∗ newPostKM γ P W Pk K b D (md.at i0).tagOf ∗
          hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
          newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}
```
- `backend.newBackend.spec` (`Spec/.../backend/newBackend.lean:48`) and `storage.OpenBackend.spec`
  (`Spec/.../storage/OpenBackend.lean:71`) change the same way. `openPre`'s fresh-names update becomes `∀ i0 γ, … kbIcM
  … (md.at i0) γ`. `storage/newBackend.lean`, `OpenSnapshotBackend.lean` and `RecoverSnapshotBackend.lean` change
  likewise where they pass a mode.
- **Proof** (`B/newBackend.lean`):
  - `wp_core` (`:165`) takes `md : BModeF`. Its `hOpen` post gives `∃ i0, tagIno γ (md.at i0).tagOf`, and the
    fresh-names step is instantiated after `Open` returns at the inode it reports.
  - `kvGlue_OpenC` (`:435`) is generalized from `.inv none 1` at a named file to `.inv qo r` at `(j, N)`.
  - The commit branch's `oc = some _` case (today refuted from `hcur`) becomes the create.
  - After `Open`, the closing wand is applied to `openOut`'s `osCrOutO` and `openDur`.

### 1.5 Callers to move (each in the same change; one canonical spec)
- Plain (`md := .plain`, `Qc Qo := fun _ => True`; the post's `∃ i0` dropped): `B/NewPlain.lean`,
  `S/OpenBackendPlain.lean`, `S/OpenSnapshotBackendPlain.lean`, `S/RecoverSnapshotBackendPlain.lean`,
  `examples/mvccfull/runner__openBackend` (spec and proof), `B/AuthSplitDraft.lean`, `E/bootstrapBackend.lean`'s
  plain arms.
- Crash, at a named file (`.inv none 1`, `N := .only [b]`, `i0` pinned through `Qc`): `E/bootstrapBackend.lean`'s
  `wp_proofRestartAtM`, `SE/bootstrapBackendRestartAt.lean` (`specRestartAtM`'s `md0`/`bmJ` and its `bkRecParts`
  continuation become `BModeF` with `.at`), `E/CrashContractK.lean`, `C/RecPreK.lean`, `C/KBStep.lean`,
  `E/InvCrashImage.lean`, `S/OpenSnapshotBackend.lean`, `S/RecoverSnapshotBackend.lean`.
- `Link.lean`s (backend, storage, server): regenerated (`etc/gen-link.py`, `--server`). Interfaces: regenerated.

## 2. `bootstrapBackend`'s first start in any mode: `bootstrapBackend.spec`'s `haveWAL = false` arm, in place

There is no new spec name. The first-start arm (`SE/bootstrapBackend.lean:139-140` pre, `:157-163` post) takes the
backend file in a mode, as `specRestartAtM` takes the restart's. The restart arm is untouched.
`bootstrapBackend.spec_fresh` keeps its statement and is derived at `.plain` (`Fx := fileFree`, `D0 := ∅`, `xb :=
False`); it gains one hypothesis, `bootstrapBackend.existFree.law`, which the server Link already has
(`bootstrapBackendExistFree`).

New binders, used by the first-start arm only:
```lean
    -- (hNS H7, N4) the first start's file input, mode, leftover data and frames, and the name's being a file
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  …
  -- `fileutil.Exist(cfg.BackendPath())` on the file input (`specRestartAtM`'s `hEx`, and `xb` when true)
  (haveWAL = false → {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }}) →
```
Pre, arm `false, none`. Before: `iprop(backend.fileFree (config.backendPathOf cfg.DataDir'))`. After:
```lean
      | false, none => iprop(⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
          (Fx -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
            newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
          □ (∀ i0 : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) (mf.at i0)))
```
Post, arm `false, none`. Before: `⌜err = nil⌝ ∗ ∃ bk γA cil d D, … bootBackendRows … ∗ bootBackendNew … ∗ wbTok`.
After:
```lean
      | false, none => iprop(
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D ∧ (bk.beExist' = false → D0 = ∅)⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync' Qo0 i0 mf) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) ∗ backend.wbTok d.γB)
```
- `bootBackendRows` (`E/BootParts.lean:465`) gains the path row as a defaulted parameter, `(Hp : IProp GF :=
  backend.bPath d.γB.db (config.backendPathOf cfg.DataDir'))`, in place of its `"Hpath"` row. Every current use is
  unchanged in text. This is `bootBackendRowsRX`'s pattern.
- At `.plain` the post is today's: `openOutM … .plain` is `bPath ∗ (dbOpts …)`, from which `dbOpts` is dropped.
- **Why it is true of Go** (`bootstrap.go:308-358`, `haveWAL = false`):
  - `Exist` answers by the name (`hEx`).
  - `OpenBackend` opens or creates `db` in the mode. `CreateMetaBucket` is one session; over `bkPreImage D0` it
    leaves `Meta` empty and the rest empty (`bootBackendData`).
  - There is no defragmentation (`bootCfgOk`) and no `recoverSnapshot`.
  - When `beExist`: `Size`, `SizeInUse`, the log line, and `schema.Validate`. Validate on an empty `Meta` returns
    `nil` (`unsafeValidate` logs a warning when the version cannot be detected). The error arm `⌜err ≠ nil ∧ xb⌝`
    is there because Validate's spec is the PROPOSED one the restart arm uses. If Validate's spec gives `nil` on
    `bkPreImage`, the arm is dropped.
  - On that error the deferred `be.Close()` runs (`backend.backend.Close.spec`, already mode-generic).
- **How H7 instantiates it** (N4's "`specFirstK`", which is only this instance, in the composition):
  - `mf := BModeF.crash KB IC Out gic gout γt rfl hKB`, `D0` the leftover's data (F-N4-6), `xb := ∃ i, hs.cur !! db
    = some (.file i)`.
  - `Fx` holds code's half of `(js, .except [])`, the path to `member/snap` (from N2's posts), `osLogLb`, and the
    update.
  - The update: opening the slot at `.first false false false` (`srvKeepInv_acc`, with `notCrashed` of the wp's
    generation, T1) lends the slot's half of `(js, .except [])` (`r = ½`, `qo = some ½`, `N = .except []`) and the
    row's file (`dbKeepF_take`, §5). At the commit it puts back the claim at the new history and the "opened" `db`
    row (T4) with `bkRecAt i0 …`.
  - `Qc0`/`Qo0` carry the outcome (the create's index, so that `Qo0` holds `osCommitted y`) to the flip (§4.2).
- **Proof**: the first-start part of `bootstrapBackend.wp_proof` (`E/bootstrapBackend.lean:1440-1727`) generalized
  to the mode, plus the `beExist` branch (`Size`, `SizeInUse`, `Validate`, the deferred `Close`), reusing
  `wp_proofRestartAtM`'s mode lemmas (`openOutM_*`, `bootIcLaw_fresh`, `isStopChansM_tagIno`).

## 3. F-N4-1's resolution: the name's claim at a name set (option A), or a split before the open (option B)

**Option A (recommended).** Generalize `os.OpenFile.specCreateS`/`specCreateSnc` (`Spec/os/OpenFileS.lean:84,107`)
and `bbolt.Open.spec`'s holder `inv` (`Spec/go_etcd_io/bbolt/ApiOpen.lean`: `openHold`, `openOut`) from the claim
`(j, .only [b])` to a claim `(j, N)` with `N.Mem b`, as `os.Remove.specFileSncN` already is (`Spec/os/RemoveN.lean`):
```lean
-- Spec/os/OpenFileS.lean, in place: `crOut`, `osCrOwn`, `osCrOutO` take the name set `N`
def crOut (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) (dq : DFrac) : Option (Nat × Nat × Ino) → IProp GF
  | none => osNames j N dq h
  | some (x, s, i) => iprop(⌜h.cur !! b = none ∧ h.next ≤ s⌝ ∗ osLogged x (crEnt j b i s) ∗
      osNames j N dq (h.log x (crEnt j b i s) (<[b := .file i]> h.cur)))
abbrev osCrOwn (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) : Option Qp → IProp GF
  | none => osLogLb h.next
  | some q => osNames j N (DFrac.own q) h
abbrev osCrOutO (j : Ino) (N : NameSet) (b : GoString) (h : NamesH) : Option Qp → Option (Nat × Nat × Ino) → IProp GF
  | some q, o => crOut j N b h (DFrac.own q) o
  | none, none => iprop(emp)
  | none, some _ => iprop(False)
-- `os.OpenFile.specCreateS`/`Snc`: binder `(N : NameSet)`, premise `N.Mem b`, every `.only [b]` → `N`
-- `bbolt.openHold`/`openOut`/`Open.spec`: binder `(N : NameSet)`, `openPrem`'s `.inv` adds `N.Mem b`, every `.only [b]` → `N`
```
- Why it is true: the model's create step changes only the entry `b` and the log. The claim on any name set holding
  `b` covers it (`NamesCoh`). `os.Remove.specFileSncN`'s proof is the precedent for the generalization.
- Proofs to adapt:
  - `Proof/os/OpenFileS.lean` (905 lines; the create and open steps at `N`).
  - `Proof/go_etcd_io/bbolt/Open.lean` and `Open/CommitInit.lean` (the claim is threaded, not inspected).
  - The callers, at `N := .only [b]`: the WAL's `Create.lean`, `CreateSeg.lean`, `createNewWALFile`; `fileutil`'s
    `LockFile`/`LockDefs`; `osfs/walfs` `SegLog*`, `DirSwap`; `osfs/bboltfs/Open`; `bbolt/etcdapi`'s `server__snapshot`,
    `server__defrag`, `SrvLaws`, `SrvInv`, `Server`; `S/syncDir`; `B/newBackend.lean`.
  - Links (bbolt, WAL) regenerated.
- Callers that use `OpenFileExclS`/`OpenFileTruncS` (`specExcl`/`specTrunc`) are untouched; they have their own
  outcome forms.

**Option B (not recommended).** Split `(js, .except [])` into `(js, .except [db])` and `(js, .only [db])` before the
open, at a ghost step that joins code's and the slot's halves. The slot's `dataSubRow false`/`dataDbRow false` then need
a split arm: a second history `hb` for `db`, `dataHs` with three or four histories, `dataLeftH`/`DataLeftCrash`
reading `db` from `hb`, and Q-D's `dbDurOk` over `hb`. N2, N3 and Q-D's texts mention `(js, .except [])` and move with
it. Larger and wider than A, and it changes the approved N3/Q-D texts.

## 4. T4: the slot's `db` row between bbolt's commit and the `e` flip (slot owners: etcd-grove-03; coordinator-E)

### 4.1 `dataDbRow false` gains an "opened" arm (`E/SrvKeep.lean:197`)
Before:
```lean
  | false, some (_, _, some (js, hs)) => dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank
```
After:
```lean
  | false, some (_, _, some (js, hs)) =>
      iprop(dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank ∨ dbOpenF js hs n)
```
with (new, `E/DbKeep.lean`):
```lean
/-- (hNS H7, N4, T4) **The `db` row after the crash-mode open's commit point, before the backend's move**: in the file's
place the record's handoff `bkRecAt` (persistent; a crash finds bbolt's crash record or the commit invariant it moved
to, `bkRecAt_crash`) over the inode `i0` that the claim's history names `db` or, before the create's commit, nothing
(`dbTieO`), at a pre-image's data with the payload `KB`; the token of the record's crashed side and two later credits
for the crash handler (`bkOpenRow`'s); and the payload's leftover law (O4) from the caller. -/
def dbOpenF (js : Ino) (hs : NamesH) (n : Nat) : IProp GF :=
  iprop(∃ (i0 : Ino) (D : Data) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
      (P : BParams) (W Pk : BNames → IProp GF),
    ⌜(∃ c, theFs GF = some c) ∧ bkImage.bkPreImage D ∧
      ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
        pendNamed i0 (hs.valAfter js K go!"db")⌝ ∗
    bkRecAt i0 D KB IC Out gic gout γt P W Pk ∗ token γt ∗ £ 1 ∗ £ 1 ∗ dbLeftLaw KB)
```
- `dbLeftLaw KB` is (O4)'s statement, kept in the row so that the slot's crash case is generic in the payload:
  ```lean
  def dbLeftLaw (KB : Data → Data → IProp GF) : IProp GF :=
    iprop(□ ∀ (L' : GooseLocalGS GF) (i : Ino) (Dl Dn : Data) (blank : Bool),
      KB Dl Dn -∗ bbolt.fileHoldsMDurCI (hG := ⟨G, L'⟩) i Dn -∗ dbLeft (hG := ⟨G, L'⟩) i blank)
  ```
  dist discharges it at `srvKBF` while `γc` is pending, as `srvKBF_tie_dbLeft` (`C/MemberBackendF0I.lean:47`) does
  for KeepB.
- **Crash case**:
  - `bkRecAt_crash` with the row's `token γt` and its two credits gives the file `fileHoldsMDurCI i0 Dn` (or `Close`'s
    durable file) with `KB Dl Dn`.
  - `dbLeftLaw` turns that into `dbLeft i0 blank`.
  - If the crash drops the uncommitted create, the name is absent, which `dataLeftP` allows at either `blank`.
  - This is one new case in `DataLeftCrash.lean` and in dist's first-start crash law (`C/MemberFirstFT.lean`).
- **Q-D's `dbDurOk`** stays with the `dbKeepF` arm only: N3 and N8, its only users, run before the open.
- **Where the two credits come from**: as in B4-R's `.restart false o` (`£ 1 ∗ £ 1` while closed). Either the
  `.first … false` row carries them from allocation (`srvKeepFirst_alloc` and `MemberSlotAlloc` give them), or the
  composition passes them from its own budget at the commit. bbolt's commit step cannot make them.
  **Question for the owners.**

### 4.2 The `e` flip (a ghost lemma, defs tier, `E/SrvKeepFlipE.lean` new; the pattern of `SrvKeepFlip.lean`)
```lean
/-- (hNS H7, N4) **The backend's move** (`.first false false false` → `.first false false true`), after `OpenBackend`
returns: code's half of `(js, .except [])` joined with the slot's, split at `db`; the slot gets `.except [db]`'s half
(`dataSubRow true`) and `Kb k` by (O1) from the open's commit invariant, the token and a credit taken from the opened
row, and `srvDbName k` (half of `(js, .only [db])`, `durNamed k.i0` from the create's committed entry or the named
file's durability); `γc`'s pending token goes to the row's tie (`blank = false`); code gets the other halves
(`dataHalfK`'s `js` row, `bootOkK`'s crash `Hpath`). -/
theorem srvKeepFirst_flipE … :
    ⊢ srvKeepInv … (srvKeyF ρ γ γc γi a sd x) γph γt0 hG.goose_localGS -∗ srvKeepPh γph ½ (.first false false false) -∗
      srvOpenKbLaw Kb kp KB IC Out gic gout γt -∗ cmtInvKc γB P W Pk i0 KB IC Out gic gout γt -∗
      Fs.osNames js (.except []) ½ hs' -∗ (osCommitted y ∨ ⌜db named i0 durably⌝) -∗
      dghostVar kp.γc (DFrac.own 1) none -∗ notCrashed -∗
      |={⊤}=> notCrashed ∗ srvKeepPh γph ½ (.first false false true) ∗
        Fs.osNames js (.except [go!"db"]) ½ hs'' ∗ (∃ J, bPathQ γB.db (backendPathOf dd) srvRowShare J) ∗ …
```
The exact statement is written when T4 is settled. It fixes `k` (`srvKPayEq k kp`, `k.i0 = i0`, `k.γb = γB.db`,
`k.J = js`, `k.jd`), which N6's `γc` shot then records.

## 5. F-N4-4: the row's file to `Open`'s input

- **`dbKeepF_take`** (new lemma, `E/DbKeep.lean`): from the row at an idle state, both halves of its ghost variable,
  `thrResS` and `invResS`, the file's `osMeta ∗ osBytes` (`csStartRes_split`'s inverse at `durSt m bs`), with
  `dbStOk`'s candidate. Hence `openFileC hs db D` at `bkPreImage D`, or `fileInitC`. It needs the row's state to
  still be `durSt` from allocation: nothing writes `db` between `dbKeepF_alloc` and the open but N3's unlink, which
  removes the state.
  - Either the row records idleness (`s = none ∨ ∃ i m bs, s = some (i, durSt m bs)`, a conjunct beside `dbTie`;
    owners), or the lemma is proved over any well-formed state whose runs are durable (`CsWf`, idle).
  - Estimate 80-200 lines.
- **`dbLeft`'s `initLeft` arm.** Four options:
  - (i) Drop it from `dbLeft`. This moves the meaning of `bootstrap.wp_proof_dist` (its leftovers' pre), which is
    excluded.
  - (ii) Extend bbolt's crash-mode `openFileC` to `initLeft` bytes. The fork's `needsInit` re-initializes them
    (`ApiInitLeft.lean`). This is #88's text, and the crash record during the re-`init` must cover the mixed bytes:
    large, 300-800 lines in bbolt.
  - (iii) Refute it from `blank`. It is not refutable: `blank = false` is exactly when it is allowed.
  - **(iv) recommended**: the slot's row admits only crash-mode leftovers, a `dbGoodI` without the `initLeft` arm
    (`dbGoodIK`). The slot owners' change, if dist's allocation chain carries it:
    - the first generation's data directory is fresh;
    - every later allocation is from the previous slot's crash;
    - `dbKeepF_crash` already produces `dbLeft`, which accepts the narrower form by weakening.

    No axiom moves, since `dbLeft` is unchanged.

## 6. F-N4-5: `token γt`

- **(a) (recommended).** `bootstrapContractK`'s pre gains `token γt` beside `Ki`. Its caller (`hNSF`'s instance, H6)
  allocates `γt` with `token_alloc` before choosing the mode. The text change is one conjunct in
  `FirstContractK.lean`; `bootstrap.firstK.law` keeps its text.
- **(b)** `γt` moves out of the inner `∀` and is chosen by the proof (allocated): `∃ γt` in the post beside the
  commit invariant, with `srvFirstMd`, the certificate law and (O1) quantified over it. This changes more text.

## 7. Crash-mode `Close`

### 7.1 `bootstrappedBackend.Close.spec` (`SE/bootstrappedBackend__Close.lean:28`), in place at the tag
Before: `… ∗ backend.isStopChans γ P W Pk be ∗ backend.bOpen γ 1 }} … {{ RET #(); True }}`.
After:
```lean
abbrev bootstrappedBackend.Close.spec : Prop :=
  ∀ (s : Loc) (bk : bootstrappedBackend)
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (be : Loc) (t : Option Fs.Ino),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      s ↦□ bk ∗
      ⌜bk.be' = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
      backend.isBackend γ P W Pk be ∗ backend.isStopChansM γ P W Pk be t ∗ backend.bOpen γ 1 }}
    (App (Val (s @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
  {{ RET #(); True }}
```
- Why it is true: `backend.backend.Close.spec` is already mode-generic (`isStopChansM … t`, `bClosedM γ t D`), and
  its result is dropped as before (the error too). In crash mode the record stays in the commit invariant, where the
  slot's `Kb` (or the opened row, §4.1) finds it: `cmtBodyK`'s stopped and closed sides.
- At `t = none` it is today's statement (`isStopChans` is `isStopChansM … none`).
- Callers move with `t := none`: `E/bootstrap.lean`, `E/bootstrapRestartBranch.lean`, `E/bootstrappedStorage__Close.lean`.
  The proof (`E/bootstrappedBackend__Close.lean`, 53 lines) takes `t` through.
- H7's error returns after a successful `bootstrapBackend` (`bootstrap.go:124`, `:132`) call it at `t := some k.i0`.
  The one inside `bootstrapBackend` (Validate's deferred `be.Close()`) is `backend.backend.Close.spec` directly.

## 8. Axioms and frozen texts

- No axiom states `backend.New.spec`, `newBackend.spec`, `OpenBackend.spec`, `bootstrapBackend.spec`,
  `bootstrappedBackend.Close.spec`, `newFileM`, `newOutM`, `openOutM`, `os.OpenFile.specCreateS(nc)` or
  `bbolt.Open.spec`. All of them are proved (`wp_proof…`) or are Link hypotheses. `grep '^axiom'` over `Proof/`
  finds none that mentions them.
  - The four `bootstrap` axioms' specs (`SE/bootstrap{Dist,One,Unserved,Restart}.lean`) mention none of them.
  - `bootOkK` reaches `newPostKM`, `bootBackendNewM` and `bPathQ` only, all unchanged.
  - `bootBackendRows` gains a defaulted parameter, and no axiom states it at a non-default value.
  - To recheck on the VM after the change: `etc/tcb-report.py --check` (no `--update`) and the nomention scans
    (`etc/tcb-collections/h7-t3-bootOkK.txt`) for `bootBackendRows` and `dbLeft`.
- The frozen T3 texts are untouched: `bootOkK`, `bootOkRK`, `newPostKM`, `dataHalfK`.
  - `newPostKM` keeps type `BMode` (its callers pass `(md.at i0).tagOf`).
  - `dbLeft` is unchanged (§5 (iv)).
- What changes meaning, by owner:
  - T4 (`dataDbRow false`) and §5 (iv) (`dbGoodIK`): the slot's text (etcd-grove-03).
  - §6 (a): `bootstrapContractK` (H3/coordinator-E).
  - Option A: `os.OpenFile.specCreateS(nc)` and `bbolt.Open.spec` (#88's text).
  - None of these is an axiom.

## 9. Estimates (Lean lines, new or changed)

| Piece | Lines |
|---|---|
| §1 `BModeF`, `newFileM`/`newOutM`/`openPre`/`openOutM`, `New`/`newBackend`/`OpenBackend` specs | 80-120 |
| §1 proofs: `wp_core` with the inode after `Open`, `kvGlue_OpenC` at `(j, N)` and the create | 250-450 |
| §1.5 callers (plain and crash-at-a-named-file), Links | 200-350 |
| §3 option A: os specs and proof (`OpenFileS`), bbolt `ApiOpen`/`Open` spec and proof, callers | 350-600 |
| §2 `bootstrapBackend` first-start arm, `bootBackendRows`' `Hp`, proof (mode, `beExist`/Validate/Close) | 400-700 |
| §4 T4: `dbOpenF`, `dbLeftLaw`, `DataLeftCrash`'s case, dist's crash case and (O4)'s discharge | 300-550 |
| §4.2 the `e` flip lemma | 250-400 |
| §5 `dbKeepF_take`, `dbGoodIK` (with dist's chain) | 150-350 |
| §6 (a) | 10-30 |
| §7 `bootstrappedBackend.Close` at the tag, callers | 30-60 |
| **Total** | **about 2.0-3.6k** |

(The plan's 1.5-2.5k for N4 assumed the flip at bbolt's commit and no os/bbolt change.)

## 10. Draft ledger entries (for `notes/specs-only/ledger.md`; proposed, awaiting OK)

```
## 2026-12-08: hNS H7 N4: the crash-mode backend open names or creates its file: `BModeF`, `newFileM`/`New`/`OpenBackend` at the open's inode (proposed, awaiting OK)
- **Spec.** `backend.New.spec`, `backend.newBackend.spec`, `storage.OpenBackend.spec`, and their vocabulary
  `newFileM`/`newOutM`/`openPre`/`openOutM`.
- **Defect.** The crash mode fixes the file's inode before the call (`BMode.crash i0`), and `newFileM`'s crash arm
  needs the name to hold it. A first start's open at an absent `db`, or after `removeBackendDurably`, creates the file,
  whose inode `os.OpenFile` picks. No caller can supply `i0`.
- **Evidence.** `bootstrap.go:93-102`. `Open.spec`'s holder `inv` creates at an absent name only with `osCrSplit …
  (some q)`. H7 N4 survey (`notes/n3/h7-n4-specs.md` §0, F-N4-1/F-N4-3).
- **Change.** The mode without the inode (`BModeF`, `.at i0`). The posts are at `∃ i0, … (md.at i0)`, and the
  fresh-names update is over every inode. `newFileM`'s crash arm is `Open.spec`'s holder `inv` (a share `qo` outside,
  `r` in the update, the name absent or a file). `Qc`/`Qo` see the outcome, and a closing wand takes the caller's part
  and the create's commit to `Qo`. Every caller moves; plain callers are unchanged in substance.
- **Decision.** Pending.

## 2026-12-08: hNS H7 N4: `os.OpenFile.specCreateS(nc)` and `bbolt.Open.spec`'s holder `inv` at a name set `N ∋ b` (proposed, awaiting OK; option A)
- **Spec.** `Spec/os/OpenFileS.lean` (`crOut`, `osCrOwn`, `osCrOutO`, both create specs) and
  `Spec/go_etcd_io/bbolt/ApiOpen.lean`/`Open.lean` (`openHold`, `openOut`, `openPrem`).
- **Defect.** The claim is keyed `.only [b]`. A caller whose name `b` lies in a wider claim (the first start's
  snapshot directory, `(js, .except [])`, halves in the keep slot and code) cannot keep a share outside the update.
- **Evidence.** F-N4-1. `os.Remove.specFileSncN` is already at `(J, N)`.
- **Change.** The binder `N`, the premise `N.Mem b`, and `.only [b]` → `N` throughout. Callers take `N := .only [b]`.
- **Decision.** Pending (#88's owner for bbolt's text).

## 2026-12-08: hNS H7 N4: `bootstrapBackend.spec`'s first-start arm in any open mode (proposed, awaiting OK)
- **Spec.** `bootstrapBackend.spec`, arm `haveWAL = false`; `bootBackendRows` (the path row a defaulted parameter `Hp`).
- **Defect.** The arm takes a free name (`fileFree`) and opens in plain mode. A first start over the keep slot
  opens `db` (absent, or a leftover `bkPreImage`) in crash mode, and runs `Validate` when it exists.
- **Change.** The file input `Fx` with `Fx -∗ newFileM … mf` at the leftover data `D0`, `Exist`'s premise (`hEx`, with
  `xb`), and `bootIcLaw` at every inode. The post is at `∃ i0` with `openOutM … i0 mf` as the path row and
  `bootBackendNewM … (mf.at i0).tagOf`, plus an error arm `err ≠ nil ∧ xb` (Validate). `spec_fresh` keeps its
  statement, with `existFree.law` as a hypothesis.
- **Decision.** Pending.

## 2026-12-08: hNS H7 N4 T4: the first start's `db` row after the open's commit point (`dbOpenF`), the leftover law (O4) (proposed, awaiting OK; slot owners)
- **Spec.** `dataDbRow false` (`SrvKeep.lean:197`); `bootstrapContractK`'s pre (O4).
- **Defect.** The `e` flip cannot be at bbolt's commit. (O1) needs `cmtInvKc` (allocated after `Open` returns) and
  `srvDbName`'s `durNamed` (the create's entry is committed only by `Open`'s `fdatasync`). Between the commit and the
  flip, the row must hold what a crash finds: the record, not the file.
- **Change.** `dataDbRow false … := dbKeepF … ∨ dbOpenF js hs n`: `bkRecAt`, `token γt`, `£ 2`, the name pending at
  `i0`, a pre-image's data, and `dbLeftLaw KB`. The flip is a ghost lemma after `OpenBackend`. (O4) is in
  `bootstrapContractK`'s pre, discharged by dist as `srvKBF_tie_dbLeft`.
- **Decision.** Pending (etcd-grove-03, coordinator-E).

## 2026-12-08: hNS H7 N4: `bootstrappedBackend.Close.spec` at the backend's mode tag (proposed, awaiting OK)
- **Spec.** `SE/bootstrappedBackend__Close.lean`.
- **Defect.** Plain only (`isStopChans`). H7's error returns close a crash-mode backend.
- **Change.** The binder `t` and `isStopChansM … t`. At `t = none` it is today's statement.
- **Decision.** Pending.

## 2026-12-08: hNS H7 N4: `bootstrapContractK`'s pre holds `token γt` (proposed, awaiting OK; F-N4-5)
- **Defect.** (O1) consumes `token γt`, which nothing in the pre provides, and `γt` is the caller's.
- **Change.** One conjunct, `token γt`, beside `Ki`.
- **Decision.** Pending.
```
