# hNS H7: the callee spec texts (N1, N2, N3, N6, N8) and a blocker (T3) — for coordinator-E's review

H7 lead (zeldovich-proving-3, N3), 2026-12-08. Branch `nomode-n3-h7/2026-12-08` (worktree
`/shared/etcd-grove-wt/nomode-n3-h7`). T1 and T2 are landed on the branch (`0764fa03c0`, built, ledger entries).
None of the texts below is in Lean yet. Each will get its ledger entry and its `Spec/` file once E OKs the text,
generalized in place (Q-L condition 1). Go = `.lake/go-src/etcd.proph/server/`.

Summary:
- **N1** `wal.Unsaved.spec`: a post case for a WAL `Create` wrote and nothing saved to, at a clean incarnation. It
  carries the repo's `¬ FsNoErrOn` error idiom (no premise, no axiom). One new binder `cl : Bool` with a default.
- **N2** `fileutil.TouchDirAll.specExisting`, `fileutil.TouchDirAll.spec`, `bootstrapSnapshot.spec`: the claims at a
  fraction `q`, the rest lent by a lender `Ld` (new vocabulary `osNamesLend`). The old forms become `q = r = ½` with
  `Ld` owning the other half (corollaries). One os-level dependency, **N2-os**: `os.Mkdir.specSnc`'s update must hand
  over the new directory's claim at the step.
- **N3** `removeBackendDurably.spec`: the first spec of the function, in its own file.
- **N6** `wal.Create.specSrv`: the area's disk side and crash token lent through two crash-aware updates, at the
  rename and at the success. The old statement follows (`wal.Create.specSrv_fresh`, a corollary).
- **N8 (new, found while writing N6)** `wal.Discard.spec`: its two updates must be crash-aware (`notCrashed -∗ AU`,
  as `wal.Unsaved.spec`'s), or the slot cannot be opened inside them. The plan's "glue only" was wrong.
- **T3, a blocker for the composition, not for N1-N8:** `bootOkK`'s crash-mode rows `Hsdo`, `Hsfree` and `HrDirs`
  (H3) give code half-claims keyed by name sets other than the slot's `.except []`. The os invariant makes a
  directory's claims disjoint, so these rows and the slot's `dataKeepF` cannot both hold when `bootstrap` returns:
  `bootstrapContractK`'s success post is unprovable as written. A proposed fix is at the end. It needs E (and
  etcd-grove-03: this is H3's open Q8).

---

## N1. `wal.Unsaved.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean`), generalized in place

Go (`server/storage/wal/unsaved.go:36-94`, the fork): a WAL that only `Create` wrote has one segment `0-0` with
`Create`'s CRC record, its metadata record and the index-0 snapshot record, then zeros. `Unsaved` decodes them, finds
no state record, no snapshot record above 0 and no entry, and returns `(true, nil)` at the zeros (`io.EOF`). It can
fail only on an I/O error, or on a torn record (a `Type`-0 frame). A clean incarnation has no torn record
(`walCleanI_not_torn`).

Before (binders and post):
```lean
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm → cleanAbsPath r → PathFits dir →
  {{ … ∗ WalFs.walUnlockedTok ∗ (notCrashed -∗ AU <{ ∃∃ o, WalFs.walDirIsI dir ic o }> … <{ …, COMM notCrashed ∗ Q o }>) }}
  …
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      … ∗ ∃ o : Option WalDur, Q o ∗
      ⌜b = true → err = GoInterface.nil ∧ ∃ d : WalDur, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝ }}
```
After:
```lean
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat)
    (cl : Bool),
  InArea r dir nm → NameOk nm → cleanAbsPath r → PathFits dir →
  {{ … (unchanged) ∗
      -- (hNS H7, N1) with `cl`, the incarnation is clean (no torn record: `walCleanI_not_torn`)
      (⌜cl = false⌝ ∨ WalFs.walCleanI dir ic) }}
  …
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      … ∗ ∃ o : Option WalDur, Q o ∗
      ⌜(b = true → err = GoInterface.nil ∧ ∃ d : WalDur, o = some d ∧ walBlank (d.H.map WalOpG.toM)) ∧
       -- (hNS H7, N1; F5) a WAL `Create` wrote and nothing saved to, at a clean incarnation: `(true, nil)`, unless
       -- the file system failed on the directory
       (cl = true → (∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0) →
         (b = true ∧ err = GoInterface.nil) ∨ ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p))⌝ }}
```
- The default is `cl := false` with `ileft`: the four callers that apply the spec (`bootstrapRestartBranch.lean` ×6
  statements, `RestartWalProbeLent.lean`, `RestartWalProbe.lean`, the WAL `Link`) add `false` after `ic`, and their
  `icases` take one more pure conjunct.
- The antecedent is `walNoSaveD`'s parts (`d.H = [] ∧ d.cut = 0 ∧ d.pur = 0`), which the slot's `walNoSaveF` gives
  H7. It is not `walBlank`: a blank `SaveSnapshot` at index 0 adds a record, and the narrower case is enough.
- No premise and no axiom: theorem A's `etcdFsExts_sat` (`examples/lib/etcdstart/FsExts.lean:228`) refutes the
  `¬ FsNoErrOn` disjunct.
- Proof: in the WAL package, reusing `Unsaved.lean`'s decode loop (`VsLoop`). New pieces: the converse of
  `unsaved_blank`, i.e. the records of `walDurFresh` decode as CRC, metadata and snapshot-0, then `io.EOF`; and the
  `Type`-0 arm refuted by `walCleanI_not_torn`. `cl` is a `Bool`, not an `IProp` binder, so callers keep their
  positional arguments short.

## N2. The lent probes: `osNamesLend`, `TouchDirAll` ×2, `bootstrapSnapshot`

The slot's `.first` row holds half of each data-directory claim, keyed `(jd, .except [])`, `(jm, .except [])` and
`(js, .except [])` (`dataKeepF`). Code holds the other halves at the same keys (`dataAreaLeftK`, `dataLeftK`,
`memberLeftK`). A write on one of these directories needs the whole claim. So the callee takes code's fraction `q` and
a lender for the rest. The lender opens the slot at the step (crash-aware, `osAUnc`), checks the step is one the
probe makes, and takes the claim back at the outcome, with `dataLeftH` re-established.

### New vocabulary (defs tier, `Proof/os/NamesLend.lean`)
```lean
/-- The claim `(j, N)`'s history after an entry's outcome (`claimOut`'s). -/
def namesOut (h : NamesH) (ent : Nat → LogEntry) (c : Ents) : Option (Nat × Nat) → NamesH
  | none => h
  | some (x, s) => h.log x (ent s) c

/-- (hNS H7, N2) **The fraction `r` of the claim `(j, N)`, lent by `Ld`**: `Ld h` is the lender's state at the claim's
history `h`. For every step whose entry `ent` (with names `c`) the filter `Ok` admits, it gives the fraction at the
step, given the generation's `notCrashed` (`osAUnc`), and takes back the claim at the outcome, its state then at the new
history. A caller owning the fraction is a lender (`osNamesLend_own`: `Ld h := osNames j N (DFrac.own r) h`). -/
def osNamesLend (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → (Nat → LogEntry) → Ents → Prop)
    (Ld : NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ (h : NamesH) (ent : Nat → LogEntry) (c : Ents), ⌜Ok h ent c⌝ -∗ Ld h -∗
    osAUnc (osNames j N (DFrac.own r) h) (claimOut j N (DFrac.own r) h ent c)
      (fun o => Ld (namesOut h ent c o)))

/-- The probe's steps on `J`: they write only `.touch`. -/
def touchOk (J : Ino) : NamesH → (Nat → LogEntry) → Ents → Prop :=
  fun h ent c => (∀ s b, (ent s).op.Writes J b → b = go!".touch") ∧ ∀ b, b ≠ go!".touch" → c !! b = h.cur !! b
```

### `fileutil.TouchDirAll.specExisting` (`Spec/.../fileutil/TouchDirAllExisting.lean`), generalized in place
Before (binders and the claim):
```lean
  ∀ (lg : Loc) (R : Roots) (J : Ino) (d : GoString) (dq : DFrac) (qc : Qp) (hJ : NamesH),
  d.length < 2 ^ 60 →
  {{ … ∗ osNames J (.only [go!".touch"]) (DFrac.own 1) hJ ∗ (⌜hJ.cur !! go!".touch" = none⌝ ∨ ∃ i, … ∗ trFile i False) }}
  … {{ … ∃ hJ', osNames J (.only [go!".touch"]) (DFrac.own 1) hJ' ∗ (…) ∗ ⌜err = interface.nil → hJ'.cur !! go!".touch" = none⌝ }}
```
After:
```lean
  ∀ (lg : Loc) (R : Roots) (J : Ino) (d : GoString) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF),
  d.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 →
  {{ isPkgInit … fileutil ∗ zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R d dq J ∗
      osCallPerm (callKey R d) qc ∗
      -- (hNS H7, N2) code's fraction of the claim on `J`'s names `N` ∋ `.touch`, the rest lent for the probe's steps
      osNames J N (DFrac.own q) hJ ∗ osNamesLend J N r (touchOk J) Ld ∗ Ld hJ ∗
      (⌜hJ.cur !! go!".touch" = none⌝ ∨ ∃ i, ⌜hJ.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False) }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
      ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗
        (⌜hJ'.cur !! go!".touch" = none⌝ ∨ ∃ i, ⌜hJ'.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False) ∗
        ⌜(err = interface.nil → hJ'.cur !! go!".touch" = none) ∧
          ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}
```
The old statement is the instance `N := .only [.touch]`, `q = r = ½`, `Ld := osNames J N (DFrac.own ½)`, by
`osNamesLend_own` and `osNames_frac` (a corollary `specExisting_own`; its users, about ten modules
(`BootParts`, `BootFsLaws`, `bootFsTouchData`, `BootRestartFs`/`Parts`, `BootBackendExistFree`, `bootstrapRestartBranch`,
`InvBoot`, `WalAreaFresh`, the WAL `Link`), move to it). Proof: `IsDirWriteable.specFile`'s probe over the lent
`os.WriteFile`/`os.Remove` AU forms (`specEmptySncN`, `specFileSncNFmt`, both proved: their `osAUnc` is the lender's at
`touchOk`). The `.touch` file's contents do not concern the slot (`touchP`).

### `fileutil.TouchDirAll.spec` (`Spec/.../fileutil/TouchDirAll.lean`, the absent name), generalized in place
Before: `osNames jp (.only [name]) (DFrac.own 1) h` in the pre; in the success post the parent's claim at
`h'` and the new directory's whole claim `osNames J (.except []) (DFrac.own 1) hJ` with `osCommitLb n`.

After: the parent's claim at `(jp, N)`, `N.Mem name`, code's `q` and the rest lent at the filter
`mkOk jp name` (only `mkdir` of `name`). The new directory's claim comes out of the lender's `mkdir` step, half to
the lender and half to code, with a lender for `J` at `touchOk J`:
```lean
  ∀ (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (qp : Qp) (N : NameSet) (q r : Qp) (h : NamesH)
    (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d = child parent name → NameOk name → d.length < 2 ^ 60 → h.cur !! name = none → N.Mem name → q + r = 1 →
  {{ … ∗ osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
      osNames jp N (DFrac.own q) h ∗
      -- the `mkdir` step lent; its outcome also hands the lender the new directory's claim (N2-os), and the lender gives
      -- back half of it with a lender for the probe's steps on it
      osNamesLendMk jp N r name Ld LdJ ∗ Ld h }}
    TouchDirAll lg d
  {{ err; osPathS … ∗ osCallPerm … 1 ∗
      ((⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ ∃ h', osNames jp N (DFrac.own q) h' ∗ Ld h' ∗
          (⌜h'.cur !! name = none⌝ ∨ ∃ J hJ, ⌜h'.cur !! name = some (.dir J)⌝ ∗
            osNames J (.except []) (DFrac.own ½) hJ ∗ LdJ J hJ ∗ ⌜tmpDirOk J hJ⌝)) ∨
       (⌜err = interface.nil⌝ ∗ ∃ (h' hJ : NamesH) (J : Ino) (n : Nat),
          ⌜h'.cur !! name = some (.dir J) ∧ h'.next ≤ n ∧ hJ.cur = ∅ ∧
            ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
          osNames jp N (DFrac.own q) h' ∗ Ld h' ∗ osNames J (.except []) (DFrac.own ½) hJ ∗ LdJ J hJ ∗ osCommitLb n)) }}
```
with
```lean
def osNamesLendMk (jp : Ino) (N : NameSet) (r : Qp) (name : GoString) (Ld : NamesH → IProp GF)
    (LdJ : Ino → NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ h, Ld h -∗ osAUnc (osNames jp N (DFrac.own r) h)
      (fun o => mkOutN jp N name h (DFrac.own r) o ∗ mkNew o)
      (fun o => Ld (mkNames h name o) ∗ mkHalf o LdJ)) ∗
    □ ∀ J, osNamesLend J (.except []) ½ (touchOk J) (LdJ J)
```
(`mkHalf (some (x, _, J)) LdJ := ∃ hJ, osNames J (.except []) (own ½) hJ ∗ LdJ J hJ ∗ ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝`;
`mkOutN` is `Mkdir`'s `mkOut` at `N`.) The old statement is the instance where the lender owns the other halves.
- Only `bootstrap`'s `TouchDirAll(MemberDir)` on a first start with `member` absent (case (A)'s `dataLeft _ false`)
  uses this form.

**N2-os** (an os-level dependency of this repository's `Spec/os/Mkdir.lean`, not Perennial): `os.Mkdir.specSnc`'s
update must take the new directory's whole claim `mkNew o` at the step (`β := mkOut … ∗ mkNew`), not hand it to the
post. The slot's `dataLeftH` needs `ms = some (J, hJ, _)` from the `mkdir` step on: a crash right after it keeps the
entry, so it finds `member`. Proof: the claim is minted inside the step's update (`wp_osMkdirS`). Its callers
(`CreateDirAll`, the WAL's `Create` through it) take `mkNew` from `Q` instead. Generalized in place.

### `bootstrapSnapshot.spec` (`Spec/.../etcdserver/bootstrapSnapshot.lean`), generalized in place
`fresh : Bool` becomes a mode `m : BootSnapMode := .fresh | .restart | .lent q r Ld LdJ` (the `if fresh` arms
unchanged for `.fresh`/`.restart`). The `.lent` arm:
- Pre: the member directory `jm`'s claim at `(jm, .except [])`, code's `q`, lent at
  `mkOk jm "snap" ∨ touchOk`-style filters; `snap` absent (mint lent as above) or the directory `js` with code's `q`
  of `(js, .except [])` and its lender at `touchOk js`; `memberLeftK`'s shapes. No `bootFs.dirFresh`, no `dataLeft`.
- Post: the snapshotter; code's `q` of `(jm, .except [])` and `(js, .except [])` at the new histories, the lenders'
  states, `snap`'s `mkdir` committed (`osCommitLb n`, as `TouchDirAll.spec`'s), and `js`'s names only `.touch`/`db`
  as `snapLeftK` (the three `RemoveMatchFile`s match nothing: `snapLeftK`'s `namesIn hs [.touch, db]`; they only read,
  at code's fraction). **No** `snapFreeAll`/`snapDirOwn`/`srvRestartDirs`/`fileFree` rows: those are T3's.

## N3. `removeBackendDurably.spec` (new: `Spec/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`)

Go (`bootstrap.go:288-306`): `os.Remove(cfg.BackendPath())`. If the error `Is` `os.ErrNotExist`, return `nil`.
Otherwise return the error. Then `OpenDir(snap)`, `Fsync`, a log line, and `Close`'s error.
```lean
/-- **`removeBackendDurably(cfg)`** (bootstrap.go:288-306): the name `db` of the snapshot directory `J` removed, and the
removal made durable by the directory's fsync, over the claim `(J, N)` (`N ∋ db`) of which code holds `q` and the
rest is lent for the unlink. If `db` names nothing, `Remove` fails with `ENOENT` and the function returns `nil` with
nothing changed. Otherwise, on success, the unlink's entry is committed (`osCommitLb n`, its index below `n`), so no
later crash finds `db`; an error leaves the outcome as `os.Remove`'s, and is one `fmt` formats. Under no I/O error
on the backend path and the directory, no error. -/
abbrev removeBackendDurably.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (R : Roots) (J : Ino) (N : NameSet) (dq : DFrac)
    (qc q r : Qp) (h : NamesH) (Q : Option (Nat × Nat) → IProp GF),
  N.Mem go!"db" → q + r = 1 → PathFits (config.backendPathOf cfg.DataDir') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      osInv ∗ osSharedInv R ∗ osPathS R (config.snapDirOf cfg.DataDir') dq J ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗ osNames J N (DFrac.own q) h ∗
      (⌜h.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜h.cur !! go!"db" = some (.file i)⌝ ∗
        osAUnc (osNames J N (DFrac.own r) h) (rmFileOutN J N go!"db" i h (DFrac.own r)) Q) }}
    (App (Val (@! removeBackendDurably)) (Val #cfg))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R (config.snapDirOf cfg.DataDir') dq J ∗
      osCallPerm (callKey R (config.snapDirOf cfg.DataDir')) qc ∗
      ((⌜h.cur !! go!"db" = none ∧ err = interface.nil⌝ ∗ osNames J N (DFrac.own q) h) ∨
       ∃ (i : Ino) (o : Option (Nat × Nat)), ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ Q o ∗
         rmFileOutN J N go!"db" i h (DFrac.own q) o ∗
         (⌜err ≠ interface.nil ∧
            ¬ FsNoErrOn (fun p => p = config.backendPathOf cfg.DataDir' ∨ p = config.snapDirOf cfg.DataDir')⌝ ∨
          ⌜err = interface.nil⌝ ∗ ∃ n : Nat, osCommitLb n ∗ ⌜∃ x s, o = some (x, s) ∧ x < n⌝)) }}
```
- The lender is the slot: `(js, .except [])`'s half (`dataSubRow false`), with the `db` row (`dbKeepF js hs n blank`)
  carried to the new history. `dbTie` holds across the unlink: a crash that keeps the entry finds no `db`; one that
  drops it finds the old file, whose state the row keeps. Discard's blank flip (N8) then uses `osCommitLb n` to move
  the row's bound past the unlink, so `dbKeepF … false` holds (no `db` in any crash: `dbGoodI`'s `blank = false` arm
  never needed).
- Proof: `os.Remove.specFileSncNFmt` / `specAbsentS`, `errors.Is` of `ENOENT`, `fileutil.OpenDir`, `Fsync` (its
  commit bound), `Close`, `zap`.

## N6. `wal.Create.specSrv` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean`), generalized in place

What the first start needs: the area without its disk fragment and crash token (the slot holds both:
`walNoSaveF`'s first arm, `srvWalKeep`). There are two lent steps. At the rename (`wal.go:227`), the directory
becomes the fresh WAL, clean; the slot stays at `blank = false` (the unnamed arm). At the success (after the
parent's `Fsync`, `wal.go:269-286`; the update at its last step), the disk fragment becomes the opened WAL's history
handle `walHistH h [] true`. The slot's row moves to its second arm, `blank` flips, `γc` is shot and (O2) applied:
these are the client's commit, under E's **Q-D obligation: the flip keeps the row's `γc` tie**.

Before:
```lean
abbrev wal.Create.specSrv : Prop :=
  ∀ (lg : Loc) (dir : GoString) (mp : GoSlice) (id cid : w64) (a : WalA GF),
  {{ isPkgInit … wal ∗ zapLoggerOk lg ∗ mp ↦*□ walMetaEnc id cid ∗ walAreaFreshA a dir }}
    Create lg dir mp
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err); ⌜err = GoInterface.nil⌝ ∗
      ∃ h : WalH GF, ⌜h.w = w ∧ h.toWalA = a⌝ ∗ walOpenedH h dir id cid walFresh [] true ∗ walPurgeRight h ∗
        WalFs.walCrashTok (W := h.W) ∗ (osPathS a.R a.r 1 a.jr ∗ walAreaRes a.jr ∗ osCallPerm (callKey a.R a.r) ½) }}
```
After:
```lean
abbrev wal.Create.specSrv : Prop :=
  ∀ (lg : Loc) (dir : GoString) (mp : GoSlice) (id cid : w64) (a : WalA GF)
    (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF),
  {{ isPkgInit … wal ∗ zapLoggerOk lg ∗ mp ↦*□ walMetaEnc id cid ∗
      -- (hNS H7, N6) the area without its disk fragment and crash token (`walAreaFreshA`'s other rows)
      walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(
        -- the rename (`wal.go:227`): no WAL, or `Exist`'s `false` (a fresh unnamed one), becomes the fresh WAL, clean
        (notCrashed -∗ AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜wal.ExistFalseOk o⌝ }>
            @ walAuMask, ∅
          <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) ∗ WalFs.walCleanI a.dir i,
             COMM notCrashed ∗ Q1 i }>) ∗
        -- the success (`wal.go:269-286`, the last step): the fresh WAL becomes the opened WAL's history handle
        (∀ (i : Nat) (h : WalH GF), ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid⌝ -∗ Q1 i -∗
          notCrashed -∗ AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ walAuMask, ∅
            <{ walHistH h [] true, COMM notCrashed ∗ Q2 h }>))) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir)) (Val #mp))
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err); ⌜err = GoInterface.nil⌝ ∗
      ∃ h : WalH GF, ⌜h.w = w ∧ h.toWalA = a ∧ h.dir = dir⌝ ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ Q2 h ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
           Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) }}
```
with `walAreaFreshAK a dir` (new, `storage/WalAreaFresh.lean`) = `walAreaFreshA a dir` without `WalFs.walCrashTok`
and `WalFs.walAbsent a.dir`. It comes with `walAreaFreshA a dir ⊣⊢ walAreaFreshAK a dir ∗ walCrashTok ∗ walAbsent
a.dir`, and `walAreaFreshK dir ⊣⊢ ∃ a, walAreaFreshAK a dir`.
- **The old statement is a corollary** (`wal.Create.specSrv_fresh`, in place of today's `specSrv`'s users:
  `bootstrapNewWAL`'s proof): `Q1 i := walDiskAtI … ∗ walCleanI …` (the client owns the directory: `walAbsent` is
  `∃ i, walDirIsI a.dir i none`), `Q2 h := walHistH h [] true ∗ walCrashTok (W := a.W)`. Then `walOpenedH` is
  `walOpen ∗ walHistH ∗ ⌜walFoldChkFrom walFresh [] = some walFresh⌝ ∗ walMetaIs ∗ ⌜h.dir = dir⌝`. The AUs are
  introduced from owned resources (the `notCrashed` passed through).
- The success update needs `walNamed a.dir i` (inside `walHistH`). The parent's `Fsync` gives it before the last step.
  The rename update gives `walCleanI` at its commit: today's layer-1 `wal.Create.spec` gives it only in its posts.
  **L5 (#15)** proves the lift from `walfs.wal.wp_Create`; it needs layer 1's update to mint `walCleanI` at the
  commit and to offer a hook at the last step. That is #15's to decide; this text only fixes the server contract.
- It stays an open Link hypothesis (`h_wal_Create_Srv`), as today.
- The incarnation is chosen inside the rename update (`∃∃ i`), because the slot, not code, knows it.

## N8. `wal.Discard.spec` (`Spec/.../storage/wal/Discard.lean`): the two updates crash-aware, in place

Its two `AU`s (`walDiskAtI dir ic d` → `{ d with named := false }` at the rename aside; → `walAbsentI dir (ic + 2)`
at the removal) are plain. H7's commits open the slot, which needs `notCrashed` (`srvKeepInv_acc`), so plain AUs
cannot be used. After: each `AU <{…}> … <{…, COMM Q}>` becomes `notCrashed -∗ AU <{…}> … <{…, COMM notCrashed ∗ Q}>`,
in the pre and in the error arms that hand them back. It is proved (WAL package); the proof passes the step's
`notCrashed` as `Unsaved`'s and `Exist`'s do. Its users today are in the WAL package (`DiscardR.lean`, `DiscardCrash.lean`, the
WAL `Link`); each wraps its AUs as `fun _ => AU` (an AU given the token it ignores). The slot's `blank` flips back to `false` at the second commit, with
`removeBackendDurably`'s `osCommitLb n`.

---

## T3: `bootOkK`'s crash-mode data rows at the keep slot's keys (exact text; agreed in direction by coordinator-E #84 7503642509 and etcd-grove-03 7503647909; in Lean on `nomode-n3-h7/2026-12-08`)

**Finding.** The os invariant makes a directory's claims disjoint and covering its names (`NamesCoh`,
`GooseLang/Ext/Fs/TreeShared.lean:12`). A claim is keyed by `(Ino, NameSet)`, and only `osNames_split`/`_merge`,
both at the whole claim, change the keys. When `bootstrap` returns, the slot is at `.first false false true` with
`dataKeepF h dd true true`, which holds these halves:
- `osNames jd (.except []) ½ hd`;
- `osNames jm (.except []) ½ hm`;
- `osNames js (.except [db]) ½ hs` (`dataSubRow true`).

H3's `bootOkK … (some _)` gave code `srvRestartDirsQ dd ½` (keys `(jd, .only [.touch])` and `(jm, .only [.touch])`),
`snapDirOwnQ … ½` (`(js, .except snapDirNames)`) and `snapFreeAllQ … ½` (each `(js, .only [snap name i])`). These
overlap the slot's keys on the same directories, so `bootstrapContractK`'s success post was unsatisfiable beside the
live slot. (`Hpath`, `(js, .only [db])`, is consistent with T2: the `e` flip splits `(js, .except [])` at the whole
claim.)

**Change (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean`).** A new definition after `srvRestartDirs_Q`:
```lean
def dataHalfK (dd : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (dq : DFrac) (qc : Qp) (jd jm js : Fs.Ino) (hd hm hs : Fs.NamesH),
    ⌜dd.length < 2 ^ 60 ∧
      hd.cur !! go!"member" = some (.dir jm) ∧ hd.cur !! go!".touch" = none ∧
      (∀ b, (hd.cur !! b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      hm.cur !! go!"snap" = some (.dir js) ∧ hm.cur !! go!".touch" = none ∧
      (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧
      hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"])⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R dd dq jd ∗ Fs.osCallPerm (Fs.callKey R dd) qc ∗
    Fs.osNames jd (.except []) (DFrac.own (1 : Qp).half) hd ∗
    Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) hm ∗
    Fs.osNames js (.except [go!"db"]) (DFrac.own (1 : Qp).half) hs)
```
`bootOkK`'s three crash-mode rows:
```lean
    "Hsdo" ∷ (match t with
      | none => snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗                                   -- was: snap.snapDirOwnQ … (1 : Qp).half
    "Hsfree" ∷ (match t with
      | none => snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir'))
      | some _ => iprop(True)) ∗                                   -- was: snapFreeAllQ … (1 : Qp).half
    "HrDirs" ∷ (match t with
      | none => srvRestartDirs cfg.DataDir'
      | some _ => dataHalfK cfg.DataDir'))                          -- was: srvRestartDirsQ cfg.DataDir' (1 : Qp).half
```
- The pure part names only what H5's split needs: `member` → `jm`, `snap` → `js`; each directory holds only its
  `.touch` probe (naming nothing, the probes done) and its child, and `snap` holds only `.touch` and `db`.
- The root's spine and call permission are included. No path below the root is included: a child's path holds
  fractions of the parent's claims, which are all accounted for here and in the slot.
- `srvRestartDirsQ`, `snapDirOwnQ` and `snapFreeAllQ` stay defined. They move to **H5**: after the join of these
  halves with the slot's (H4 draft's `dataKeepF_join`), the whole claims are split and code gets them there.
- `bootOkK … none` (`bootOk`) is unchanged: the four `rfl` examples in `FirstContractK.lean` still check. No proof
  produced or consumed `bootOkK … (some _)` before H7.

**Trust base.** The axioms that state `bootOk` (`bootstrap.wp_proof_dist`, `wp_proofOne`, `wp_proofUnserved`,
`wp_proofRestart`) reach `bootOkK`'s whole body, the `some _` arm included. So their deep fingerprints move, but not
their meaning: they instantiate `t := none`. `etc/tcb-report.py --check` without `--update` lists the moves, and the
baseline is not updated (coordinator-E's call; etcd-grove-03 proposes folding T3 into #90's joint review of the four
posts). The `nomention` scan is `etc/tcb-collections/h7-t3-bootOkK.txt`.

**Fingerprints (`etc/tcb-report.py --check`, baseline NOT updated; `CHECK 1` from exactly these three):**
- `bootstrap.wp_proofOne`: 10784110933042678611 → 16622670992682038933;
- `bootstrap.wp_proof_dist`: 3555044729874584963 → 13915039719521139865;
- `bootstrap.wp_proofUnserved`: 11416474617985732576 → 12909296776862915334.

Their meaning is unchanged: each states `bootOk`, which is `bootOkK … none`, and `none`'s rows are untouched. The
deep fingerprint covers `bootOkK`'s whole body, so it moves. `bootstrap.wp_proofRestart` does not move. The
`nomention` scan (`etc/tcb-collections/h7-t3-bootOkK.txt`) finds the same three axioms, through `bootOkK` and
`dataHalfK`, and no axiom mentions the old `Q` forms. The baseline update waits for coordinator-E's OK.

---

## F5's fork caveat (to go in `notes/`, with N1's entry)

`bootstrap.go:89-91` (the fork's `Unsaved` fix): on an `Unsaved` error, Go logs a warning and **keeps** the WAL
(`haveWAL` stays `true`), and the restart branch runs on a blank WAL. That is the upstream behaviour the fix removes,
reached again under a transient read error. Outside `NoIoErr` (theorem A's file system excludes it):
- **No acknowledged write is lost by this member.** A blank WAL means no `Save` completed, and before its first
  `Save` the member sent nothing (`bootstrap.go:79-88`'s comment, checked in `notes/etcd-crash-b4.md` §1).
- **Its restart may fail.** If the backend applied the boot entries before the crash (`notes/etcd-dist-d6.md`'s finding
  (1)), the restart starts raft with the backend's consistent index as `Applied` above an empty log's commit. raft's
  `appliedTo` would then panic (code reading, not tested).
- With consistent index 0, it restarts with an empty log and the backend's `ConfState` (the pre-fix behaviour).

So it is a liveness or panic risk, not a data loss, as far as code reading shows. Recorded as a note on the fork
patch, not an `issues/` entry (E's instruction).
