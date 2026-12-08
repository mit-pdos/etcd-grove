# hNS H7: the callee spec texts (N1, N2, N2-os, N3, N6, N8) and T3 — revision 2, for coordinator-E's delta review

H7 lead (zeldovich-proving-3, N3), 2026-12-08. Branch `nomode-n3-h7/2026-12-08` (worktree
`/shared/etcd-grove-wt/nomode-n3-h7`). T1 and T2 are on the branch (`0764fa03c0`), and T3 is in Lean on it
(§T3). Revision 2 answers coordinator-E's review (#84 7503842210). N8 is unchanged (OK as written). N1, N2, N2-os, N3
and N6 are revised; the deltas are listed at the head of each section. None of N1-N8 is in Lean yet. Each text has
its ledger entry on the branch (`notes/specs-only/ledger.md`, 2026-12-08, "hNS H7 N…"). Go =
`.lake/go-src/etcd.proph/server/`.

Summary of revision 2:
- **N3:** both arms are now under `FsNoErrOn`: `err = nil ∨ ¬ FsNoErrOn`, and the commit only when `FsNoErrOn` holds.
  The absent arm's durability comes from the claim's history (no entry of this generation writes `db`).
- **N2:** `specExisting` is folded into one `TouchDirAll.spec` that cases on where `d` is (`TouchAt`: an absent name
  of a parent, or an existing directory). The error arm has its `.touch` resource back (`WalFs.tmpEnt`).
- **N2-os:** the chain is corrected: `wp_osMkdirS` at any `N` → `Mkdir.specS`/`specSnc` at `N` with `mkNew` in the
  update → `MkdirAll.specS` crash-aware at `N` → `Stat`'s absent case at `N` → `IsDirWriteable.specFile` at `N`
  (lent). Each item has a before/after and an estimate.
- **N6:** the layer-1 `wal.Create.spec` changes are stated (`i` inside the update, crash-aware updates, `walCleanI`
  minted at the commit, an update at `pdir.Close`), so that `specSrv` stays a corollary of it. The Q-D obligation
  gains the crash between the success update and `Create`'s return.
- **`bootstrapSnapshot.spec`:** exact Lean for two modes, `.restart` and `.lent`; the old `.fresh` is an instance of
  `.lent` (`bootstrapSnapshot.spec_fresh`, a corollary).
- **N1:** `cl` is dropped. The post gains a persistent wand on `walCleanI`. The proof plan now covers the tail of an
  interrupted first `Save`.

---

## N1. `wal.Unsaved.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean`), generalized in place (rev. 2)

Deltas: `cl` dropped; a persistent wand on `walCleanI` in the post (no caller changes); the proof plan covers the
interrupted first `Save`.

Go (`server/storage/wal/unsaved.go:36-94`, the fork): `Unsaved` reads the first segment (`0-0`) to the end. It
returns `false` at a state or `SnapDrop` record, a snapshot record above 0, or a record after entry records; an
error at a CRC mismatch, an unknown type, or a decode error other than `io.EOF`/`io.ErrUnexpectedEOF`; `(true, nil)`
otherwise.

Before (post): `… ∃ o : Option WalDur, Q o ∗ ⌜b = true → err = GoInterface.nil ∧ ∃ d, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝`.

After (pre and binders unchanged; post):
```lean
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      ∃ o : Option WalDur, Q o ∗
      ⌜b = true → err = GoInterface.nil ∧ ∃ d : WalDur, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝ ∗
      -- (hNS H7, N1; F5) a WAL `Create` wrote and nothing saved to (perhaps with an interrupted first `Save`'s
      -- tail), at a clean incarnation: `(true, nil)`, unless the file system failed on the directory
      □ (WalFs.walCleanI dir ic -∗
          ⌜(∃ d : WalDur, o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0) →
            (b = true ∧ err = GoInterface.nil) ∨ ¬ FsNoErrOn (fun p => p = dir ∨ IsUnder dir p)⌝) }}
```
- No caller changes. The four users that destructure the post (`bootstrapRestartBranch.lean`,
  `RestartWalProbeLent.lean`, `RestartWalProbe.lean`, the WAL `Link`'s instance) drop one more conjunct (`-`).
- The antecedent is `walNoSaveD`'s parts, which the slot gives H7 (`walNoSaveF`'s first arm). It is narrower than
  `walBlank`.
- No premise and no axiom. Theorem A's `etcdFsExts_sat` refutes the `¬ FsNoErrOn` disjunct.

**Proof plan** (in the WAL package, over `Unsaved.lean`'s decode loop, `VsLoop`). The wand is proved at the return
from what the loop learned. Under `FsNoErrOn` no read fails, so the loop ends at one of the returns:
1. **The records the reader can meet.** `d.H = []`, `d.cut = 0` and `d.pur = 0` mean one segment, `0-0`, laid out
   by `Create`: the CRC record, the metadata record and the index-0 snapshot record (`walDurFresh`'s layout, `WalLay`
   at `H = []`).
2. **What lies past them** is described by `walPreH dir H0` (the history whose records the old tail may hold past
   the current one, `WalLay.pre`). There are two cases.
   - **No crash since `Create`:** zeros, the preallocated segment. The reader decodes a zero length word, so
     `io.EOF`.
   - **A crashed first `Save`:** the tail holds a prefix of `H0`'s encoding past `H = []`, sector-mixed with zeros.
     The pre-image is `Create`'s zero preallocation, and the file layer writes whole sectors (W1's crash image).
3. **The mixed tail never decodes as a CRC mismatch, or as a record that answers `false`.** Take each frame the reader
   meets in it.
   - **A frame whose sectors all survived** is a frame the encoder wrote: its CRC chains, so no `ErrCRCMismatch`.
     Its record is one of `H0`'s first `Save`: entry records, then one state record. If the state record survived
     whole, the reader's history would hold that `Save`, so `d.H ≠ []`, a contradiction (W1's `walRead` of the crash
     image is `d.H`). So only entry records survive whole, which no record follows, and the loop never answers
     `false` on them.
   - **A frame with a zero sector** is torn: `isTornEntry` (one reader, a sector of the frame all zeros) makes
     `Decode` return `io.ErrUnexpectedEOF`, which `Unsaved` accepts.
   - **A frame of length 0** is `io.EOF`.
   - **A `Type`-0 frame** would make the incarnation torn (`walTornI dir ic`), which `walCleanI dir ic` refutes
     (`walCleanI_not_torn`). This is the one use of the wand's premise.

   The pure core is a lemma over W1's crash image and `walRead`: every frame past `Create`'s three records, in a
   crash image of `H0` over zeros whose `walRead` is `[]`, is a whole entry record, a torn frame or the end. It is
   the hardest piece, by analogy with TORN step 1's tail lemmas. Estimate: 300-600 lines plus the converse of
   `unsaved_blank` (about 200).

## N2. The lent probes: `osNamesLend`, one `TouchDirAll.spec`, `bootstrapSnapshot.spec` (rev. 2)

Deltas:
- `specExisting` is folded into `TouchDirAll.spec`, one pre that cases on `TouchAt`.
- The absent case's error arm has the `.touch` resource back: `tmpSubQ`, with `WalFs.tmpEnt`.
- The chain below is corrected (N2-os).
- `bootstrapSnapshot` gets exact Lean, and `.fresh` is an instance of `.lent`.

The slot's `.first` row holds half of each data-directory claim, keyed `(jd, .except [])`, `(jm, .except [])` and
`(js, .except [])` (`dataKeepF`); code holds the other halves at the same keys. A write on one of these directories
needs the whole claim, so the callee takes code's fraction `q` and a lender for the rest `r`. The lender opens the
slot at the step (crash-aware, `osAUnc`), admits only the probe's steps, and takes the claim back at the outcome.

### Vocabulary (defs tier, new `Proof/os/NamesLend.lean`; unchanged from rev. 1 but `osNamesLendMk`, now exact)
```lean
/-- The claim `(j, N)`'s history after an entry's outcome (`claimOut`'s). -/
def namesOut (h : NamesH) (ent : Nat → LogEntry) (c : Ents) : Option (Nat × Nat) → NamesH
  | none => h
  | some (x, s) => h.log x (ent s) c

/-- (hNS H7, N2) **The fraction `r` of the claim `(j, N)`, lent by `Ld`**: for every step whose entry `ent` (names `c`)
`Ok` admits, it gives the fraction at the step, given the generation's `notCrashed` (`osAUnc`), and takes the claim
back at the outcome, its state then at the new history. Owning the fraction is lending it (`osNamesLend_own`). -/
def osNamesLend (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → (Nat → LogEntry) → Ents → Prop)
    (Ld : NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ (h : NamesH) (ent : Nat → LogEntry) (c : Ents), ⌜Ok h ent c⌝ -∗ Ld h -∗
    osAUnc (osNames j N (DFrac.own r) h) (claimOut j N (DFrac.own r) h ent c)
      (fun o => Ld (namesOut h ent c o)))

/-- The probe's steps on `J`: they write only `.touch`. -/
def touchOk (J : Ino) : NamesH → (Nat → LogEntry) → Ents → Prop :=
  fun h ent c => (∀ s b, (ent s).op.Writes J b → b = go!".touch") ∧ ∀ b, b ≠ go!".touch" → c !! b = h.cur !! b

/-- The claim `(j, N)`'s history after a `mkdir` of `J` at `b` (`mkOut`'s). -/
def mkNames (j : Ino) (b : GoString) (h : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => h
  | some (x, s, J) => h.log x (mkEnt j b J s) (<[b := .dir J]> h.cur)

/-- (hNS H7, N2) **The `mkdir` of `b` in `j`, lent**: the fraction `r` of `(j, N)` given at the step and taken back at
the outcome, with the new directory's whole claim (`mkNewN`, N2-os); the lender keeps half of it and gives code the other
half with its state `LdJ`; and a lender of every directory's other half for the probe (`touchOk`). -/
def osNamesLendMk (j : Ino) (N : NameSet) (r : Qp) (b : GoString) (Ld : NamesH → IProp GF)
    (LdJ : Ino → NamesH → IProp GF) : IProp GF :=
  iprop((□ ∀ h : NamesH, Ld h -∗
      osAUnc (osNames j N (DFrac.own r) h) (fun o => mkOutN j N b h (DFrac.own r) o ∗ mkNew o)
        (fun o => Ld (mkNames j b h o) ∗ mkHalf o LdJ)) ∗
    □ ∀ J : Ino, osNamesLend J (.except []) (1 : Qp).half (touchOk J) (LdJ J))

/-- Code's half of a new directory's claim, with the lender's state. -/
def mkHalf (LdJ : Ino → NamesH → IProp GF) : Option (Nat × Nat × Ino) → IProp GF
  | none => iprop(emp)
  | some (x, _, J) => iprop(∃ hJ : NamesH, osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗
      ⌜hJ.cur = ∅ ∧ hJ.next = x + 1⌝)
```
(`mkOutN j N b h dq` is `Mkdir`'s `mkOut` at the name set `N`, N2-os item 2.)

### `fileutil.TouchDirAll.spec` (`Spec/.../fileutil/TouchDirAll.lean`): one spec, `specExisting` folded in
```lean
/-- Where `TouchDirAll(lg, d)` starts: `d` the absent name `name` of the directory `jp` at `parent` (a `mkdir`, then
the probe in the new directory), or the existing directory `J` (the probe only). -/
inductive TouchAt | absent (jp : Ino) (parent name : GoString) | dir (J : Ino)

/-- The directory whose claim the call writes first, and the path the caller holds a spine to. -/
def TouchAt.ino : TouchAt → Ino | .absent jp _ _ => jp | .dir J => J
def TouchAt.base (d : GoString) : TouchAt → GoString | .absent _ parent _ => parent | .dir _ => d

/-- **`TouchDirAll(lg, d)`** (FU/fileutil.go:49-85; see the file header for the Go walk). The caller holds a spine to
`t.base d`, its call permission (whole for a `mkdir`), code's fraction `q` of the claim `(t.ino, N)` at history `h`, and
a lender of the rest:
* `.absent jp parent name`: `d = parent/name`, `name ∈ N` absent; the lender lends the `mkdir` (`osNamesLendMk`) and the
  probe in the new directory. On success `name` holds a new directory `J`, code's half of its claim (`.touch` naming
  nothing) and the lender's state, every entry of `J` but `.touch`'s and `name`'s entry committed (`osCommitLb n`). On
  an error, `name` holds nothing, or a directory of files, code's half of its claim with the lender's state and its
  `.touch` (`tmpSubQ`, the old `tmpDirH`'s `tmpSub` at half).
* `.dir J`: `.touch ∈ N`, holding nothing or a leftover probe file (`WalFs.tmpEnt`); the lender lends the probe's steps
  (`touchOk J`). On success `.touch` names nothing; on an error, nothing or the probe file; no other name changes.
(hNS H7, N2, 2026-12-08; coordinator-E #84 7503842210: one spec, `specExisting` folded in.) The old statements are its
instances with the lender owning the other half (`TouchDirAll.spec_own`, `TouchDirAll.specExisting_own`). -/
abbrev fileutil.TouchDirAll.spec : Prop :=
  ∀ (lg : Loc) (R : Roots) (d : GoString) (t : TouchAt) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp)
    (h : NamesH) (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d.length < 2 ^ 60 → q + r = 1 →
  (match t with
   | .absent _ parent name => d = child parent name ∧ NameOk name ∧ N.Mem name ∧ h.cur !! name = none
   | .dir _ => N.Mem go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
      osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ => qc) ∗
      osNames t.ino N (DFrac.own q) h ∗ Ld h ∗
      (match t with
       | .absent jp _ name => osNamesLendMk jp N r name Ld LdJ
       | .dir J => osNamesLend J N r (touchOk J) Ld ∗ WalFs.tmpEnt (h.cur !! go!".touch")) }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R (t.base d) dq t.ino ∗
      osCallPerm (callKey R (t.base d)) (match t with | .absent .. => 1 | .dir _ => qc) ∗
      ∃ h' : NamesH, osNames t.ino N (DFrac.own q) h' ∗ Ld h' ∗
      (match t with
       | .absent _ _ name =>
          (⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ ⌜∀ b, b ≠ name → h'.cur !! b = h.cur !! b⌝ ∗
            tmpSubQ LdJ (h'.cur !! name)) ∨
          (⌜err = interface.nil⌝ ∗ ∃ (hJ : NamesH) (J : Ino) (n : Nat),
            ⌜h'.cur !! name = some (.dir J) ∧ (∀ b, b ≠ name → h'.cur !! b = h.cur !! b) ∧ h'.next ≤ n ∧
              hJ.cur = ∅ ∧ ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
            osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗ osCommitLb n)
       | .dir _ =>
          WalFs.tmpEnt (h'.cur !! go!".touch") ∗
          ⌜(err = interface.nil → h'.cur !! go!".touch" = none) ∧
            ∀ b, b ≠ go!".touch" → h'.cur !! b = h.cur !! b⌝) }}
```
with
```lean
/-- What the absent name holds after an error: nothing, or a directory of files, code's half of its claim with the
lender's state and its `.touch` (`tmpSub` of `TmpDir.lean` at half). -/
def tmpSubQ (LdJ : Ino → NamesH → IProp GF) : Option Node → IProp GF
  | none => iprop(emp)
  | some (.file _) => iprop(False)
  | some (.dir J) => iprop(∃ hJ : NamesH, ⌜FilesOnly hJ.cur⌝ ∗ osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗
      LdJ J hJ ∗ WalFs.tmpEnt (hJ.cur !! go!".touch"))
```
- **The old statements are corollaries:**
  - `TouchDirAll.spec_own` (`.absent`, `N := .only [name]`): the lender owns the other halves. `tmpSubQ` with the
    other half owned is `tmpSub`, and the claims join to `tmpDirH`/`own 1`.
  - `specExisting_own` (`.dir`, `N := .only [.touch]`).

  Their users move to them unchanged: `CreateDirAll.wp_proof` (`TouchDirAll.lean:380-386`, the error arm's `tmpDirH`
  with `tmpEnt`) and so the WAL's `Create`; `BootParts`, `BootFsLaws`, `bootFsTouchData`, `BootRestartFs`/`Parts`,
  `BootBackendExistFree`, `bootstrapRestartBranch`, `InvBoot`, `WalAreaFresh`, the WAL `Link`.
- **The `.absent` success post halves the new directory.** The old success post gave `osNames J (.except []) 1 hJ`;
  the corollary rebuilds it from code's half and the lender's.
- **Proof:** `TouchDirAll.lean` (470 lines) and `TouchDirAllExisting.lean` (318 lines) merge over the N2-os chain.
  The probe can no longer split `J`'s claim into `.only [.touch]` (`osNames_split` needs the whole claim, and code has
  half), so it runs `IsDirWriteable` at `(J, .except [])` lent (N2-os item 5). Estimate: 500-800 lines, mostly moved.

### N2-os: the chain the lent `TouchDirAll` needs (all this repository's, proved over the file extension; each a spec change with reproof)

`TouchDirAll` → `os.Stat` (the climb), `os.MkdirAll.specS` → `os.Mkdir.specS` → `wp_osMkdirS`, then
`IsDirWriteable.specFile` → `os.WriteFile`/`os.Remove` (lent `N` forms exist: `specEmptySncN`, `specFileSncNFmt`).
In order:

1. **`wp_osMkdirS` (`GooseLang/Ext/Fs/TreeShared.lean:369`, `wp_osMkdirS'` in `TreeSharedMeta.lean:863`) at any `N`.**
   - Before: `osNames j (.only [b]) (DFrac.own 1) h -∗ … (… osNames j (.only [b]) 1 (h.log …) ∗ ∃ hJ, osNames J (.except []) 1 hJ …)`.
   - After: `N.Mem b →` with `osNames j N (DFrac.own 1) h` and the result at `N` with `restrictN N (<[b := .dir J]> h.cur)`.
   - Proof: `wp_osMkdirSGen` already takes the claim as a parameter of the step's update. Only the key and the names'
     restriction change, as `os.Remove`'s `N` forms did (`rmFileOutN`).
   - Estimate: 50-100 lines (a generalization of `wp_osMkdirS'`).
2. **`os.Mkdir.specS` and `.specSnc` (`Spec/os/Mkdir.lean`) at `N`, with the new claim in the update.**
   - Before: `.only [b]`; the update's outcome `mkOut j b h (own r)`; `mkNew o` in the post.
   - After: `N.Mem b`; the update's outcome `fun o => mkOutN j N b h (own r) o ∗ mkNew o`; the post without `mkNew`.
     The caller's update hands it on: `Q o` holds it, or what the caller's update keeps of it.
   - `mkOutN j N b h dq` is `mkOut` with `osNames j N dq (h.log x (mkEnt j b J s) (restrictN N (<[b := .dir J]> h.cur)))`.
   - Proof: `Proof/os/Mkdir.lean` (172 lines) and `MkdirParts.lean` (243): the minted claim moves from the post into
     the update's commit, which happens in the same step's fupd.
   - Callers: `MkdirAll`'s proof (item 3), `CreateDirAll`'s through it.
   - Estimate: 100-150 lines changed.
3. **`os.MkdirAll.specS` (`Spec/os/MkdirAll.lean`) crash-aware and at `N`.**
   - Before: `osAU (osNames j (.only [b]) (own r) h) (mkOut j b h (own r)) Q`, `mkNew o` in the post.
   - After: `osAUnc (osNames j N (own r) h) (fun o => mkOutN j N b h (own r) o ∗ mkNew o) Q`, `N.Mem b`, no `mkNew` in
     the post.
   - Its proof (`MkdirAll.lean` 238, `MkdirAllParts.lean` 512, `MkdirAllDir.lean` 223) runs `MkdirAll`'s `Stat`,
     its parent recursion, which `TouchDirAll`'s climb makes trivial (the parent exists), and `Mkdir`. The update is
     passed to `Mkdir.specSnc` (item 2) instead of `specS`; `osAU` to `osAUnc` is the `osAU_osAUnc` direction, which
     the client now gives. Its `Lstat` on the existing-name race arm reads the claim at `N`.
   - `os.MkdirAll.specDirS` (`MkdirAllDir.lean`) is unchanged: it is the existing-directory case, and nothing lent
     reaches it.
   - **New work; estimate 250-400 lines** (most of `MkdirAllParts` restated at `N`, the update threaded through).
4. **`os.Stat`'s absent case (`os.Stat.wp_absentS`, `TouchDirAll.lean:73`) at `N`.** It already takes `N` and any
   fraction (`.only [name]` is the caller's choice). No spec change: `TouchDirAll`'s climb calls it at `(jp, N)`,
   code's `q`.
5. **`fileutil.IsDirWriteable.specFile` at `(J, N)`, lent.**
   - Before: `osNames J (.only [.touch]) (own 1) hJ`.
   - After: code's `q` of `(J, N)`, `.touch ∈ N`, and `osNamesLend J N r (touchOk J) Ld`; post at `Ld hJ'`.
   - Proof: the WAL's lent probe (`IsDirWriteable.specWal`, proved over `os.WriteFile.specEmptySncN` and
     `os.Remove.specFileSncNFmt`, 2026-12-04) already has this shape over the WAL invariant's lender. Here the lender
     is `osNamesLend`.
   - The old statement is the instance `N := .only [.touch]` (`IsDirWriteable.specFile_own`).
   - Estimate: 150-250 lines (the `specWal` proof's steps at a generic lender).

Total for N2 with N2-os: about 1.1-1.9k lines, the largest piece of H7 after N4.

### `bootstrapSnapshot.spec` (`Spec/.../etcdserver/bootstrapSnapshot.lean`), generalized in place: `.restart` and `.lent`

```lean
/-- (hNS H7, N2, 2026-12-08) `bootstrapSnapshot`'s modes: a restart (the snapshot directory's handle at `γd img Rm`),
or a first start that holds code's fraction `q` of the member directory `jm`'s claim at history `hm` and, when `snap`
is already a directory `js` (`sn = some (js, hs)`), of its claim at `hs`; the rest lent (`Ld`, `LdJ`). The old first
start (`fresh = true`) is `.lent` with the lender owning the other halves (`bootstrapSnapshot.spec_fresh`). -/
inductive BootSnapMode (GF : BundledGFunctors)
  | restart (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
  | lent (R : Fs.Roots) (jm : Fs.Ino) (dqm : DFrac) (hm : Fs.NamesH) (sn : Option (Fs.Ino × Fs.NamesH))
      (q r : Qp) (Ld : Fs.NamesH → IProp GF) (LdJ : Fs.Ino → Fs.NamesH → IProp GF)

/-- The snapshot directory before the call: absent, or the directory `js` of a first start's leftovers (only `.touch`
and `db`, `db` nothing or a file), code's fraction of its claim with the lender's state and the probe file. -/
def bootSnapPre (q : Qp) (hm : Fs.NamesH) (LdJ : Fs.Ino → Fs.NamesH → IProp GF) :
    Option (Fs.Ino × Fs.NamesH) → IProp GF
  | none => iprop(⌜hm.cur !! go!"snap" = none⌝)
  | some (js, hs) => iprop(⌜hm.cur !! go!"snap" = some (.dir js) ∧
        (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osNames js (.except []) (DFrac.own q) hs ∗ LdJ js hs ∗ WalFs.tmpEnt (hs.cur !! go!".touch"))

/-- `db` in the snapshot directory after the call: as it was (`sn`), absent in a new one. -/
def bootSnapDb (hs : Fs.NamesH) : Option (Fs.Ino × Fs.NamesH) → Prop
  | none => hs.cur !! go!"db" = none
  | some (_, hs0) => hs.cur !! go!"db" = hs0.cur !! go!"db"

abbrev bootstrapSnapshot.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : BootSnapMode GF),
  cfg.DataDir'.length < 2 ^ 60 →
  (match m with | .lent .. => Fs.DirFits cfg.DataDir' | .restart .. => True) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (match m with
       | .restart γd img Rm =>
          (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm ∨
            snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm) ∗ backend.onFs Fs.osAboveInv
       | .lent R jm dqm hm sn q r Ld LdJ =>
          backend.onFs iprop(⌜q + r = 1 ∧
              (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ hm.cur !! go!".touch" = none⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) dqm jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.except []) (DFrac.own q) hm ∗ Ld hm ∗
            osNamesLendMk jm (.except []) r go!"snap" Ld LdJ ∗ bootSnapPre q hm LdJ sn)) }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      (match m with
       | .restart γd img Rm => snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm
       | .lent R jm dqm hm sn q r Ld LdJ =>
          backend.onFs iprop(∃ (hm' : Fs.NamesH) (js : Fs.Ino) (hs : Fs.NamesH) (n : Nat),
            ⌜hm'.cur !! go!"snap" = some (.dir js) ∧ (∀ b, b ≠ go!"snap" → hm'.cur !! b = hm.cur !! b) ∧
              (∀ p, sn = some p → js = p.1) ∧ hm'.next ≤ n ∧
              hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
              bootSnapDb hs sn⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) dqm jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.except []) (DFrac.own q) hm' ∗ Ld hm' ∗
            Fs.osNames js (.except []) (DFrac.own q) hs ∗ LdJ js hs ∗ Fs.osCommitLb n)) }}
```
- `osCommitLb n` with `hm'.next ≤ n`: `snap`'s entry in `jm` is committed (`TouchDirAll`'s parent sync), so every
  crash finds `snap`, which the slot's `dataLeftH` needs once `db` may be in it.

- **Why it is true of Go.** `TouchDirAll(SnapDir)` (`:243`) is `TouchDirAll.spec` at `.absent jm member "snap"` or
  `.dir js`. On an error, `lg.Fatal` does not return, so there is no error arm. The three `RemoveMatchFile`s
  (`:251-282`) list `js` at code's fraction (a read: no lender needed). They match nothing: the names are only
  `.touch` (already none after the probe) and `db`, and no prefix `tmp`/`db.tmp` or suffix `.snap` matches. `snap.New`
  is as before.
- **`.fresh` is an instance of `.lent`** (`bootstrapSnapshot.spec_fresh`, the old `fresh = true` statement): take
  `bootFs.dirFresh member`'s whole `(jm, .except [])` claim as `q = r = ½` with the lender owning the other half and
  `snap` absent. The post's halves join, and the corollary's ghost steps (`osNames_split` at the whole claims, under
  `osSharedInv`) give `snapFreeAll`, `backend.fileFree`, `snap.snapDirOwn` and, with `bootFs.dataLeft`, `srvRestartDirs`
  (the restart `.touch` claims). These are the same splits the current proof does inside. The spec has two modes and
  no third.

## N3. `removeBackendDurably.spec` (new: `Spec/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`) (rev. 2)

Deltas:
- Both arms are now under `FsNoErrOn`, which fixes the two cases E found false.
  - **Absent `db`, errno `EIO`:** Go returns the error. Rev. 1 said `err = nil`.
  - **Present `db`, a failed unlink reporting `ENOENT`:** Go returns `nil` with `db` still there. Rev. 1 demanded
    `osCommitLb n`.
- The commit is conjoined under `FsNoErrOn`.
- The absent arm's durability now has its source: the claim's history (below).

Go (`bootstrap.go:288-306`): `os.Remove(cfg.BackendPath())`.
- If the error `Is` `os.ErrNotExist` (any `ENOENT`, `bootstrap.go:290-294`), it returns `nil`.
- Otherwise it returns the error.
- Then `OpenDir(snap)`, `Fsync`, a log line, and `Close`'s error.

`os.Remove.specAbsentS` leaves the errno open (`Spec/os/RemoveAbsentS.lean:10-13,45`), and only `FsNoErrOn` pins it to
`ENOENT`.
```lean
/-- The paths whose I/O `removeBackendDurably` does: the backend file and its directory. -/
def backendPathsOf (dd : GoString) : GoString → Prop :=
  fun p => p = config.backendPathOf dd ∨ p = config.snapDirOf dd

/-- **`removeBackendDurably(cfg)`** (bootstrap.go:288-306): the name `db` of the snapshot directory `J` removed and the
removal made durable by the directory's fsync, over the claim `(J, N)` (`N ∋ db`) of which code holds `q`, the rest
lent for the unlink. If `db` names nothing, nothing changes. If it names the file `i`, the unlink's outcome is
`os.Remove`'s (`rmFileOutN`). Under no I/O error on the backend path and the directory (`FsNoErrOn`), no error, and
a done unlink is committed (`osCommitLb n`, its index below `n`), so no later crash finds `db`. Without that, any
outcome Go allows: an error, or `nil` after a failed unlink that reported `ENOENT`. An error is one `fmt` formats.
(hNS H7, N3, rev. 2, coordinator-E #84 7503842210.) -/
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
      ⌜err = interface.nil ∨ ¬ FsNoErrOn (backendPathsOf cfg.DataDir')⌝ ∗
      ((⌜h.cur !! go!"db" = none⌝ ∗ osNames J N (DFrac.own q) h) ∨
       ∃ (i : Ino) (o : Option (Nat × Nat)), ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ Q o ∗
         rmFileOutN J N go!"db" i h (DFrac.own q) o ∗
         (⌜FsNoErrOn (backendPathsOf cfg.DataDir')⌝ -∗ ∃ n : Nat, osCommitLb n ∗ ⌜∃ x s, o = some (x, s) ∧ x < n⌝))) }}
```
- **Proof:**
  - The absent case is `os.Remove.specAbsentS`. Its errno is `ENOENT` under `FsNoErrOn`, so `nil`; otherwise anything.
  - The present case is `os.Remove.specFileSncNFmt`. Under `FsNoErrOn` the unlink is done (`o = some _`). Without
    it the outcome is `rmFileOutN`'s at any errno, and `errors.Is(…, ErrNotExist)` may map a failure to `nil`. The
    post allows that (`¬ FsNoErrOn`, no commit).
  - Then `fileutil.OpenDir`, `Fsync` (its commit bound: under `FsNoErrOn` it succeeds and gives `osCommitLb n` past
    the unlink's index), `Close` and `zap`. The wand is proved after the `Fsync`, case by case on its result.
- **Where the durability comes from.**
  - **Present arm:** the `Fsync`'s `osCommitLb n` under `FsNoErrOn`. N8's `blank` flip uses it. The slot's `db` row
    `dbKeepF js hs n blank` moves its bound past the unlink, so every crash keeping the claim's entries below `n`
    finds no `db` (`dbTie` over `hs.valAfter`), and `dbStOk false` holds.
  - **Absent arm:** Go returns before any fsync, and needs none. With no entry of the claim's history writing `db`
    (`∀ xe ∈ hs.ents, ¬ xe.2.1.op.Writes js db`) and `hs.cur !! db = none`, every crash image lacks `db`:
    `hs.valAfter js K db = hs.cur !! db = none` for every `K` (a pure lemma, `valAfter_of_noWrites`, in `TreeShared`'s
    vocabulary).
  - So the flip's absent case needs the slot's row to carry `dbNoWrites js hs` while `blank = true` and `db` is
    absent. It is true at the first start: `snap` is new (its claim's first entry is the `mkdir`), or a leftover in
    which nothing of this generation wrote `db` (no backend opened yet). This is an **obligation on H7's slot rows
    (Q-D, item 3 below)**, not on N3: `dataKeepF`'s `js` row gains the conjunct `⌜hs.cur !! db = none → dbNoWrites js
    hs⌝`.
- The lender is the slot: the half of `(js, .except [])` (`dataSubRow false`), with the `db` row carried to the new
  history. `dbTie` holds across the unlink: a crash that keeps the entry finds no `db`; one that drops it finds the
  old file, whose state the row keeps.

## N6. `wal.Create.specSrv`, and the layer-1 `wal.Create.spec` changes it needs (rev. 2)

Deltas:
- The four layer-1 changes are stated. `specSrv` stays a future corollary of layer 1 (L5, #15) and not an
  independent second spec.
- The success update is at `pdir.Close`'s success, the last step that can fail (`wal.go:279-283`).
- The Q-D obligation gains the crash between that update and `Create`'s return.

### Layer 1: `wal.Create.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Create.lean`), in place

Before (`Create.lean:104-125`):
- `i : Nat` is fixed by the caller.
- One plain `AU <{ ∃∃ o, walDirIsI dir i o ∗ ⌜Pv o⌝ }> <{ walDiskAtI dir i (walDurFresh md), COMM Q }>`, committed at
  the rename.
- `walCleanI dir i` only in the posts.
- No hook at the end.

After:
```lean
abbrev wal.Create.spec (P : WalPbIn GF) (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (mp : GoSlice) (md : List w8) (qp : Qp)
    (Q1 : Nat → IProp GF) (Q2 : Nat → IProp GF) (Pv : Option WalDur → Prop),
  InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r → mp ≠ slice.nil →
  md.length < 2 ^ 41 → md ≠ [] → WalMarshalCreateOk Mr →
  FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ md ∗ WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
      walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      walCreateU dir md Pv Q1 ∗ walCreateEnd dir md Q1 Q2 }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir))
      (Val #mp))
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
      ((⌜err = interface.nil⌝ ∗ ∃ i, Q2 i ∗ walOpenWFI P Mr w dir i ∗ WalFs.walNamed dir i ∗
          WalFs.walLenLb w dir i 0 ∗ WalFs.walSyncedLb dir i 0 ∗ WalFs.walPurgeW w dir ∗
          osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i) ∨
        -- before the rename: both updates back
        (⌜err ≠ interface.nil⌝ ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
          walCreateU dir md Pv Q1 ∗ walCreateEnd dir md Q1 Q2) ∨
        -- after the rename, `Close` failed or not reached: the end update back, unused
        (⌜err ≠ interface.nil⌝ ∗ ∃ i, Q1 i ∗ walCreateEnd dir md Q1 Q2 ∗
          osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i)) }}
```
with (defs, `storage/wal/CreateU.lean`, new):
```lean
/-- `Create`'s rename (`wal.go:227`), crash-aware: the incarnation chosen at the step (`∃∃ i`); the fresh WAL, clean
(`walCleanI` minted at the commit). -/
def walCreateU (dir : GoString) (md : List w8) (Pv : Option WalDur → Prop) (Q1 : Nat → IProp GF) : IProp GF :=
  iprop(notCrashed -∗ AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI dir i o ∗ ⌜Pv o⌝ }> @ walAuMask, ∅
    <{ WalFs.walDiskAtI dir i (walDurFresh md) ∗ WalFs.walCleanI dir i, COMM notCrashed ∗ Q1 i }>)

/-- `Create`'s last step that can fail, `pdir.Close`'s success (`wal.go:279-283`), crash-aware: the fresh WAL, named
(the parent's `Fsync`), unchanged; the client's commit point. -/
def walCreateEnd (dir : GoString) (md : List w8) (Q1 Q2 : Nat → IProp GF) : IProp GF :=
  iprop(∀ i : Nat, Q1 i -∗ WalFs.walNamed dir i -∗ notCrashed -∗
    AU <{ WalFs.walDiskAtI dir i (walDurFresh md) }> @ walAuMask, ∅
      <{ WalFs.walDiskAtI dir i (walDurFresh md), COMM notCrashed ∗ Q2 i }>)
```
- **What changes, item by item** (E's list):
  1. `i` moves inside the rename update (`∃∃ i`): the slot, not code, knows the incarnation.
  2. Both updates are crash-aware (`notCrashed -∗ AU … COMM notCrashed ∗ …`, as N8's).
  3. `walCleanI dir i` is minted at the rename's commit, not only in the posts (it is persistent, so the posts keep
     it).
  4. A second update, `walCreateEnd`, at `pdir.Close`'s success. If `Close` fails, the deferred `cleanupWAL` runs, and
     the error post hands the update back unused.
- **Old statement:** `wal.Create.spec_plain` is a corollary, at `Q1 _ := Q` and `Q2 := Q1`. The `i` is fixed by the caller's `walDirIsI dir i` (an AU of a fixed `i` instantiates
  the `∃∃ i`, with `Q1 i'` carrying `⌜i' = i⌝`), and `walCreateEnd` is introduced as the identity update (it hands
  `Q1 i` back as `Q2 i`). Its users are unchanged: `WalAreaFresh`'s `wal.Create.specFresh` proof,
  `walfs`'s `wp_Create`, the WAL `Link`.
- **Proof** (`Proof/.../storage/wal/Create*.lean`):
  - The rename's step already runs the AU inside the WAL invariant (`walTmp_osAUnc`). It now runs it crash-aware and
    mints `walCleanI` there; today the proof mints it right after, from the same step's resources.
  - `pdir.Close` is `fileutil`'s `File.Close` on a directory handle. Its success step gets `walCreateEnd`'s AU in its
    update (`os.File.Close.specU`, the update form the WAL's own `Close`s use).
  - Estimate: 150-300 lines changed.

### Layer 2: `wal.Create.specSrv` (`Spec/.../storage/wal/CreateSrv.lean`), generalized in place

Unchanged from rev. 1 but for the success update's place. It is now layer 1's `walCreateEnd`, lifted: given `Q1 i`
and `walNamed`, `walDiskAtI dir i (walDurFresh md)` becomes `walHistH h [] true` at `pdir.Close`'s success. The lift
(L5, #15) builds `h`'s history ghost at that step (`walHistH` is `walDiskAtI` with the ghost and `walNamed`).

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
        -- the rename (`wal.go:227`; layer 1's `walCreateU`): no WAL, or `Exist`'s `false`, becomes the fresh WAL, clean
        (notCrashed -∗ AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜wal.ExistFalseOk o⌝ }>
            @ walAuMask, ∅
          <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) ∗ WalFs.walCleanI a.dir i,
             COMM notCrashed ∗ Q1 i }>) ∗
        -- `pdir.Close`'s success (`wal.go:279-283`; layer 1's `walCreateEnd`, lifted): the fresh WAL becomes the
        -- opened WAL's history handle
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
- `walAreaFreshAK a dir` (new, `storage/WalAreaFresh.lean`) is `walAreaFreshA a dir` without `WalFs.walCrashTok` and
  `WalFs.walAbsent a.dir`. It satisfies `walAreaFreshA a dir ⊣⊢ walAreaFreshAK a dir ∗ walCrashTok ∗ walAbsent a.dir`
  and `walAreaFreshK dir ⊣⊢ ∃ a, walAreaFreshAK a dir`.
- **`specSrv`'s errors:** there are none. Under `walAreaFreshA`'s `FsNoErrOn`, layer 1's error posts are refuted.
- **The old statement is a corollary** (`wal.Create.specSrv_fresh`, for today's users: `bootstrapNewWAL`'s proof).
  - Take `Q1 i := walDiskAtI … ∗ walCleanI …` (the client owns the directory: `walAbsent` is
    `∃ i, walDirIsI a.dir i none`) and `Q2 h := walHistH h [] true ∗ walCrashTok (W := a.W)`.
  - `walOpenedH` is `walOpen ∗ walHistH ∗ ⌜walFoldChkFrom walFresh [] = some walFresh⌝ ∗ walMetaIs ∗ ⌜h.dir = dir⌝`.
  - The AUs are introduced from owned resources, with the `notCrashed` passed through.
- **`specSrv` stays an open Link hypothesis (`h_wal_Create_Srv`)**, as today, until L5 (#15) proves it from layer 1.
  After the layer-1 changes above, that proof is a lift, with no second proof of `Create`.

### H7's Q-D obligations (on the slot's crash law and the commits; in the composition, not in N1-N8)
1. **The `γc` tie across the flip.** At `walCreateEnd`'s lifted commit, the slot's row moves from `walNoSaveF`'s first
   arm (`walDirIsI`) to its second (`walHistH h [] true`), `blank` flips, and `γc` is shot and (O2) applied. The row's
   `γc` tie must hold on both sides.
2. **A crash after the success update but before `Create` returns** (between `pdir.Close`'s step and
   `return w, nil`, `wal.go:286`). The slot holds `walHistH h [] true` with `blank` flipped, and code never got `w`.
   The slot's crash law must cover it: `walNoSaveF`'s second arm under a crash gives the next generation `Exist`'s
   view of a fresh, named, clean WAL with nothing saved (`walHistH`'s crash image: `walDiskAtI` of `walDurFresh`,
   named, `walCleanI`). That is the restart's `walNoSaveF` first arm at `ic + 1`, the same image as a crash just
   after the rename with the parent synced. The slot's `.first` crash rule must therefore accept the second arm with
   no handle in code, and it does not depend on `w`. The `.first`-phase crash lemma (`srvKeepInv_crash`) gets that
   case.
3. **N3's absent arm:** `dataKeepF`'s `js` row carries `⌜hs.cur !! db = none → dbNoWrites js hs⌝`. It is
   established where `snap` is made or found (`bootstrapSnapshot`'s `.lent` post: a new `snap` has only the `mkdir`
   in its history; a leftover's `db` is unwritten in this generation, as no backend is open), and kept by every row
   step until the backend's open.

## N8. `wal.Discard.spec` (`Spec/.../storage/wal/Discard.lean`): the two updates crash-aware, in place

Its two `AU`s (`walDiskAtI dir ic d` → `{ d with named := false }` at the rename aside; → `walAbsentI dir (ic + 2)`
at the removal) are plain. H7's commits open the slot, which needs `notCrashed` (`srvKeepInv_acc`), so plain AUs
cannot be used. After: each `AU <{…}> … <{…, COMM Q}>` becomes `notCrashed -∗ AU <{…}> … <{…, COMM notCrashed ∗ Q}>`,
in the pre and in the error arms that hand them back. It is proved (WAL package); the proof passes the step's
`notCrashed` as `Unsaved`'s and `Exist`'s do. Its users today are in the WAL package (`DiscardR.lean`, `DiscardCrash.lean`, the
WAL `Link`); each wraps its AUs as `fun _ => AU` (an AU given the token it ignores). The slot's `blank` flips back to `false` at the second commit, the `db` name's
absence durable by N3's post (its `osCommitLb n`, or the claim's history when `db` was absent: N3, "durability").
**OK as written (coordinator-E #84 7503842210).**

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
