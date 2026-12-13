# hNS H7: the callee spec texts (N1, N2, N2-os, N3, N6, N8) and T3 — revision 5, for coordinator-E's delta review

H7 lead (zeldovich-proving-3, N3), 2026-12-08. Branch `nomode-n3-h7/2026-12-08` (worktree
`/shared/etcd-grove-wt/nomode-n3-h7`).
- T1 and T2 are on the branch (`0764fa03c0`). T3 is in Lean on it (`1f29e19d6e`, §T3; its axiom review #90 is pinned
  to `a11b5e5f6b`, so commits on top stay notes-only until it ends).
- Revision 5 answers coordinator-E's delta review of rev. 4 (#84 7505085606). Rev. 4 answered #84 7504721482. Rev. 3 answered #84 7504372591, and
  rev. 2 answered #84 7503842210.
- Fixed as of rev. 4: N6-b, F5's hardware claim and the alignment argument, `ENOTDIR`, Q-D (i) in substance. Fixed
  as of rev. 3: N6-a, `bootstrapSnapshot`, the N1 docstring and step 3, N3-a, N3-c, N2-a, N2-b. Sound since
  rev. 2: N8, and N2-os items 1, 2 and 4.
- Each section lists its newest deltas first.
- None of N1-N8 is in Lean yet. The ledger entries are in `notes/specs-only/ledger.md` (2026-12-08, "hNS H7 …",
  marked by revision).

Go = `.lake/go-src/etcd.proph/server/`.

Summary of revision 5:
- **N3-b (blocking):** the row's conjunct is `dbDurOk js hs n blank := dbWritesBelow js hs n ∨ (blank = true ∧
  dbUnlinksAbove js hs n)`. The second disjunct covers N3's unlink until its `Fsync` raises `n`. N8's flip takes the
  first disjunct, from N3's post (`x < n'`).
- **Q-D (i):** H7's scope is the slot's `.first` phase, which lasts until the first image's commit (`srvFirstPend`,
  `SrvKeep.lean:323-334`, the fresh flag pinning `[]`; `MemberFirstFT.lean:85-95`). `RecordSnapshotDrop`
  (`bootstrap.go:854`) is added to the restart-path writes. Citations: `bootstrap.go:842-843`, `wal.go:758`.
- **Q-D (ii):** it points to the new STATUS open item "WT-1 … route open" (owner etcd-grove-03), with no obligation of
  its own.
- **N6:**
  - `b` is dropped: `walCreateEnd`'s AU is `<{ emp }> <{ emp, COMM … }>`. The lift opens its client's update for
    `walDiskAtI`, which makes both proofs simpler.
  - `wal.Create.specFresh` is deleted in H7's change. Its one user, `WalTester`'s `Boot`/`BootAu`, moves to the
    canonical spec, and the Link is regenerated.
- **`osNamesLend_own`:** stated as `⊢ osNamesLend j N r Ok (fun h' => osNames j N (own r) h')`.
- **`specWal`'s callers:** `bootstrapWalDirWriteable.lean:61` and `RestartWalProbeLent.lean:216` (hypotheses), the
  proof `IsDirWriteableWal.lean:247`, and the WAL `Link` (generated). `BrokenAu` names it in docstrings only.
- **W1 docstring:** the replacement text is in the ledger entry.
- **WT-1 notes:**
  - `nonissues/etcd-wal-torn-type-byte-unbootable.md` is corrected: `Logger.Panic`, not "exits". The indexes are
    regenerated. (Superseded 2026-12-08: etcd-grove-03's Go test, #84 7505444725, found `Logger.Fatal`, exit 1, and
    no `Panic`; the nonissue now says so, coordinator-E 7505465117.)
  - The STATUS open item is added.

Summary of revision 4 (for the record):
- **N6-b:** `walCreateEnd`'s atomic pre is optional (`∃∃ b : Bool, if b then walDiskAtI … else emp`).
  `wal.Create.specFresh`'s proof instantiates the canonical spec at `b = false`, and its statement is shown
  unchanged, arm by arm. `specSrv`'s lift takes `b = true`.
- **Q-D item 4, restated:**
  - (i) In H7's scope no WAL write happens before `bootstrap` returns. The first `Save`/`SaveSnapshot` is in the
    served phase, so the incarnation is clean, and `walCleanI_not_torn` excludes `walTornI`: WT-1's own exclusion,
    reused.
  - (ii) Elsewhere the end is `openWALFromSnapshot`'s `Logger.Fatal` (an exit), WT-1 included (Go test, #84
    7505444725); the restart proof must show the crashed case reaches it, not `recoverSnapshot`'s `Panic`. That is
    recorded for its owner.
  - (iii) "First `Save`" is widened to "first `Save`/`SaveSnapshot`", out of H7's scope.
  - Rev. 3's "last frame" claim is dropped.
- **F5:** the hardware claim is dropped (the stock-ext4 configuration can tear mid-sector), and the nonissues are cited. The W1
  docstring's "frame spanning a sector boundary" contradicts the frame alignment: noted, with the fix ready, to land
  with H7's first Lean change.
- **N3-b:**
  - One conjunct, `dbWritesBelow js hs n`, in `dataDbRow`'s `false` arm.
  - `osCommitLb n` comes from `dataKeepF` (`SrvKeep.lean:221`).
  - It is needed only while `e = false`, before the backend's move, so a conjunct on `hs` is enough.
- **Adapter corollaries removed:** there is no `_own`/`_fresh`/`_plain`/`specSrv_fresh` spec.
  - Every caller calls the canonical spec, in H7's change. The listed callers are migrated there, with glue as
    private lemmas, plus the vocabulary lemmas `osNamesLend_own`/`osNamesLendMk_own`.
  - `specExisting`, `specFile` and the WAL's `IsDirWriteable.specWal` are deleted.
- **Wording:** Go keeps `unlink`'s errno when `rmdir` fails with `ENOTDIR`, and `rmdir`'s otherwise.

Summary of revision 3 (for the record):
- **N6:**
  - `walCreateEnd` quantifies over `i` and the handle `w` (`Q2 : Nat → Loc → IProp GF`), with the lower bounds
    known then. So the `specSrv` lift can choose `h.w = w`.
  - The rename update is any `U` that yields `walCreateU`, and the error before the rename hands `U` back. So
    `spec_plain` is exactly the old statement, and the exported `wal.Create.specFresh` does not change.
- **`bootstrapSnapshot` `.lent`:** `js`'s claim is at `(1 : Qp).half` in `bootSnapPre` and in the post, matching its
  lender. The member spine is at `own qm`.
- **N1:**
  - The wand covers only a WAL no `Save` touched. The torn-tail plan is dropped, and step 3 cites W1's no-collision
    clause.
  - The torn first `Save` goes to the composition (N6's Q-D item 4: `uerr ≠ nil` keeps the WAL; check that
    `ReadAll` makes it an error exit or a repair, not a panic).
  - F5's note is widened to `(false, err)` with no I/O error: a byte-granular tear inside one sector.
- **N3:**
  - New callee changes, with ledger entries: `os.Remove.specAbsentS` and `specFileSncNFmt` expose the errno
    (`os.errnoPathErr`, `ENOENT` under `FsNoErrAt`).
  - The Q-D conjunct becomes `dbNoWrites ∨ dbWritesBelow n`.
  - Wording: the `mkdir` is in `jm`'s claim.
- **N2/N2-os:**
  - `.absent`'s spine is at `own qd`, a premise.
  - Item 5 merges `IsDirWriteable.spec` and `specFile` into one spec that cases on `tmpEnt`, lent at `(J, N)`, with
    two corollaries.

---

## N1. `wal.Unsaved.spec` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean`), generalized in place (rev. 5)

Rev. 5 delta: the scope boundary is the slot's `.first` phase (until the first image's commit), not `bootstrap`'s
return. The statement is unchanged.

Rev. 4 delta: the torn first `Save`/`SaveSnapshot` is outside H7's scope (N6's Q-D item 4 (i)). The statement is
unchanged.

Rev. 3 deltas (coordinator-E #84 7504372591):
- The wand is true but covers only a WAL no `Save` has touched. After an interrupted first `Save` there is no
  `walCleanI`: `Save` commits `H ++ [save]` before encoding (`WAL__Save.lean:103,126`), and `walCrashCl`
  (`Crash.lean:76-79`) mints `walCleanI` only for a pre-crash history of `[]`.
  - "(perhaps with an interrupted first `Save`'s tail)" is dropped from the docstring.
  - The proof plan's torn-tail steps are gone.
- The torn first `Save` is the composition's (N6's Q-D item 4). `Unsaved` may answer `(false, err)` there with no
  I/O error, so F5 is wider than "outside `NoIoErr`" (F5's note, below). (Rev. 4: it is outside H7's scope, as the
  first WAL write ends the slot's `.first` phase (rev. 5): Q-D item 4 (i).)
- Step 3 cites W1's no-collision clause. `isTornEntry` runs only after an Unmarshal failure or a CRC mismatch, with one
  reader left (`decoder.go:129,149,174`).

Rev. 2 deltas: `cl` dropped; a persistent wand on `walCleanI` in the post (no caller changes).

Go (`server/storage/wal/unsaved.go:36-94`, the fork): `Unsaved` reads the first segment (`0-0`) to the end. It
returns:
- `false` at a state or `SnapDrop` record, a snapshot record above 0, or a record after entry records;
- an error at a CRC mismatch, an unknown type, or a decode error other than `io.EOF`/`io.ErrUnexpectedEOF`;
- `(true, nil)` otherwise.

Before (post): `… ∃ o : Option WalDur, Q o ∗ ⌜b = true → err = GoInterface.nil ∧ ∃ d, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝`.

After (pre and binders unchanged; post):
```lean
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      ∃ o : Option WalDur, Q o ∗
      ⌜b = true → err = GoInterface.nil ∧ ∃ d : WalDur, o = some d ∧ walBlank (d.H.map WalOpG.toM)⌝ ∗
      -- (hNS H7, N1; F5) a WAL `Create` wrote and no `Save` touched, at a clean incarnation: `(true, nil)`, unless
      -- the file system failed on the directory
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
1. **Which incarnation it is.** `walCleanI dir ic` exists only for an incarnation whose pre-crash history was `[]`
   (`walCrashCl`) or that `Create` just made (N6's rename commit). With `d.H = []`, `d.cut = 0` and `d.pur = 0`
   there is one segment, `0-0`.
2. **What it holds.** The three records `Create` wrote and synced before its rename (the CRC record, the metadata
   record and the index-0 snapshot record: `walDurFresh`'s layout, `WalLay` at `H = []`), then the preallocated
   zeros. No `Save` wrote past them: a `Save` would have committed `H ++ [save]` first, and there would be no
   `walCleanI`.
3. **The reader meets the three records, then the end.**
   - Each record is a frame the encoder wrote and the sync made durable. Its CRC chains (`decoder.LastCRC`/
     `UpdateCRC`), so there is no `ErrCRCMismatch`. Its type is CRC, metadata or snapshot at index 0, so `Unsaved`
     answers no `false`.
   - Past them the bytes are zeros. The next length word is 0, so `io.EOF`.
   - **W1's no-collision clause** (`Proof/.../storage/wal/W1.lean`, `acceptsFiles` and the evidence paragraph on
     torn data) rules out the reader accepting any frame in the crash image beyond those three. The image's bytes
     past them are as of the sync, and the sync's are zeros. So no frame is accepted there, and no torn frame is
     met. `isTornEntry` (`decoder.go:129,149,174`) is never reached: it runs only after an Unmarshal failure or a
     CRC mismatch.
   - So the loop returns `(true, nil)`.
   - Pure core: a lemma over W1's crash image and `walRead` at `H = []`, from `walCleanI`'s image (`walDurFresh`,
     synced) to "the decoder yields the three records, then `io.EOF`". Estimate 150-300 lines, plus the converse of
     `unsaved_blank` (about 200). Rev. 2's 300-600 for the torn tail is gone.

## N2. The lent probes: `osNamesLend`, one `TouchDirAll.spec`, one `IsDirWriteable.spec`, `bootstrapSnapshot.spec` (rev. 5)

### Rev. 8 (B2, coordinator-E #84 7506347044 B; ledger "hNS H7 N2 B2") — draft, awaiting etcd-grove-03 (no Lean)

The rev. 7 texts of `TouchDirAll.spec` (`.absent` at `N = .only [name]`) and `bootstrapSnapshot.spec` (`.lent` at
`(jm, .only [snap])`) stand. B2: while `bootstrap` runs, the slot's `.first` row holds the data and member directories'
claims split at one name, and `bootstrap` merges them back to `(j, .except [])` before it returns, so T3's `dataHalfK`
(and its three hashes) stay.

**1. The row's texts (etcd-grove-03's: `SrvKeep.lean`, and what reads them).**

A directory's claims in the row, whole or split at one name (new, `SrvKeep.lean`, defs):
```lean
/-- (hNS H7, N2 B2) A directory's claims in the slot's row: on all its names (`whole`), or split at the name `x`
(`(j, .only [x])` and `(j, .except [x])`), so that a spine can run through `x` while the row is live. -/
inductive DirCl | whole (h : NamesH) | split (x : GoString) (h1 h2 : NamesH)

/-- The name `b`'s entry after a crash keeping `K`, from the claim that holds `b`. -/
def DirCl.val (j : Ino) (K : Nat → Prop) : DirCl → GoString → Option Node
  | .whole h, b => h.valAfter j K b
  | .split x h1 h2, b => if b = x then h1.valAfter j K b else h2.valAfter j K b

def DirCl.hs : DirCl → List NamesH | .whole h => [h] | .split _ h1 h2 => [h1, h2]

def DirCl.claims (j : Ino) : DirCl → List (NameSet × NamesH)
  | .whole h => [(.except [], h)] | .split x h1 h2 => [(.only [x], h1), (.except [x], h2)]

def DirCl.own (j : Ino) (q : Qp) (c : DirCl) : IProp GF := [∗list] p ∈ c.claims j, osNames j p.1 (DFrac.own q) p.2
```
- `DataSub`: before `Option (Ino × NamesH × Option (Ino × NamesH))`; after `Option (Ino × DirCl × Option (Ino × NamesH))`
  (`js` stays whole: nothing runs a spine below it).
- `dataHs hd ms`: before `[hd]`, `[hd, hm]`, `[hd, hm, hs]`; after `cd.hs`, `cd.hs ++ cm.hs`, `cd.hs ++ cm.hs ++ [hs]`
  (`hd : NamesH` → `cd : DirCl`).
- `dataLeftP jd hd ms blank K` / `dataLeftH jd hd ms n blank`: before, every `hd.valAfter jd K b` and
  `hm.valAfter jm K b`; after, `cd.val jd K b` and `cm.val jm K b` (`hd` → `cd : DirCl`). Nothing else changes.
- `dataSubClaims q ms`: before `osNames jm (.except []) (DFrac.own q) hm` (and `∗ osNames js (.except []) … hs`);
  after `cm.own jm q` (and the same `js` conjunct). `dataSubRow true`'s `jm` conjunct likewise; its `js` conjunct
  (`.except [db]`) is unchanged.
- `dataKeepF h dd blank e`: before `∃ jd hd ms n, ⌜… ∧ dataLeftH jd hd ms n blank⌝ ∗ osNames jd (.except []) ½ hd ∗ …`;
  after `∃ jd (cd : DirCl) ms n, ⌜… ∧ dataLeftH jd cd ms n blank⌝ ∗ cd.own jd ½ ∗ …` (the rest unchanged).
- `dataCl`/`dataClE` (`DataLeftCrash.lean:123,237`, the claims `crashRest_region'` takes): each `((j, .except [], h), ½)`
  of `jd`/`jm` becomes the `DirCl.claims` list at ½.
- Readers to reprove (no statement of theirs changes beyond the types): `DataLeftCrash.lean` (`dataCl*`,
  `dataLeft0_crash*`: the crash's `RegionCrashed` gives `m'.entry j b = p.2.valAfter j K b` for the claim `p` holding
  `b`, which is `DirCl.val`), `MemberWalBoot.lean` (`dataKeepF`'s crash lemmas), `MemberSlotAlloc.lean`
  (`srvKeepFirst_alloc`: allocates with `.whole`), `DbKeep.lean`, `InvBoot.lean`.
- The §N2 preamble: before "The slot's `.first` row holds half of each data-directory claim, keyed `(jd, .except [])`,
  `(jm, .except [])` and `(js, .except [])` (`dataKeepF`)"; after "… keyed `(jd, .except [])` or, while `bootstrap`
  runs, the pair `(jd, .only [member])`/`(jd, .except [member])`; likewise `jm` at `snap`; and `(js, .except [])`
  (`dataKeepF`, `DirCl`). `bootstrap` returns the whole keys (B2)."

**Where in `bootstrap` (`bootstrap.go:52-158`), at a first start (the `.first` row exists only there; a restart's `TouchDirAll`s and `.restart` mode are unchanged):**
- `TouchDirAll(cfg.DataDir)` (`:63`): `.dir jd`, at `(jd, .except [])` (the row's `jd` still `.whole`).
- **Split `jd` at `member`**, a ghost step before `TouchDirAll(cfg.MemberDir())` (`:67`), which is `.absent jd dd
  "member"` at `.only [member]` (no `member` yet) or `.dir jm` through the spine `(jd, .only [member])` (a first start over a crashed first start's leftovers, `dataLeftP`'s `member` present).
- After `:67`, a new `jm` joins the row as `.whole` (`osNamesLendMk`'s `LdJ`, the slot's half).
- **Split `jm` at `snap`**, a ghost step before `bootstrapSnapshot` (`:70`, rev. 7's `.lent` at `(jm, .only [snap])`).
- The spines to `member` and `member/snap` then serve `removeBackendDurably` (`:93`, N3's pre `osPathS R snapDir`) and
  `bootstrapBackend` (`:102`).
- **Merge `jm`, then `jd`**, ghost steps before each return: before `return &bootstrappedServer{…}` (`:151`), and
  before each error return between `:70` and `:151` whose post names the row (to check per arm). A merge needs both
  pair claims whole: every spine fraction below `jd` lent to a callee must be back in code's hands. T3 states that
  `dataHalfK` holds no path below the root, so the success post already gives them back; each callee's post must be
  checked to return its spine (`bootstrapSnapshot` rev. 7 does; `removeBackendDurably` does; `bootstrapBackend`: to
  check).

**The crash-law check at each step.** A split or a merge is a fancy update under `osSharedInv` (`osNames_split'`,
`TreeSharedClaims.lean:420`; `osNames_merge'`, `:450`): no log entry, no change to the tree, the committed bound `n`
unchanged. The slot is opened at that fancy update (with `notCrashed` from `wp_notCrashed_acc`, as `WAL__renameWAL`
does) and closed in the same one, so no crash point falls between. What must hold is that the row is valid again
when it closes, which is `dataLeftH` for the new `DirCl`:
- **Split** (`.whole h` → `.split x (h.restrict j (.only [x])) (h.restrict j (.except [x]))`): for a `K` containing
  the new histories' entries below `n`, `K` contains `h`'s (each entry of `h` writes one of `j`'s names, so it is in one
  of the two restrictions: lemma (c) below), so the old `dataLeftH` gives `dataLeftP` at `.whole h`; and
  `DirCl.val` agrees name by name (lemma (a)).
- **Merge** (`.split x h1 h2` → `.whole h''`, with `osNames_merge`'s `h''.restrict j (.only [x]) = h1.restrict …`,
  `h''.restrict j (.except [x]) = h2.restrict …`): `h1`, `h2` are their own restrictions (`namesOf_restrict_self`,
  `TreeSharedClaims.lean:115`, through `NamesCoh.hist`), so every entry of `h1`/`h2` is (by index) one of `h''`'s and
  `h''.valAfter j K b` is `h1`'s at `x` and `h2`'s elsewhere (lemma (a)).
- A crash at any other point of `bootstrap` finds the row in one of the two shapes, which the reproved crash law
  (`DirCl.val`) handles alike.

**2. The claim law.** There is no law joining `(j, .only [x])` and `(j, .except [x])` at a fraction below 1, and
there cannot be: the key of a claim changes only at the whole claim, in the authority (`osNames_split'`,
`osNames_merge'`); a half under the old key held by someone else keeps the old key alive (`NamesCoh.disj`). The step
therefore joins the slot's half with code's at the same key (`osNames_frac`, `TreeSharedClaims.lean:338`), changes
the key at the whole claim, and halves again. What exists:
- `osNames_split` (`GooseLang/Ext/Fs/TreeShared.lean:120`): whole `(j, N)` → `(j, N.inter M)` and `(j, N.diff M)`, at
  `h.restrict`. At `N = .except []`, `M = [x]`: `.diff` is `.except ([] ++ [x])`, `.except [x]`; `.inter` is
  `.only ([x].filter (· ∉ []))`, which `osNames_rekey` (`TreeShared.lean:139`) turns into `.only [x]`.
- `osNames_merge` (`TreeShared.lean:131`): whole `(j, N)` and `(j, N')` → `(j, N'')` for `N'' ⊇ N ∪ N'` name for name,
  with the two restriction equations and `h''.next = max h.next h'.next`.

New vocabulary lemmas (to be proved, `GooseLang/Ext/Fs/TreeShared.lean`; never axioms):
```lean
/-- (hNS H7, N2 B2) A directory's whole claim split at one name. -/
theorem osNames_splitAt (R : Roots) (j : Ino) (x : GoString) (h : NamesH) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ osNames j (.except []) (DFrac.own 1) h ={E}=∗
      osNames j (.only [x]) (DFrac.own 1) (h.restrict j (.only [x])) ∗
      osNames j (.except [x]) (DFrac.own 1) (h.restrict j (.except [x]))
/-- (hNS H7, N2 B2) Its converse. -/
theorem osNames_mergeAt (R : Roots) (j : Ino) (x : GoString) (h1 h2 : NamesH) (hE : ↑osShN ⊆ E) :
    osSharedInv R -∗ osNames j (.only [x]) (DFrac.own 1) h1 -∗ osNames j (.except [x]) (DFrac.own 1) h2 ={E}=∗
      ∃ h, osNames j (.except []) (DFrac.own 1) h ∗
        ⌜h.restrict j (.only [x]) = h1 ∧ h.restrict j (.except [x]) = h2 ∧ h.next = max h1.next h2.next⌝
```
(`mergeAt`'s `= h1`/`= h2`, not `= h1.restrict …`, come from `NamesCoh.hist` and `namesOf_restrict_self`.) And the pure
lemmas the check uses (`GooseLang/Ext/Fs/NamesGhost.lean` or `TreeSharedClaims.lean`):
- (a) `NamesH.valAfter_restrict (h) (j) (M) (K) (b) (hb : M.Mem b) : (h.restrict j M).valAfter j K b = h.valAfter j K b`;
- (b) `NamesH.restrict_ents_idx : xe ∈ (h.restrict j M).ents → ∃ E, (xe.1, xe.2.1, E) ∈ h.ents`;
- (c) `osNames_entsWrite : osSharedInv R -∗ osNames j N dq h ={E}=∗ osNames j N dq h ∗ ⌜∀ xe ∈ h.ents, ∃ b, N.Mem b ∧
  xe.2.1.op.Writes j b⌝` (from `NamesCoh.hist` and `namesOf`'s filter), with which every entry of `h` is in
  `h.restrict j (.only [x])` or `h.restrict j (.except [x])`.

**Estimate.** The lemmas: 150-250 lines. The row (`DirCl` through `DataLeftCrash`, `MemberWalBoot`,
`MemberSlotAlloc`, `DbKeep`, `InvBoot`): 300-600, in etcd-grove-03's files. The ghost steps in `bootstrap.lean`: about
150. This is on top of N2's 1.15-1.95k.

### Rev. 7 (option (b), coordinator-E #84 7505824086 item 2; ledger "hNS H7 N2 rev. 6", Decision) — step 0: texts, and the check against N3/Q-D (BREAKS; stopped before Lean)

**`fileutil.TouchDirAll.spec`, `.absent` arm of the premise.**
- Before (rev. 5): `| .absent _ parent name => d = child parent name ∧ NameOk name ∧ N.Mem name ∧ h.cur !! name = none ∧ ∃ qd, dq = DFrac.own qd`
- After (rev. 7): `| .absent _ parent name => d = child parent name ∧ NameOk name ∧ N = .only [name] ∧ h.cur !! name = none ∧ ∃ qd, dq = DFrac.own qd`
- Nothing else changes (the post's `∀ b, b ≠ name → …` becomes trivial at `.only [name]` and stays). Why it is now
  provable: after `MkdirAll`, a fraction of code's `q` of `(jp, .only [name])` extends the spine to `d`
  (`osPathS_child`), which the probe (`IsDirWriteable` at `(J, .except [])`, lent by `LdJ J`) needs.

**`bootstrapSnapshot.spec`, `.lent` mode: `jm`'s claim at `.only [snap]`.**
- Before (rev. 5), in the pre: `⌜q + r = 1 ∧ (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ hm.cur !! go!".touch" = none⌝ ∗ … ∗
  Fs.osNames jm (.except []) (DFrac.own q) hm ∗ Ld hm ∗ osNamesLendMk jm (.except []) r go!"snap" Ld LdJ ∗ bootSnapPre hm LdJ sn`;
  in the post: `(∀ b, b ≠ go!"snap" → hm'.cur !! b = hm.cur !! b)` and `Fs.osNames jm (.except []) (DFrac.own q) hm'`.
- After (rev. 7), in the pre: `⌜q + r = 1⌝ ∗ … ∗ Fs.osNames jm (.only [go!"snap"]) (DFrac.own q) hm ∗ Ld hm ∗
  osNamesLendMk jm (.only [go!"snap"]) r go!"snap" Ld LdJ ∗ bootSnapPre hm LdJ sn` (the two `hm` conjuncts on
  `.touch` and the other names go: the claim names only `snap`); in the post: the conjunct `∀ b, b ≠ go!"snap" → …`
  goes, and `Fs.osNames jm (.only [go!"snap"]) (DFrac.own q) hm'`. Everything else as rev. 5 (`osPathS R …/member (own qm) jm`,
  `bootSnapPre`, `bootSnapDb`, `js` at ½, `osCommitLb n`).
- Why it is now provable: the spine to `member/snap` is a fraction of code's `q` of `(jm, .only [snap])` once `snap`
  names `js` (`osPathS_child`), for `TouchDirAll`'s probe (`.absent jm member "snap"` at `.only [snap]`, or `.dir js`)
  and the three `RemoveMatchFile`s.
- What the caller must hold at the call ("the slot's half split before the lend"): no claim of `jm` keyed other than
  `.only [snap]`/`.except [snap]` beside it, and the spine to `member`, so a claim of `jd` keyed `.only [member]`
  (a spine is made only of `.only [c]` claims, `osSpine`, `TreeSharedRes.lean:155-158`; two keys of one directory are
  disjoint, `NamesCoh.disj`, `NamesGhost.lean:182-185`). With the slot live, the slot's row must therefore hold the
  pairs `(jd, .only [member])`/`(jd, .except [member])` and `(jm, .only [snap])`/`(jm, .except [snap])`, not
  `(jd, .except [])` and `(jm, .except [])`. In H7's own caller (`bootstrap.lean`'s first start, self-lending, no slot
  yet) this is the split the proof already does (`bootstrapSnapshot.lean:300`).

**Check against the approved N3 and Q-D texts: it breaks them.**
1. **The slot's keys (§N2's preamble, §T3, `dataKeepF`).** §N2 (rev. 5, approved) states: "The slot's `.first` row
   holds half of each data-directory claim, keyed `(jd, .except [])`, `(jm, .except [])` and `(js, .except [])`
   (`dataKeepF`)". Those are the keys of `dataKeepF` (`SrvKeep.lean:221`: `osNames jd (.except []) ½ hd`) and of
   `dataSubClaims`/`dataSubRow` (`SrvKeep.lean:170-172,185`: `osNames jm (.except []) q hm`), and of T3's frozen
   `dataHalfK` (`osNames jd (.except []) ½ hd ∗ osNames jm (.except []) ½ hm ∗ …`). While such a row is in the slot,
   no `(jd, .only [member])` or `(jm, .only [snap])` claim exists, so no spine to `member` or `member/snap` exists:
   option (b)'s `.lent` call cannot be made beside the live slot unless the row's keys become the pairs above, which
   changes `dataKeepF`/`dataSubClaims` (the slot owner's, etcd-grove-03) and the §N2 preamble, and leaves T3's
   `dataHalfK` (frozen) at keys the row no longer has at bootstrap's return unless the return merges them back
   (`osNames_merge`, whole claims: the row's halves taken out across a ghost step the slot's crash law must admit).
2. **N3 (`removeBackendDurably.spec`, §N3 rev. 5).** Its pre takes `osPathS R (config.snapDirOf cfg.DataDir') dq J`,
   a spine to `member/snap`, and its lender is the slot (`(js, .except [])`, "The lender is the slot"). It runs in the
   `.first` phase with the row live (§N3, "N3 and N8 … run before `bootstrapBackend` … at `e = false`"). With the
   row's approved keys `(jd, .except [])`/`(jm, .except [])` that spine cannot exist: N3's call site is unprovable as
   approved, by the same defect, independently of option (b). Option (b)'s pair keys, kept until after N3, would fix
   it; that is again a change to the slot's row.
3. Q-D item 3 (`dbDurOk` on `js`, `hs`) and item 4 do not name `jd`/`jm` keys and are not broken.

Stopped here (no Lean): the decision needed is whether the slot's `.first` row (and T3's `dataHalfK`, or a merge at
bootstrap's return) moves to the `.only`/`.except` pairs for `jd` and `jm`.

Rev. 5 deltas (coordinator-E #84 7505085606):
- `osNamesLend_own` is stated with no claim inside the `□`.
- `specWal`'s callers are listed in full; the WAL `Link` changes only through its generator.

Rev. 4 deltas (coordinator-E #84 7504721482): no adapter corollaries. `specExisting`, `specFile` and `specWal` are
deleted, every caller calls the canonical spec (listed), and `osNamesLend_own`/`osNamesLendMk_own` are vocabulary
lemmas.

Rev. 3 deltas (coordinator-E #84 7504372591):
- `.absent`'s spine is at `own` (`MkdirAll.specS` needs `own qd`): a premise of `TouchDirAll.spec`, and `.lent`'s
  member spine is at `own qm`.
- N2-os item 5 merges `IsDirWriteable.spec` and `specFile` into one spec that cases on `tmpEnt`.
- `bootstrapSnapshot`'s `.lent`: `js`'s claim is at `(1 : Qp).half` in `bootSnapPre` and in the post (the `js`
  lender, `osNamesLendMk`'s second conjunct, is fixed at ½).

Rev. 2 deltas:
- `specExisting` is folded into `TouchDirAll.spec`, one pre that cases on `TouchAt`.
- The absent case's error arm has the `.touch` resource back: `tmpSubQ`, with `WalFs.tmpEnt`.
- The chain below is corrected (N2-os).
- `bootstrapSnapshot` gets exact Lean, and `.fresh` is an instance of `.lent`.

The slot's `.first` row holds half of each data-directory claim, keyed `(jd, .except [])`, `(jm, .except [])` and
`(js, .except [])` (`dataKeepF`); code holds the other halves at the same keys. A write on one of these directories
needs the whole claim, so the callee takes code's fraction `q` and a lender for the rest `r`. The lender opens the
slot at the step (crash-aware, `osAUnc`), admits only the probe's steps, and takes the claim back at the outcome.

### Vocabulary (defs tier, new `Proof/os/NamesLend.lean`; unchanged from rev. 1 but `osNamesLendMk`, now exact; rev. 9: `osNamesLend` outcome-quantified, (g) coordinator-E #84 7534089729, `Ok` checked at the commit, (h) #84 reply to 7534329441, and `touchOk` one entry begun after the claim's last with logged after its start, no directory at `.touch`, (b) #84 7533990164, (h), (i) #84 reply to 7534922225 and (j) #84 7541004325; `namesOut` deleted)
```lean
/-- (hNS H7, N2; (g), (h)) **The fraction `r` of the claim `(j, N)`, lent by `Ld`**: for every step, of outcomes `A`,
whose outcome `o` gives that `Ok` admits it (checked at the commit, through the split), the claim back at a history
`hn o` and a rest `β' o`, it gives the fraction at the step (`osAUnc`) and takes the claim back at the outcome; the
rest is the caller's. The step's entry and names may depend on its outcome (a create's inode, `crOutN`), as
`walTmp_osAUnc`'s. -/
def osNamesLend (j : Ino) (N : NameSet) (r : Qp) (Ok : NamesH → NamesH → Prop)
    (Ld : NamesH → IProp GF) : IProp GF :=
  iprop(□ ∀ (A : Type) (h : NamesH) (β β' : A → IProp GF) (hn : A → NamesH),
    ⌜∀ o, β o ⊢ iprop(⌜Ok h (hn o)⌝ ∗ osNames j N (DFrac.own r) (hn o) ∗ β' o)⌝ -∗ Ld h -∗
    osAUnc (osNames j N (DFrac.own r) h) β (fun o => iprop(Ld (hn o) ∗ β' o)))

/-- (rev. 9, (b), (h), (i), (j)) A probe's step on `J`, from `h` to `h'`: nothing logged, or one entry begun after the claim's
last (`h.next ≤ e.start`) and logged after its start (`e.start ≤ x`), writing only `.touch`, the names it does not write unchanged, no directory at `.touch`. A lender
of steps logging several entries needs its own `Ok`. -/
def touchOk (J : Ino) : NamesH → NamesH → Prop :=
  fun h h' => h' = h ∨ ∃ (x : Nat) (e : LogEntry) (c : Ents), h' = h.log x e c ∧ h.next ≤ e.start ∧ e.start ≤ x ∧
    (∀ b, e.op.Writes J b → b = go!".touch") ∧ (∀ b, ¬ e.op.Writes J b → c !! b = h.cur !! b) ∧
    ∀ J', c !! go!".touch" ≠ some (.dir J')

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
(hNS H7, N2, 2026-12-08; coordinator-E #84 7503842210: one spec, `specExisting` folded in; #84 7504721482: the one
canonical spec, every caller calls it.) A caller that owns the whole claim lends the other half to itself
(`osNamesLend_own`, a lemma of the vocabulary). -/
abbrev fileutil.TouchDirAll.spec : Prop :=
  ∀ (lg : Loc) (R : Roots) (d : GoString) (t : TouchAt) (dq : DFrac) (qc : Qp) (N : NameSet) (q r : Qp)
    (h : NamesH) (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d.length < 2 ^ 60 → q + r = 1 →
  (match t with
   | .absent _ parent name => d = child parent name ∧ NameOk name ∧ N.Mem name ∧ h.cur !! name = none ∧
       ∃ qd, dq = DFrac.own qd                -- rev. 3: `MkdirAll.specS`'s spine is at `own qd`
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
- **No corollaries (rev. 4, coordinator-E #84 7504721482: one canonical spec per function).**
  - `specExisting` is deleted. No `_own` spec is added.
  - Every caller calls `TouchDirAll.spec` directly, in the change that makes it. A caller that owns the whole claim
    splits it into halves and lends one to itself with `osNamesLend_own`, a lemma of the vocabulary in
    `Proof/os/NamesLend.lean`. Rev. 5 statement: `⊢ osNamesLend j N r Ok (fun h' => osNames j N (DFrac.own r) h')`,
    with no claim inside the `□`. The lender's state is the claim itself, which the spec's pre holds as `Ld h`; each
    step's update hands it over and takes it back. `osNamesLendMk_own` is the same for `osNamesLendMk`, with
    `LdJ J hJ := osNames J (.except []) (DFrac.own (1 : Qp).half) hJ`.
  - At the outcome it joins the halves back (`tmpSubQ` with the other half owned is `tmpSub`, and the claims join to
    `tmpDirH`/`own 1`). Glue that only one proof needs is a private lemma of that proof.
  - Callers migrated in H7's change (each a re-instantiation, not a new proof):
    - `CreateDirAll.wp_proof` (`TouchDirAll.lean:380-386`, the error arm's `tmpDirH` with `tmpEnt`), and so the
      WAL's `Create`;
    - `BootParts`, `BootFsLaws`, `bootFsTouchData`, `BootRestartFs`/`Parts`, `BootBackendExistFree`,
      `bootstrapRestartBranch`, `InvBoot`, `WalAreaFresh`, the WAL `Link`.
  - Estimate: 20-60 lines each, about 400 in all.
- **The `.absent` success post halves the new directory.** The old success post gave `osNames J (.except []) 1 hJ`.
  A caller that owned both halves rebuilds it by `osNames_join`.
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
5. **`fileutil.IsDirWriteable.spec`: one spec, `specFile` folded in, at `(J, N)`, lent** (rev. 3).
   - Before: two specs, both at `osNames J (.only [.touch]) (own 1) hJ`.
     - `IsDirWriteable.spec` (`Spec/.../fileutil/IsDirWriteable.lean:37`): `.touch` absent. Both `TouchDirAll` proofs
       use it.
     - `specFile` (`IsDirWriteableFile.lean:33`): `.touch` a file `i`, with `trFile i False`.
   - After: one spec, which cases on `WalFs.tmpEnt` (`none`: emp; a file `i`: `trFile i False`):
     ```lean
     abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec : Prop :=
       ∀ (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
         (Ld : NamesH → IProp GF),
       dir.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 →
       {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
           osSharedInv R ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
           osNames J N (DFrac.own q) hJ ∗ Ld hJ ∗ osNamesLend J N r (touchOk J) Ld ∗
           WalFs.tmpEnt (hJ.cur !! go!".touch") }}
         (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
       {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
           ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗ WalFs.tmpEnt (hJ'.cur !! go!".touch") ∗
             ⌜(err = interface.nil → hJ'.cur !! go!".touch" = none) ∧
               ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}
     ```
   - (rev. 4) No `_own` corollaries. `specFile` is deleted.
     - Callers that own the whole `.only [.touch]` claim call the spec at `N := .only [.touch]`, `q = r = ½`, lending
       themselves the other half (`osNamesLend_own`). `tmpEnt` at `none`/`some (.file i)` is their pre, and the
       post's `tmpEnt` is their disjunction.
     - Callers migrated in H7's change: `bootstrapWalDirWriteable`, `BootRestartParts`, `RestartWalProbeLent`,
       `bootstrapClusterWithWAL`, the WAL's `BrokenAu`, and both `TouchDirAll` proofs (merged).
   - The WAL's `IsDirWriteable.specWal` (the WAL invariant as lender, 2026-12-04) is a second spec of the function,
     so it goes as well (rev. 5: its callers, checked by grep).
     - Its proof is `IsDirWriteableWal.lean:247`.
     - Callers that take it as a hypothesis: `bootstrapWalDirWriteable.lean:61` (its `wp_proof`'s `hW`) and
       `RestartWalProbeLent.lean:216`.
     - The WAL `Link` (`:863`) migrates through `etc/gen-link.py`/`etc/link_walfs.py`, never by hand.
     - `BrokenAu.lean` names it only in docstrings (`:63,197`, the claim on `.touch` beside its own on
       `.wal.broken`), which are updated.
     
     They call the canonical spec with the WAL invariant's lender: a `walTmp_osAUnc` step on `(J, .only [.touch])` that admits only `.touch`'s steps, which is
     `osNamesLend`'s shape, built by a defs lemma beside `walTmp_osAUnc`. If it does not fit when the proof is
     written, I stop and report; I do not keep `specWal`.
   - Proof: `IsDirWriteable.lean` and `IsDirWriteableFile.lean` merge over `os.WriteFile.specEmptySncN` and
     `os.Remove.specFileSncNFmt`, which are already lent at `N`, as `specWal` does. Estimate: 200-300 lines.

Total for N2 with N2-os: about 1.15-1.95k lines, the largest piece of H7 after N4.

### `bootstrapSnapshot.spec` (`Spec/.../etcdserver/bootstrapSnapshot.lean`), generalized in place: `.restart` and `.lent`

```lean
/-- (hNS H7, N2, 2026-12-08) `bootstrapSnapshot`'s modes: a restart (the snapshot directory's handle at `γd img Rm`),
or a first start that holds code's fraction `q` of the member directory `jm`'s claim at history `hm` and, when `snap`
is already a directory `js` (`sn = some (js, hs)`), half of its claim at `hs` (rev. 3: `js`'s lender lends ½); the rest lent (`Ld`, `LdJ`). The old first
start (`fresh = true`) is `.lent` with the caller lending itself the other halves (`osNamesLend_own`). -/
inductive BootSnapMode (GF : BundledGFunctors)
  | restart (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
  | lent (R : Fs.Roots) (jm : Fs.Ino) (qm : Qp) (hm : Fs.NamesH) (sn : Option (Fs.Ino × Fs.NamesH))
      (q r : Qp) (Ld : Fs.NamesH → IProp GF) (LdJ : Fs.Ino → Fs.NamesH → IProp GF)

/-- The snapshot directory before the call: absent, or the directory `js` of a first start's leftovers (only `.touch`
and `db`, `db` nothing or a file), code's half of its claim (the `js` lender of `osNamesLendMk` lends the other half)
with the lender's state and the probe file. -/
def bootSnapPre (hm : Fs.NamesH) (LdJ : Fs.Ino → Fs.NamesH → IProp GF) :
    Option (Fs.Ino × Fs.NamesH) → IProp GF
  | none => iprop(⌜hm.cur !! go!"snap" = none⌝)
  | some (js, hs) => iprop(⌜hm.cur !! go!"snap" = some (.dir js) ∧
        (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ LdJ js hs ∗ WalFs.tmpEnt (hs.cur !! go!".touch"))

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
       | .lent R jm qm hm sn q r Ld LdJ =>
          backend.onFs iprop(⌜q + r = 1 ∧
              (∀ b, (hm.cur !! b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ hm.cur !! go!".touch" = none⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own qm) jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.except []) (DFrac.own q) hm ∗ Ld hm ∗
            osNamesLendMk jm (.except []) r go!"snap" Ld LdJ ∗ bootSnapPre hm LdJ sn)) }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      (match m with
       | .restart γd img Rm => snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm
       | .lent R jm qm hm sn q r Ld LdJ =>
          backend.onFs iprop(∃ (hm' : Fs.NamesH) (js : Fs.Ino) (hs : Fs.NamesH) (n : Nat),
            ⌜hm'.cur !! go!"snap" = some (.dir js) ∧ (∀ b, b ≠ go!"snap" → hm'.cur !! b = hm.cur !! b) ∧
              (∀ p, sn = some p → js = p.1) ∧ hm'.next ≤ n ∧
              hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
              bootSnapDb hs sn⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own qm) jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.except []) (DFrac.own q) hm' ∗ Ld hm' ∗
            Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ LdJ js hs ∗ Fs.osCommitLb n)) }}
```
- `osCommitLb n` with `hm'.next ≤ n`: `snap`'s entry in `jm` is committed (`TouchDirAll`'s parent sync), so every
  crash finds `snap`, which the slot's `dataLeftH` needs once `db` may be in it.

- **Why it is true of Go.** `TouchDirAll(SnapDir)` (`:243`) is `TouchDirAll.spec` at `.absent jm member "snap"` or
  `.dir js`. On an error, `lg.Fatal` does not return, so there is no error arm. The three `RemoveMatchFile`s
  (`:251-282`) list `js` at code's fraction (a read: no lender needed). They match nothing: the names are only
  `.touch` (already none after the probe) and `db`, and no prefix `tmp`/`db.tmp` or suffix `.snap` matches. `snap.New`
  is as before.
- **The old `fresh = true` form is gone (rev. 4: no `spec_fresh`).** Its caller, `bootstrap.lean`'s first-start
  branch (in H7's scope), calls `.lent`.
  - It takes `bootFs.dirFresh member`'s whole `(jm, .except [])` claim as `q = r = ½`, lending itself the other half
    (`osNamesLend_own`/`osNamesLendMk_own`), with `snap` absent.
  - The post's halves join. The ghost steps (`osNames_split` at the whole claims, under `osSharedInv`) give
    `snapFreeAll`, `backend.fileFree`, `snap.snapDirOwn` and, with `bootFs.dataLeft`, `srvRestartDirs` (the restart
    `.touch` claims). These are the same splits the current proof does inside, kept as a private lemma of that
    proof.
  - The restart branch (`bootstrapRestartBranch.lean`) calls `.restart`.
  - The spec has two modes and no third.

## N3. `removeBackendDurably.spec` (new: `Spec/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`) (rev. 5)

Rev. 5 delta (coordinator-E #84 7505085606, blocking): the conjunct is `dbDurOk` (`dbWritesBelow ∨ (blank = true ∧
dbUnlinksAbove)`), since N3's own unlink is at or above `n` until its `Fsync`.

Rev. 4 deltas (coordinator-E #84 7504721482):
- The single conjunct is `dbWritesBelow js hs n`.
- Where `osCommitLb n` comes from (`dataKeepF`).
- Why a conjunct on `hs` is enough (`e = false` only).
- The errno wording.

Rev. 3 deltas (coordinator-E #84 7504372591):
- The two `os.Remove` callee changes are listed, with ledger entries. Without the errno, "nil under `FsNoErrOn`"
  cannot be derived, because `errors.IsPathErrnoNotExist.spec` needs `os.errnoPathErr err e`.
- The Q-D conjunct is now `dbNoWrites ∨` db's last write below the row's commit bound `n`. The rev. 2 form was false
  right after a present-arm unlink.
- Wording: the `mkdir` is logged in `jm`'s claim.

Rev. 2 deltas:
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
  - `errors.Is(err, os.ErrNotExist)` is `errors.IsPathErrnoNotExist.spec`, on the errno both `os.Remove` specs give
    after their rev. 3 changes (below).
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
  - (rev. 5) So the slot's row carries, while `e = false`, the conjunct **`dbDurOk js hs n blank`**:
    ```lean
    -- every entry writing `db` is below `n`
    def dbWritesBelow (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
      ∀ xe ∈ hs.ents, xe.2.1.op.Writes js go!"db" → xe.1 < n
    -- every entry writing `db` at or above `n` is an unlink of `db` (`os.Remove`'s, `rmFileOutN`'s entry)
    def dbUnlinksAbove (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
      ∀ xe ∈ hs.ents, xe.2.1.op.Writes js go!"db" → n ≤ xe.1 → ∃ i, xe.2.1.op = .unlink js go!"db" i
    def dbDurOk (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) : Prop :=
      dbWritesBelow js hs n ∨ (blank = true ∧ dbUnlinksAbove js hs n)
    ⌜dbDurOk js hs n blank⌝   -- in `dataDbRow false (some (_, _, some (js, hs))) n blank`, beside `dbKeepF js hs n blank`
    ```
    (`.unlink js db i` stands for the op constructor `rmFileOutN`'s entry uses, `rmEnt`; the Lean uses its real
    name.)
    - **Why two disjuncts (rev. 5, coordinator-E #84 7505085606, blocking).** Rev. 4's single `dbWritesBelow` breaks
      at N3's own unlink: its entry's index is at least `n`, and `n` moves only at the `Fsync`'s `osCommitLb n'`.
      - Between the unlink and the `Fsync`, the row is at `blank = true` (`.first false false true`, the WAL may be
        unsaved), and the entry above `n` is an unlink. So the second disjunct holds.
      - A crash there finds `db` either as it was (the entry dropped: `dbTie`'s file, which `dbStOk true` allows) or
        absent (the entry kept). Both are first-start leftovers at `blank = true` (`dataLeftH … true`).
      - After the `Fsync`, `n'` is past the unlink (N3's post: `x < n'`), so `dbWritesBelow js hs n'` holds. N8's flip
        (`blank` back to `false`) takes the first disjunct; the second needs `blank = true`.
    - **Where `osCommitLb n` comes from.** `dataKeepF` carries it (`SrvKeep.lean:221`: `… ∗ osCommitLb n ∗ dataDbRow
      e ms n blank`); `dbKeepF` does not, as it takes `n` from the row.
      - The row step at N3's `Fsync` raises `n` to `n'`, with `n ≤ n'`.
      - No other step writes `db` while `e = false`: `bootstrapSnapshot`'s `RemoveMatchFile`s match no `db` (N2), and
        the backend opens only after the move.
    - **True when the row is made:** `snap` is new (the `mkdir` that made it is logged in `jm`'s claim, and `js`'s
      claim starts empty: `hJ.cur = ∅`), or a leftover in which nothing of this generation wrote `db` (no backend
      opened yet). Either way, no entry writes `db`, so the first disjunct holds.
    - **Through N3's present arm:** the second disjunct from the unlink to the `Fsync`, then the first at `n'` under
      `FsNoErrOn`. The case `¬ FsNoErrOn` is refuted in H7's proof by theorem A's file system (`etcdFsExts_sat`), as
      for N1.
    - **Why a conjunct on `hs` is enough.** The row holds `dataDbRow` only while `e = false` (`SrvKeep.lean:197-200`),
      that is, before the backend's move. While `e = false`, `js`'s claim is the whole `(js, .except [])`, so `db`'s
      entries are in `hs`.
      - N3 and N8, the only steps that need the conjunct, run before `bootstrapBackend` (`bootstrap.go:93-101`, then
        `:102`), so at `e = false`.
      - From T2's flip on (`e = true`), `db`'s writes go to the backend keep's `(js, .only [db])` history
        (`srvDbName`), `dataDbRow` is `True`, and the conjunct is not needed: the backend keep's own crash law covers
        `db`.
    - This is an **obligation on H7's slot rows (Q-D, item 3 below)**, not on N3.
- The lender is the slot: the half of `(js, .except [])` (`dataSubRow false`), with the `db` row carried to the new
  history. `dbTie` holds across the unlink: a crash that keeps the entry finds no `db`; one that drops it finds the
  old file, whose state the row keeps.

### N3's callee changes (rev. 3): `os.Remove`'s errno, in two proved os specs
1. **`os.Remove.specAbsentS`** (`Spec/os/RemoveAbsentS.lean:45-52`).
   - Before (post): `⌜err ≠ interface.nil⌝ ∗ fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
     osNames j N dqn h`.
   - After (post): the same, plus `∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e ∗ ⌜FsNoErrAt (child d b) → e =
     Fs.ENOENT⌝`.
   - Why it is true: `os.Remove` (`file_unix.go`) returns `&PathError{Op: "remove", Path: name, Err: e}` with the
     errno Go picks from its `unlink` and `rmdir`: `unlink`'s when `rmdir` fails with `ENOTDIR`, `rmdir`'s otherwise
     (`file_unix.go`'s `Remove`). The file extension's
     failure gives `ENOENT` on an absent name unless the path is not `FsNoErrAt` (`NoIoErr`'s `PathErrno`,
     `RemoveAbsentS.lean:12-14`).
   - Proof: `Proof/os/RemoveAbsentS.lean` (184 lines). The model's `PathError` is already built there (`fmtErrorOk`
     is derived from it), so this is exposing it plus the `FsNoErrAt` case of the extension's `unlink` step.
     Estimate: 40-80 lines.
   - Users: `RemoveAll`, `RemoveAllAbsentN`, the bbolt etcdapi's `server__snapshot`, `SnapLemmas`, `server__defrag`,
     the WAL's `Create` and `Link`. They drop the new conjunct.
2. **`os.Remove.specFileSncNFmt`** (`Spec/os/RemoveN.lean:56`).
   - Before (post): `fmtErrorOkOrNil err ∗ … ∗ ∃ o, ⌜(err = nil → o.isSome) ∧ (FsNoErrAt (child d b) → err = nil)⌝ ∗
     Q o ∗ rmFileOutN …`.
   - After (post): the same, plus `(⌜err = interface.nil⌝ ∨ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e)`.
   - Why: the same `PathError`. A failed unlink of a present file may report any errno, `ENOENT` included, so
     `removeBackendDurably` returns `nil` with `db` still there. The post allows that outside `FsNoErrOn`.
   - Proof: `Proof/os/RemoveN.lean` (55 lines, over `specFileSncN`) and `specFileSncN`'s proof, which builds the
     `PathError`. Estimate: 40-80 lines.
   - Users: `IsDirWriteableWal`, the WAL `Link`. They drop the new conjunct.

## N6. `wal.Create.specSrv`, and the layer-1 `wal.Create.spec` changes it needs (rev. 5)

Rev. 5 deltas (coordinator-E #84 7505085606):
- `b` is dropped (item 6).
- `wal.Create.specFresh` is deleted in H7's change, and its user, `WalTester`'s `Boot`, moves to the canonical spec
  (item 2).

Rev. 4 deltas (coordinator-E #84 7504721482):
- **N6-b:** the end update's atomic pre is optional, `∃∃ b : Bool, if b then walDiskAtI … else emp`. A caller whose
  rename update already took `walDiskAtI` (`specFresh`'s proof) commits at `b = false`; `specSrv`'s lift commits at
  `b = true`. (Rev. 5: `b` is dropped, and the pre is `emp`.)
- **No `spec_plain` and no `specSrv_fresh`:** one canonical spec per function.
  - The exported `wal.Create.specFresh` keeps its statement. Its proof instantiates the canonical `wal.Create.spec`
    directly, which is shown below.
  - `specSrv`'s users call it directly.

Rev. 3 deltas (coordinator-E #84 7504372591):
- `walCreateEnd` quantifies over the handle `w` as well as `i`, with `Q2 : Nat → Loc → IProp GF`, and hands the
  persistent lower bounds known then (`walNamed`, `walLenLb w dir i 0`, `walSyncedLb dir i 0`). So `specSrv`'s lift
  can choose `h` with `h.w = w`. `walOpenWFI P Mr w dir i` is indexed by `w`, `dir` and `i` only, so nothing else of
  `γ` is hidden from the update.
- The rename update is given as any `U` with `□ (U -∗ walCreateU …)`, and error arm 2 (before the rename) hands `U`
  back. So `spec_plain` is exactly the old statement (`U` the plain AU), and the exported `wal.Create.specFresh`
  (`Link.lean:2652`) is unchanged.
- Wording: `spec_plain` is stated as `Q1 i'` carrying `⌜i' = i⌝`.

Rev. 2 deltas:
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
    (U : IProp GF) (Q1 : Nat → IProp GF) (Q2 : Nat → Loc → IProp GF) (Pv : Option WalDur → Prop),
  InArea r dir nm → NameOk nm → dir.length < 2 ^ 59 → cleanAbsPath r → mp ≠ slice.nil →
  md.length < 2 ^ 41 → md ≠ [] → WalMarshalCreateOk Mr →
  FsNoErrOn (fun p => p = dir ∨ p = dir ++ go!".tmp" ∨ p = r) ∧ PathFits (dir ++ go!".tmp") ∧ PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      mp ↦*□ md ∗ WalFs.walAreaOk walCodec Mr R jr r ∗ WalFs.dirDurable r ∗ osPathS R r (DFrac.own qp) jr ∗
      walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      U ∗ □ (U -∗ walCreateU dir md Pv Q1) ∗ walCreateEnd dir md Q1 Q2 }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Create)) (Val #lg)) (Val #dir))
      (Val #mp))
  {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
      ((⌜err = interface.nil⌝ ∗ ∃ i, Q2 i w ∗ walOpenWFI P Mr w dir i ∗ WalFs.walNamed dir i ∗
          WalFs.walLenLb w dir i 0 ∗ WalFs.walSyncedLb dir i 0 ∗ WalFs.walPurgeW w dir ∗
          osCallPerm (callKey R r) (1 : Qp).half ∗ WalFs.walCleanI dir i) ∨
        -- before the rename: the rename update back as given (`U`), and the end update
        (⌜err ≠ interface.nil⌝ ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
          U ∗ walCreateEnd dir md Q1 Q2) ∨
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

/-- `Create`'s last step that can fail, `pdir.Close`'s success (`wal.go:279-283`), crash-aware: the client's commit
point, which may name the handle `w`. It owns no part of the WAL (rev. 5): `Create` changes nothing there, and a
client that needs the fresh WAL's fragment at this point holds it itself (`specSrv`'s lift takes it from its client's
update). -/
def walCreateEnd (dir : GoString) (md : List w8) (Q1 : Nat → IProp GF) (Q2 : Nat → Loc → IProp GF) : IProp GF :=
  iprop(∀ (i : Nat) (w : Loc), Q1 i -∗ WalFs.walNamed dir i -∗ WalFs.walLenLb w dir i 0 -∗
    WalFs.walSyncedLb dir i 0 -∗ notCrashed -∗
    AU <{ emp }> @ walAuMask, ∅ <{ emp, COMM notCrashed ∗ Q2 i w }>)
```
- **What changes, item by item** (E's list):
  1. `i` moves inside the rename update (`∃∃ i`): the slot, not code, knows the incarnation.
  2. Both updates are crash-aware (`notCrashed -∗ AU … COMM notCrashed ∗ …`, as N8's).
  3. `walCleanI dir i` is minted at the rename's commit, not only in the posts (it is persistent, so the posts keep
     it).
  4. A second update, `walCreateEnd`, at `pdir.Close`'s success, over `i` and the handle `w` (rev. 3). If `Close`
     fails, the deferred `cleanupWAL` runs, and the error post hands the update back unused.
  5. (rev. 3) The rename update is any `U` that yields `walCreateU`, handed back as given before the rename.
  6. (rev. 5) `walCreateEnd`'s atomic pre and post are `emp` (rev. 4 had `∃∃ b, if b then walDiskAtI … else emp`).
     `b` was redundant, as coordinator-E noted (#84 7505085606 item 6). `specSrv`'s lift does not need layer 1 to
     carry the fragment: it opens its client's end update, which holds `walDiskAtI`, inside layer 1's step, and
     builds `walHistH` from it there. The choice that makes both proofs simpler is no `b`:
     - `Create`'s proof does not carry the fragment through `Close`;
     - the lift has one case, not two.
- **`wal.Create.specFresh` is deleted in H7's change (rev. 5).** It is a second spec of `Create`
  (`Spec/.../wal/CreateFresh.lean:40`, `Link.lean:2652`, proved in `Proof/.../wal/CreateFresh.lean:30`), and its only
  user is the WAL tester's `Boot` (`WalTester/Proof/.../examples/etcd/wal/Boot.lean:50`, a hypothesis `wp_create`;
  `BootAu.lean:233` restates its update).
  - `Boot` and `BootAu` move to the canonical `wal.Create.spec`, with the instantiation below as a private lemma of
    `Boot.lean`.
  - The WAL `Link`'s `wal.wp_CreateFresh` goes, regenerated by `etc/gen-link.py`/`etc/link_walfs.py`, and so does
    the `WalTester` Link's use of it.
  - The instantiation, shown arm by arm to give exactly the old statement:
  - `U` is `specFresh`'s plain AU, `AU <{ ∃∃ o, walDirIsI dir i o ∗ ⌜ExistFalseOk o⌝ }> <{ walDiskAtI dir i …, COMM Q
    }>`, and `Q1 i' := ⌜i' = i⌝ ∗ Q`.
  - `□ (U -∗ walCreateU dir md Pv Q1)`: given `notCrashed`, the plain AU of the fixed `i` is the `∃∃ i'` AU at
    `i' = i`. The commit's extra `walCleanI` is dropped, `⌜i = i⌝ ∗ Q` is returned, and `notCrashed` is passed
    through.
  - `walCreateEnd dir md Q1 Q2` with `Q2 i' _ := Q1 i'`: the AU's pre and post are `emp`, and the commit returns
    `Q1 i'` and the `notCrashed` it was given. The caller gave `walDiskAtI` away at the rename commit, and the end
    update needs none.
  - The posts map arm by arm:
    - success: `∃ i', Q2 i' w ∗ …` is `⌜i' = i⌝ ∗ Q ∗ …`, `specFresh`'s success arm at `i`;
    - arm 2 (before the rename) returns `U`, the plain AU, as `specFresh`'s does;
    - arm 3 (after it) returns `Q1 i'`, that is `Q` at `i' = i`, with `walCleanI dir i`, as `specFresh`'s does;
    - the unused `walCreateEnd` in arms 2 and 3 is dropped.
  - So `Boot`'s proof keeps what it uses. The other users of today's `wal.Create.spec` (`walfs`'s `wp_Create`, the
    WAL `Link` through its generator) are re-instantiated the same way in H7's change.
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
(rev. 3) The lift instantiates the update below at the `h` it builds from layer 1's `i` and `w` (`h.w = w`,
`h.γ.inc = i`). At `walCreateEnd`'s step it opens its client's end update, takes `walDiskAtI` from its pre, and builds
`walHistH` (rev. 5: no `b`). `walCreateEnd`'s `∀ w` and its lower bounds make that possible, and layer 1's `Q2 i w` is
`specSrv`'s `Q2 h` at that `h`.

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
- **No `specSrv_fresh` (rev. 4).** The users of today's `specSrv` call the new one directly, in H7's change:
  `bootstrapNewWAL`'s proof (in H7's scope), `WalAreaFresh`, `WalApi`, `WalReopenLaw` and the server `Link`. The glue
  each needs is a private lemma of its file:
  - `Q1 i := walDiskAtI … ∗ walCleanI …` (the client owns the directory: `walAbsent` is `∃ i, walDirIsI a.dir i
    none`), and `Q2 h := walHistH h [] true ∗ walCrashTok (W := a.W)`;
  - `walOpenedH` is `walOpen ∗ walHistH ∗ ⌜walFoldChkFrom walFresh [] = some walFresh⌝ ∗ walMetaIs ∗ ⌜h.dir = dir⌝`;
  - the AUs are introduced from owned resources, with `notCrashed` passed through.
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
3. **N3's `db` durability (rev. 5):** `dataDbRow`'s `false` arm carries `⌜dbDurOk js hs n blank⌝` (`dbWritesBelow js
   hs n ∨ (blank = true ∧ dbUnlinksAbove js hs n)`), beside `dbKeepF js hs n blank` and `dataKeepF`'s `osCommitLb n`
   (N3, "Where the durability comes from").
   - It is established where `snap` is made or found (the first disjunct). A new `snap`'s `mkdir` is logged in `jm`'s
     claim, and `js`'s claim starts empty. A leftover's `db` is unwritten in this generation, as no backend is open.
   - N3's unlink moves it to the second disjunct (`blank = true`), and its `Fsync` back to the first at `n'`. N8's
     flip needs the first.
4. **(rev. 5) A torn first WAL write at H7's restart** (coordinator-E #84 7503842210 item 6, 7504372591 item 3,
   7504721482 item 2, 7505085606 items 1 and WT-1).
   - **(i) In H7's scope the incarnation is clean, which excludes `walTornI`.**
     - **H7's scope is the slot's `.first` phase.** It lasts until the first image's commit, not until `bootstrap`
       returns. After `newRaftNode` the slot is `srvFirstPend` (`SrvKeep.lean:323-334`): the loop's half of the WAL
       view at `rnViewK0` with the fresh flag `true` (no `Save` yet: the body's history empty, `rnDurBodyK`), and the
       incarnation recorded clean (`WalFs.walCleanI k.h.dir k.h.γ.inc`). A crash there finds the history `[]`
       (`rnDurK_crash_fresh`, `walRow_fresh_crash`, `MemberFirstFT.lean:85-95`).
     - **No WAL write happens in the phase.** `bootstrap`'s WAL writes are on the restart and force-new-cluster paths
       only: `Save`/`SaveSnapshot` (`bootstrap.go:793,803,806`, `catchUpWithBackend`), `RecordSnapshotDrop` (`:854`,
       `openWALFromSnapshot`) and `Save` (`:936`, `AppendAndCommitEntries`). A first start, joining members included,
       only `Create`s.
     - The WAL's history leaves `[]` only with the first WAL write, a `Save` (`raft.go:276`) or a `SaveSnapshot`.
       That write belongs to the first image, whose commit ends `.first`: throughout `.first` the fresh flag pins the
       history at `[]` (`srvFirstPend`'s `rnWalViewKF k.νk rnViewK0 true`).
       - So every crash in `.first` is of a WAL with the empty history. The crash keeps `walCleanI` at the new
         incarnation (`walCrashCl`; `walHistH_crash_blank_clean` in `walRow_fresh_crash`).
       - `walCleanI_not_torn` (`Ghost.lean:944`) then gives `□ (walTornI dir i -∗ False)`: WT-1's exclusion, the one
         the existing proof uses (`walFilesRC_walFilesR`, `BootLeft.lean:119,139`). This reuses it, with no new fact.
       - A crash inside the first `Save`/`SaveSnapshot` is after `.first`, so outside H7's scope: (ii).
     - N1's wand then answers `(true, nil)` at H7's restart, and the restart takes the discard branch.
   - **(ii) Outside a clean incarnation the end is `lg.Fatal`, WT-1 included; its proof is an open item.** This is the
     restart after a torn `Save`/`SaveSnapshot` of a WAL with saved history, outside H7's `.first` phase.
     - If `Unsaved` errs or answers `false`, the WAL is kept, and the restart branch runs `openWALFromSnapshot`.
     - On a torn `Type`, `ReadAll`'s `default` arm returns "unexpected block type" (`wal.go:758`).
       `openWALFromSnapshot` calls `Logger.Fatal` on any `ReadAll` error but `ErrUnexpectedEOF`
       (`bootstrap.go:842-843`). That is an exit, which `Robust` allows (`AngelicExit`), not a panic.
     - WT-1 ends there too: etcd-grove-03's Go test (#84 7505444725; fork `94728676f`, upstream `f061acd09`) found
       `Logger.Fatal` from `openWALFromSnapshot`, exit 1, in every restart, including one where `ValidSnapshotEntries`
       reads past the torn record to a later snapshot record; `recoverSnapshot`'s `Logger.Panic` (`bootstrap.go:535`)
       never fired. The earlier `Panic` (`notes/axiom-review/b4-walcrash/results.md:26,59`) is under reconciliation
       by etcd-grove-03, unresolved.
     - Nothing in the proof gives the never-torn wand there: W1 exempts bytes 8-9, and a crash with `H ≠ []` mints no
       `walCleanI`. So the crashed case must be shown to reach the `Fatal`: the open item in `notes/STATUS.md`, "WT-1"
       (owner etcd-grove-03; route: `tornLaw`'s server half; `blocks-proof: yes`, for `hNSC`'s crashed restart). H7
       states no obligation for it.
   - **(iii) "First `Save`" is widened to "first `Save`/`SaveSnapshot`"** (a joining member's first WAL operation can be
     `SaveSnapshot`). A crash inside either is outside H7's scope, by (i), and is under (ii)'s open item.
   - Rev. 3's "the last frame of the only segment" is dropped: a frame with a torn `Type` still passes the CRC, so
     frames can follow it.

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

## F5's fork caveat (to go in `notes/`, with N1's entry) (rev. 3: widened, coordinator-E #84 7504372591; rev. 4: no hardware claim, #84 7504721482)

`bootstrap.go:89-91` (the fork's `Unsaved` fix): on an `Unsaved` error, Go logs a warning and **keeps** the WAL
(`haveWAL` stays `true`), and the restart branch runs on it. This is the upstream behaviour the fix removes, reached
again in two cases:

1. **A transient read error.** This is outside `NoIoErr`, which theorem A's file system excludes.
2. **(rev. 3) A torn first `Save`, with no I/O error.** `Unsaved` can answer `(false, err)` in the file model.
   - **Torn `Type`, an Unmarshal error.** The frame's `Type` field (bytes 8-9, which W1 leaves out of its claim,
     `W1Bytes`) is torn while its data survives. The result is an Unmarshal error that `isTornEntry` does not rescue
     (`decoder.go:128-131`: no sector of the frame is all zeros).
   - **"unexpected block type 0"** (`unsaved.go:84`).
   - Both need a tear inside one sector: bytes 8-9 lie in one aligned 8-byte word, since frames are 8-byte aligned.
     It is a tear the per-byte model of theorem A allows (`SectorWhole`, which would exclude it, is not
     assumed, and is known false on the stock-ext4 configuration): `GooseLang/Ext/Fs/Assumptions.lean` records that one
     `pwrite` can reach disk torn mid-sector there (mechanisms A and B). Rev. 3's claim that sector-atomic disks
     never give it is dropped.
   - The record of the case is `nonissues/etcd-wal-torn-tail-mid-sector.md` (and, for the torn `Type` byte,
     `nonissues/etcd-wal-torn-type-byte-unbootable.md`): liveness only, the `Save` was never acknowledged, so there
     is nothing for `issues/`.
   - It is outside H7's scope: the first WAL write belongs to the first image, whose commit ends the slot's `.first`
     phase (N6's Q-D item 4 (i)). It is the open STATUS item "WT-1" (owner etcd-grove-03).
   - Where it is reached, the end is `lg.Fatal` (an exit `Robust` allows), WT-1 included (Go test, #84 7505444725);
     the restart proof must show it (N6's Q-D item 4 (ii)).

In both cases (as far as code reading shows):
- **No acknowledged write is lost by this member.** A WAL with no completed `Save` means the member sent nothing
  before the crash (`bootstrap.go:79-88`'s comment, checked in `notes/etcd-crash-b4.md` §1).
- **Its restart may fail.** If the backend applied the boot entries before the crash (`notes/etcd-dist-d6.md`'s finding
  (1)), the restart starts raft with the backend's consistent index as `Applied`, above an empty log's commit. raft's
  `appliedTo` would then panic (code reading, not tested). With consistent index 0, it restarts with an empty log and
  the backend's `ConfState` (the pre-fix behaviour).
- After a torn first `Save`/`SaveSnapshot`, `openWALFromSnapshot` calls `Logger.Fatal` on `ReadAll`'s "unexpected
  block type" (`bootstrap.go:842-843`), an exit (WT-1's Go test, #84 7505444725; N6's Q-D item 4 (ii)).

**A W1 docstring to fix (rev. 4, coordinator-E #84 7504721482 item 3).**
- `Proof/go_etcd_io/etcd/server/v3/storage/wal/W1.lean:50-52` describes the torn-`Type` case as "a frame spanning a
  sector boundary, the type's varint before it and the data after". Frames are 8-byte aligned: the length word is 8
  bytes, and the encoder pads every record to a multiple of 8. So bytes 8-9 lie in one aligned word, and no sector
  boundary (a multiple of 512) falls between the `Type` field (frame offsets 8-9) and the data (offset 10 on), since
  offset 10 is 2 mod 8. The tear is one inside a sector.
- The fix is a docstring change only, with no change to any statement or fingerprint. Its replacement text is in the
  ledger entry "hNS H7: W1's docstring on the torn `Type` field" (2026-12-08); the module was built with it on the
  VM.
- It lands with H7's first Lean change, not now: coordinator #90's axiom review is pinned to `a11b5e5f6b`, and
  commits on top stay notes-only until then.

So it is a liveness or panic risk, not a data loss. It is recorded as a note on the fork patch, not as an `issues/`
entry (E's instruction).
