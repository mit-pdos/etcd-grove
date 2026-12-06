# B4-R R4, phase 1: blocker A (`srvFilesLent` with `notCrashed` and a later), 2026-12-05

Branch `b4r-r4/2026-12-05`, off `b4r-lean/2026-12-05` (`7fe545aaa9`). This answers item A of our v2 review
(#50 7430584424). It is a prototype and the decision point for R4. No trusted text, no axiom, no linked `sorry`.

## The decision

- **`srvFilesLent`'s opening takes `notCrashed` and gives it back.** It gives the timeless rows `RowsT o` now,
  and the persistent rows `RowsP o` under a later. It is generic in the phase type `Ph` (`[LE Ph]`) and in the
  witness `Wt : Ph → IProp`.
- **The witness must be generic.** v2's `ghost_var γp ½ o` alone is enough for the graceful instance, but not for
  the keep slot. The slot's body is `∃ ph, srvKeepPh γph ½ ph ∗ srvKeepAt … ph`. Only code's half of the slot's
  phase pins `ph` to the `.restart false _` arm that holds the rows. So the slot's witness is
  `srvKeepPh γph ½ (phOf o) ∗ ghostVar γp ½ o`, and the slot's phase steps with the rows' phase.
- **The callee updates need crash-aware (`…Nc`) forms**, in bbolt's `ncAU` shape (K-8c): `notCrashed -∗
  AU <{α}> @ M, ∅ <{β, COMM notCrashed ∗ Q}>`. A plain `AU` hands its accessor no `notCrashed`, and no opening of
  `inv (P ∨ crashed ∗ Q)` works without it. Code holds no other token that could stand in for it.
  - **`wal.Exist`'s form was cheap.** Its proof already holds the token at the start step. The changes:
    `walInv_stepNc` and `walInv_existStartNc` (ExistPin; the old `walInv_existStart` is now derived from the new
    one), `wal.Exist.wp_core`'s `hA` takes and returns the token. Step 0 (`ff8cdee506`): no twin spec, `wal.Exist.spec`
    itself is the crash-aware form (ledger 2026-12-05), plain callers pass `wal.Exist.au_nc` of their plain update
    (BootFsLaws, RestartWalProbe, the WAL tester's Boot: one line each); `specNc`/`ExistNc.lean`/`wp_proofNc` gone.
  - **The other callees should go the same way** wherever the commit is a ghost step under `wp_notCrashed_acc`.

## Phase type: parametric, with `RowPh` proposed

- **`srvFilesLent` takes any `Ph` with `[LE Ph] [Std.IsPreorder Ph]`**, as #50 7434781272 constraint 1 asks.
  `Std.IsPreorder` is from Lean core; this repository has no Mathlib, so there is no Mathlib `Preorder`.
  Reflexivity is what a step that leaves the phase unchanged uses (`wal.Exist.wp_filesLent`).
- **The proposed concrete type is in `SrvFilesLent.lean`**: `WalPh := files (dropped : Bool) | handle`,
  `BkPh := settled | open0 | stopped | renamed j | settledS j | open1 j`, and `RowPh := ⟨w, b⟩`.
  - The order is by rank, with the snapshot index agreeing between indexed `BkPh` phases.
  - The `Std.IsPreorder` and `Pos.Countable` instances are proved, and `RowPh.init := ⟨.files false, .settled⟩`.
  - This is the v2 order plus the review's drop bit. A later change to the constructor list touches only these
    instances, not the carrier or its lemmas.

## Before/after (`InvCrashImage.lean`)

```lean
-- before
def srvFilesLent (Nk : Namespace) (Rows : Bool → IProp GF) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ |={E, E \ ↑Nk}=> ∃ o : Bool, Rows o ∗
    ∀ o' : Bool, ⌜o = true → o' = true⌝ -∗ Rows o' ={E \ ↑Nk, E}=∗ True)
-- after
def srvFilesLent {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF) :
    IProp GF :=
  iprop(□ ∀ (E : CoPset) (o : Ph), ⌜(↑Nk : CoPset) ⊆ E⌝ -∗ Wt o -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
    |={E, E \ ↑Nk}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ RowsT o ∗ ▷ □ RowsP o ∗
      ∀ o' : Ph, ⌜o ≤ o'⌝ -∗ RowsT o' -∗ ▷ □ RowsP o' ={E \ ↑Nk, E}=∗ Wt o')
```

## What is proved (`SrvFilesLent.lean`, `RestartWalProbeLent.lean`)

- **`srvFilesLent_of_acc`**: any accessor (`notCrashed` in and out, `▷ B` out and back) whose body lends the rows
  (`srvLentLens`) is a `srvFilesLent`.
- **Keep slot, `srvFilesLent_keep`**: `srvKeepInv` meets `srvFilesLent srvKeepN`, opened through
  `srvKeepInv_acc`. It takes one hypothesis, `srvArmLends (srvKeepAt …) phOf γp RowsT RowsP`: the arm at
  `phOf o` holds the rows' phase half, the rows, and a rest that takes back the rows of any later phase.
  - Today's `.restart false` arm does not meet it, because it holds no rows yet. 03's `srvKeepRF` restated with
    `ghostVar γp ½ o` will meet it.
  - `srvArmLends_template` shows an arm shape that meets it, so the hypothesis is not vacuous.
- **Graceful instance**: `srvFilesLent_own_alloc` (a fresh `inv Nk` over
  `∃ o, (ghostVar γp ½ o ∗ RowsT o ∗ □ RowsP o) ∨ ghostVar γp 1 o`) and `srvFilesLent_own_back` (it closes the
  invariant on the full variable and returns `RowsT o ∗ ▷ □ RowsP o`).
- **Both instances need `∀ o, Timeless (RowsT o)`.**
- **First consumer, `wal.Exist.wp_filesLent`**:
  - pre: `Wt o ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walFilesH a ∗ walAreaHeld a qp`;
  - hypotheses: `↑Nk ⊆ walAuMask`, and the row lens `walRowAt RowsT a iw o` (the WAL at the outer-binder
    incarnation `iw`, `d.H ≠ []`);
  - post: `b = true` and everything back;
  - it uses `wal.Exist.spec`, which the WAL Link proves (`wal.wp_Exist`); the lemma itself is not used yet.

## Open (for point 3/1/4 and 03)

- **`RowsP` comes back under a later** (`srvFilesLent_own_back`). A graceful caller that needs the invariants
  outright takes them from its own copy.
- **`phOf : Ph → SrvKeepPh`** ties the backend phase to the slot's `.restart false open` bit, so
  `settled → open0` also steps `.restart false false → .restart false true`.
- **`walFilesH`** is defined in `RestartWalProbeLent.lean`. It moves to `InvCrashImage.lean` with point 1.

## Plan for point 1: gap 3(a) (#50 7435042343, corrected by 7435121153/7435131565)

- **The fact is `⌜d.pur = 0⌝`, not `walPurBound`.** worker-b57933be found that the server never purges a WAL file:
  `MaxWALFiles ↦□ 0` is in `srvMonitorsOff`, so `pur = 0` holds in every generation and a crash's cut is forced
  to 0.
- **Point 1's `walFilesK`** (the server's rows only, never the generic WAL) carries `⌜d.pur = 0⌝` and the synced
  mark's slot.
- **No read-invariance lemma is needed.** `bootstrap`'s reads do not change. The graceful restart also stays as
  it is (`walFilesAt`, `cut = 0`).
- **What phase 1 shows.** The carrier does not mention the rows' contents. The first consumer's lens
  (`walRowAt`) asks only for `walDiskAtI a.dir iw d` and `d.H ≠ []`. So point 1's `walFilesK` changes neither
  `srvFilesLent` nor `wal.Exist.wp_filesLent`.

## Point 3: stopped on three design questions (2026-12-05, after step 0 at `ff8cdee506`)

Point 3 (`.recover`: the old backend in crash mode, the lent `OpenSnapshotBackend`/`RecoverSnapshotBackend`, `<j>.snap.db`
in the slot) needs three decisions of etcd-grove-03 before any statement is written. What the code says:

- `OpenSnapshotBackend`'s proof (`Proof/.../storage/OpenSnapshotBackend.lean:82-111`) renames with the path-level
  `os.Rename.spec` (`fileAt src D ∗ bPath γ dst`, whole claims, no AU), then `syncDir` (`Spec/.../storage/syncDir.lean`):
  a plain triple, `osLogLb n` in, `osCommitLb n` out. There is no atomic step at the sync.
- The AU rename is `os.Rename.specFileSnc` (`Spec/os/RenameS.lean:90`): two claims `(j, N) ≠ (j', N')` (here `J`,
  `.only [<j>.snap.db]` and `.only [db]`), the caller holding `q1`/`q2` across the call, the update the rest `r1`/`r2`
  (`q + r = 1`, both positive), the outcome `renFileOut` given to the caller's `Q o`.
- `newFileM` takes `onFs (nameAtF db is)`, the whole claim on `db`, before its AU (`InvNew.lean`, route R).
- `wp_notCrashed_acc` (Perennial `GooseLang/NotCrashed.lean:142`) gives `notCrashed` before any non-value expression at
  any mask, not only at an atomic one. A ghost step that opens `srvFilesLent` can therefore happen between two calls.

**Q1. The sync has no atomic step.** Proposal: there is no `renamed j → settledS j` step of its own. The `renamed j` row
(the joint old-or-new crash promise) stays true after the sync, and `newFileM`'s opening steps `renamed j → open1 j`
directly, given the persistent `osCommitLb (x+1)` that `syncDir` returns. `settledS` stays in `BkPh`, unused by
`.recover`'s chain (or a ghost step after `syncDir` through `wp_notCrashed_acc`, if 03 wants the slot at `settledS`).

**Q2. The `renamed j` row cannot hold a fraction of the name claims.** The rename's update returns its `r1`/`r2` to the
caller's `Q`, and `newFileM` then needs the whole `db` claim from code. So the claims are code-held (as
`walFilesH`, and as the review's "name claims out of the backend rows"), and the row must state the crash outcome
persistently, jointly for both names (R1.4 c4). `nameCrash` (`FileDur.lean:110`) is per name. Proposal: a persistent
`nameCrash2 h J [db, <j>.snap.db] P n` (one `CrashLeaves` over both names, `P` the pair `(i0, is)` or `(is, none)`), built at
the rename's commit from `renFileOut`'s log entry. This is the crash lemma's vocabulary (03's), so it is 03's call.

**Q3. Layering of the two storage specs.** They cannot name `srvFilesLent`/`RowPh`. Proposal, generalized in place (no
twin): the rename's resources become caller-supplied: inode-level binders (`R J h h' is i0`) and the `osAUnc` the
caller builds (the plain instance, today's `applySnapshot`, commits unchanged and keeps the fractions). The sync is
untouched (Q1). The new open is `OpenBackend.spec`'s `md` as a binder (crash mode for `bootstrap`, `.plain` for
`applySnapshot`). Their post loses `renamedDur` only in the lent caller's reading: the caller gets `osCommitLb` and
`renFileOut`. `applySnapshot`'s proof changes accordingly. Alternative: keep the path-level spec and give
`bootstrap` the whole claims (no lent rename). Then a crash between the rename and the open finds the rows at `stopped`,
which is false once the rename is logged. So this alternative is unsound for B4-R.

Also for 03 (from the review, still open): the old backend's crash-mode open changes `bootstrapBackend`'s post mode tag
(`bootNewPoolM … (some i0)`), which `bootOkR` (reached by `axiom bootstrap.wp_proofRestart`) cannot take. Proposal:
a `bootOkRK` beside `bootOkR`, over `restartOkL` and the tag, used only by the crash contract.

## Point 3, decided (etcd-grove-03 #50 7435969234, 7436041173); Q3 done first (2026-12-05)

Decisions: Q1 no `settledS` step (`renamed j → open1 j` at `newFileM`'s opening with `syncDir`'s `osCommitLb (x+1)`;
remove `settledS` from `BkPh` unless an instance needs it); Q2 the existing `nameCrash2`/`bkRenNameF` extended to the
two claims, the pair `(i0, is)` or `(is, none)`, minted at the rename's commit; the `renamed j` row holds no name
claims (code keeps them, `newFileM` needs the whole `db` claim), only the joint promise and the settled files'
persistent facts; Q3 the two storage specs generalized in place; Q4 one source, `bootOkR := bootOkRK … <plain tag>`
(`rfl` check, then the `nomention` scan, then coordinator-E's sign-off before landing). The certificate law is an
explicit hypothesis of the wiring until the batch-lock image row lands (#50 7436498119, option (A)).

**Q3 (ledger 2026-12-05 "the snapshot backend's rename lent to the caller").**
- `backend/RenStep.lean` (defs): `renStep src dst γ Qr` (the caller's `osAUnc` family over halves of the two claims,
  inode-level binders `R d bs bt j j' is i0 h h'`; trivial when `theFs = none`), `renStep_plain`, `fileAtI`,
  `fileAtI_fileAt`, `renameEntF_persistent`.
- `os.Rename.spec` takes `renStep … Qr` and returns `∃ is, fileAtI dst is D ∗ … ∗ Qr is`. Its proof is
  `specFileSnc`'s core (`Proof/os/RenameFileCore.lean`, `os.Rename.fileSnc_core`, the body moved out of
  `RenameS.lean`, which now cites it; the private whole-claims `rename_fileNE` is gone).
- `OpenSnapshotBackend.spec`: binders `bm Qc Qr`, pre `openPre … bm ∗ renStep … γo Qr ∗ (∀ is, Qr is -∗ fileAtI dst is D
  -∗ renamedDur -∗ newFileM dst … bm)`, post `newPostKM … bm.tagOf ∗ … ∗ openOutM … bm`. `RecoverSnapshotBackend.spec`:
  the same through `rsbRecPreM` (`rsbRecPre` kept, `rsbRecPre_M`). Plain corollaries, today's text word for word:
  `OpenSnapshotBackendPlain.lean`, `RecoverSnapshotBackendPlain.lean`; `SnapApplyWalk` (applySnapshot) and
  `recoverSnapshot` call them (one line each).

**Q4 (ledger 2026-12-05 "`bootOkR` from one source"; commit `4730a6cc82`; signed off by coordinator-E, #50 7436969112).**
`bootNewPoolM … t` (`isStopChansM … t`), `bootNewPool := bootNewPoolM … none` (`abbrev`); `bootOkRK … t Rw` (`Hnew` at
`t`), `bootOkR … Rw := bootOkRK … none Rw`, `bootOkR_eq` by `rfl` (built). Full VM build 73919 jobs, exit 0.
- **Reach scan** (fresh, every root: 10189 roots; `vmlake env python3 etc/tcb-report.py --collection <scan>` with
  `nomention` of `bootOkR bootOkRK bootNewPool bootNewPoolM renStep fileAtI os.Rename.spec rsbRecPreM rsbRecPre`):
  one axiom mentions the changed definitions, `bootstrap.wp_proofRestart`, through `bootOkR`, `bootOkRK` and
  `bootNewPoolM` (`bootNewPool`, an `abbrev`, is unfolded away). Polarity: **post** only. `bootOkR` occurs in
  `bootstrapRestartContract`'s two triples (`InvRestart.lean`, the success branch `⌜err = nil⌝ ∗ bootOkR …` of
  each RET), which `bootstrap.specRestart` concludes. No axiom mentions `renStep`, `fileAtI`, `os.Rename.spec` or
  `rsbRecPre(M)` (Q3's new text reaches no axiom).
- Next: Q2 (`nameCrash2` over two claims), Q1 (`BkPh` without `settledS`), the `.recover` rows.

**Q1 done, Q2's vocabulary done, Q2's claims STOPPED for etcd-grove-03 (2026-12-05; ledger "`BkPh` without
`settledS`; `nameCrash2` over the rename's two claims").**
- **Q1.** `BkPh` is `settled | open0 | stopped | renamed j | open1 j` (rank `open1` 4; `idx`; docstring). Nothing used
  `settledS`.
- **Q2, vocabulary.** `CrashLeaves2 h h' j j' b b' P n` (two histories, one `K` over `h.ents ++ h'.ents`), `nameCrash2 h h'
  j j' b b' P`, `crashLeaves2_entry` (a region of two claims), `nameCrash2_crash` (two claims, any fractions, both back).
  `bkRenNameF` holds the two claims (`.only [db]`, `.only [<j>.snap.db]`, own 1 each) and `nameCrash2 h h' J J db
  <j>.snap.db Pren`; `bkRenRow_crash` returns both claims; `bkRowNext.law` unchanged (its renamed case drops the second).
- **The mint (pure + logic, `InvCrashImage.lean`):** `NamesH.valAfter_log` (a history with one more entry writing the
  name), `crashLeaves2_rename` and `nameCrash2_rename`: `nameCrash hd J db (durNamed i0) ∗ nameCrash hs J snap (durNamed is)
  ⊢ nameCrash2 (hd.log x e cd) (hs.log x e cs) J J db snap Pren`, given that `e` writes both names, `cd !! db = is`,
  `cs !! snap = none` (the rename's `claimOut` histories). Not yet used (the lent `renStep`, step 4).
- **The question (why stopped).** 03's ruling (#50 7436041173) has `bkRenNameF` hold **no** claims. Then the renamed row
  has no crash law: `crashRest_region'` (and so `nameCrash_crash`, `nameCrash2_crash`) needs the old generation's claim at
  some fraction (`claims_lookup` ties its history to the authority's; a persistent promise over a history excludes nothing
  logged after it), and `bkRowNext.law`'s post returns the claim. The same holds of `.stopped` and of every phase while the
  claims are out of the rows. Today `os.Rename.spec` (`fileAt src D ∗ bPath γ dst ∗ renStep …`) and so
  `OpenSnapshotBackend.spec` hold both claims whole in code across the call. The ruling's premise ("`newFileM` needs the
  whole `db` claim from code") predates B4-R N1: the crash-mode `newFileM` takes the claim inside its update. Candidates:
  - **(F) fractions.** The rows keep a fraction `r` of each claim from `.open0` through `.renamed j`; code holds `q`
    (`q + r = 1`). The storage specs take the claims at the caller's `q` (`os.RenameS.specFileS`'s shape: the caller's
    `osAU` gets `r` from its own row, not from the proof's split), so `os.Rename.spec`/`renStep` change again (Q3's text);
    the crash-mode `newFileM`'s update (N1) merges code's `q` (captured when the update is built) with the row's `r`.
    `bkRowNext.law`'s post becomes `∃ N dq h` (only used to close the old generation's state).
  - **(W) whole claims in the rows**, the rename taking them only inside `renStep`'s update (N1's pattern for rename).
    Needs an `os.Rename` spec with no fraction outside the update across the call (`specFileS` requires `q1 > 0`): a new
    file-extension spec (`GooseLang/Ext/Fs`, this repository's), like N1's `wp_osOpenFileSA`.
  The prototype keeps the claims in `bkRenNameF` (own 1), the closest to today's text, until 03 decides.

**(F) decided (etcd-grove-03 #50 7437431476, withdrawing 7436041173; Q1/Q2 texts OK'd); the rename revised
(ledger "(F): the rename's claims at code's fraction").** `os.Rename.spec` takes `fileAtQ src c1 D ∗ bPathQ γ dst c2 ∗
renStep src dst γ s1 s2 Qr` with `fracRest c s` (`c + s = 1`, or `c = 1` and no share) and `src ≠ dst`, and gives
`fileAtI dst c2 is D ∗ fileFreeQ src c1`; `renStep`'s update is over code's lent `l` plus the caller's share `s`
(`fracPlus`). `OpenSnapshotBackend.spec`/`rsbRecPreM` pass `none none`/`1` (plain) for now.

**START HERE (2026-12-06, session b4r-r16; branch `b4r-r16/2026-12-06`, off `origin/lean` `bf49d5b698`). The lent `Open`,
`ReadAll` and `Repair` (R13's call table: `openWALFromSnapshot`'s calls before `RecordSnapshotDrop`, the torn arm's
`Repair` included).**
- **New defs module** `Proof/go_etcd_io/etcd/server/v3/etcdserver/RestartWalOpenLent.lean` (ledger 2026-12-06 "new lent
  forms `wal.Open.wp_filesLent`, …"; not linked yet; the plain specs unchanged, the lent forms proved from them):
  - `walRowUnl RowsT a iw P o`: the lens, R9's `walRowAt` with an `unl`-updating put-back (`∀ u, walDiskAtI a.dir iw
    { d with unl := u } -∗ RowsT o`) and a pure fact `P d`. `Open`'s and `ReadAll`'s commits only raise `unl` (R12),
    `Repair`'s commits unchanged: all three close at the same phase `o`.
  - `srvWalRowT_unl id B dr`, `srvRowsT_unl id B KT KB dr b`: the restart rows at `⟨.files dr, b⟩` give it, with `P d :=
    walFilesFactsC id B.cid B.σ (if dr then walRestartHist B.Hs else B.Hs) d ∧ d.cut = 0 ∧ d.pur = 0` (none reads `unl`;
    named, synced and the crash token carried). `walFilesFactsC_commitMono`: `ReadAll`'s `walCommitMono (d.H.map toM)`
    from it.
  - `walRowUnl_auNcOpen`/`_auNcRead`/`_auNcRepair`: the crash-aware updates the three plain specs take.
  - `wal.Open.wp_filesLent`, `wal.WAL.ReadAll.wp_filesLent`, `wal.Repair.wp_filesLent`: the plain pre with `Wt o ∗
    srvFilesLent …` in place of the update (the plain resources as the plain spec has them, at `a.R a.jr a.r a.dir`), the
    plain post at `Q x := ⌜∃ d, x = some d ∧ P d⌝ ∗ Wt o` (`ReadAll`: `⌜P d⌝ ∗ Wt o`), `Wt o` back at the same phase.
    `ReadAll`'s other premise, the newest pair `s` or `walTornI a.dir iw`, is the caller's: `□ (⌜∀ d, P d → some s =
    walNewestPair …⌝ ∨ walTornI a.dir iw)` in the lent pre (no row holds it; R11's note: a lent
    `recoverSnapshot`/`ValidSnapshotEntries`, or the torn arm's `walTornI`).
- **Next:** a lent `openWALFromSnapshot` over these and R13a's `RecordSnapshotDrop` (`srvRowsT_drop`), once R13a's base is
  green; the `.files true → .handle` step (R11's (1)).
## R13: crash-mode cores (design, 2026-12-06, session b4r-r13; branch `b4r-r13/2026-12-06`)

Goal: prove `bootstrapCrashContractK`'s `.kept`/`.recover` (`CrashContractK.lean`) the way the plain contract is proved:
cores over the callees' specs, then an assembly (`bootstrapCrashContract_of_core`, `Spec/.../bootstrapRestartBranch.lean:376`).
**Finding: the cores cannot be stated over today's `bootstrapBackend.specRestartAtM` (`Spec/.../bootstrapBackendRestartAt.lean:235`),
and the target has no law for the torn revival (G-R13a, G-R13b below).** Both need decisions from etcd-grove-03/coordinator-E;
nothing in Lean was changed.

### The core statements (to write in `Spec/.../etcdserver/bootstrapRestartBranchK.lean`, spec tier)

- `bootstrap.specRestartBranchK : Prop`: `∀ [ReceiptBoundLe GF (2 ^ 60)] cfg U γ id N dir ps`, the raft-name premises of
  `specRestartBranchAt` (`:53`: `γ.vs = ps`, `bootGo.ps`, `Nodup`, `0 ∉ ps`, `id ∈ ps`, `srvBootLogOk`, `id = bootGo.id`,
  `idRaftOk`, the peers' URLs), then `isPkgInit … ⊢` the body of `bootstrapCrashContractK.kept cfg U γ id N dir` (its `□ ∀`
  and pure conjuncts, word for word). `bootstrap.specRestartRecoverK` is the same for `.recover` (as `specRestartRecoverAt`,
  `:142`). The assembly `bootstrapCrashContractK_of_core` then needs only `iintro`/`isplit`. It has no `Fw` and does not
  unfold the files, because the K contract already holds the cores' resources. It is `kept_of_core` (`:241`) without
  the `srvFilesRTA` step.
- Their proofs `bootstrap.wp_proofRestartBranchK`/`wp_proofRestartRecoverK` (`Proof/.../bootstrapRestartBranchK.lean`)
  take the callee specs of `wp_proofRestartBranchAt` (`Proof/.../bootstrapRestartBranch.lean:164`) with these swaps:
  - `hBack : bootstrapBackend.specRestartAtM …`, in place of `specRestartAt`;
  - `hEx`/`hUn`/`hWD` through the lent wrappers (`RestartWalProbeLent.lean:104,159,214`);
  - `bootstrapWALFromSnapshot` through a lent core (below);
  - plus hypotheses (H1)-(H4).

### The path, call by call (WAL phase, backend phase of code's witness `Wt`)

| step (plain proof's numbering) | call | discharged by | `Wt` before → after |
|---|---|---|---|
| 1-5 | logger, `TouchDirAll` ×2, `bootstrapSnapshot`, `NewRoundTripper` | as plain (no WAL, no backend file) | `⟨.files false, .settled⟩` |
| 6 | `wal.Exist(WALDir)` | `wal.Exist.wp_filesLent` (proved; `walRowAt` at `.files false` from `walFilesK`'s facts) | unchanged |
| 8 | `wal.Unsaved` | `wal.Unsaved.wp_filesLent` (proved) | unchanged |
| 12 | `bootstrapBackend(cfg, true)` | `specRestartAtM` with `Fx := Wt ⟨.files false, .settled⟩ ∗ onFs (nameAtFQJ … srvRowShare B.i0 B.J)`, `md0 := srvBootMd0 …`, `Qc0 := Wt ⟨.files false, .open0⟩ ∗ onFs (nameAtFQJ …)` (the law `srvOpen0Law` at `w := .files false`), `bootIcLaw` (contract); `.recover`: `Qs := Wt ⟨.files false, .stopped⟩ ∗ …` by `srvStopLaw`, `Kp`, `srvRecLaw` at `(j, Ds)` with `bmJ := srvBootMd1` | `.settled → .open0` (kept) / `→ .stopped → .renamed j → .open1 j` (recover) |
| 12, inside | `recoverSnapshot` → `wal.ValidSnapshotEntries(WALDir)` | **G-R13a**: needs the WAL row, but by then its witness is inside `Qc0`/`Qs` | — |
| 12, torn arm | the revival (`specRestartAtM`'s take) | **G-R13b**: the take's bundle needs a recovery law at the revived pair, and in `.kept` a stop law | — |
| 14 | `IsDirWriteable(WALDir)` | `bootstrapWalDirWriteable.wp_filesLent` (proved) at `⟨.files false, b⟩`. First take the witness out of the open's output: `openOutM`'s `.crash` arm holds `Qc` as a conjunct (`InvOpen.lean:170`), so this needs a small split/put-back lemma on `bootBackendRowsRX`, like `bootBackendRowsRX_mono` | unchanged |
| 16 | `bootstrapWALFromSnapshot` → `openWALFromSnapshot`: `wal.Open(&walsnap)` | lent `Open`, to write in `walRowAt_auNc`'s pattern with `Open`'s update: `unl` raised, the rest of the state kept (the row's `walFilesK` does not read `unl`) | unchanged (`.files false`) |
| 16 | `ReadAll` (R12: raises `unl`; premise: the newest pair, or `walTornI`) | lent `ReadAll`, to write. The premise comes from the row's `d`: `walFilesK`'s facts give the read, and the newest pair (`walNewestPair (walValidSnaps …)` of `d`) or `walTornI` is a disjunction, as in `walFilesSnapT_cases`. On `ErrUnexpectedEOF`: `Close`, then `Repair` (lent; its update commits the state unchanged), then loop | unchanged |
| 16 | `RecordSnapshotDrop` | **(H1)** R13a's `RecordSnapshotDrop.wp_filesLent` (`b4r-r13a/2026-12-06`) | `.files false → .files true` |
| 16 | the open WAL becomes the handle | **(H2)** `bootstrap.walHandleStepK.law` | `.files true → .handle` |
| 16 | `catchUpWithBackend` (the fork's; it reopens through `openWALFromSnapshot`) | expected to be its no-op arm: `.kept` has `i ≤ σ.commit`, `.recover` has `i < σ.b = j`. Check this against `bootstrapWALFromSnapshot.spec`'s proof; if it does reopen, (H2) is also needed in the reopened form | unchanged |
| 18-26 | `bootstrapCluster`, `bootstrapStorage`, `Finalize`, conf state, `bootstrapRaft` | as plain, with `wal.restartOkL … h` in place of `wal.restartOk` (`bootOkRK`'s `some _` arm, `InvRestart.lean:757`). **(H4)**: these callees' specs take the whole `wal.restartOk`. Either restate them at the lent form, or rebuild `wal.restartOk` for each call with `wal.restartOkL_bundle` from the row's `walHistH h …` (opened from `srvFilesLent` at `.handle`) and lend it back afterwards. None of them runs an update on the WAL before `NewServer` | `.handle` |

### Hypotheses of the core lemmas (internal; none becomes a `Link` variable or an axiom)

- **(H1)** `RecordSnapshotDrop.wp_filesLent`: R13a's statement, taken verbatim once it is pushed. Until then the core
  states the form it expects: pre `Wt ⟨.files false, b⟩ ∗ srvFilesLent … ∗` the open WAL's `walOpeningF`/read state;
  post `Wt ⟨.files true, b⟩`, with history `d.H ++ walDropOps (walPendDrop Hs)`.
- **(H2)** `bootstrap.walHandleStepK.law : Prop`, in a new defs module `Proof/.../etcdserver/CrashCoreLaws.lean`. For the
  open, read and dropped WAL `w` over the area `B.a`: `Wt ⟨.files true, b⟩ ∗ srvFilesLent … ={⊤}=∗ ∃ h, srvHdlShot B.γhw h ∗
  ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗ wal.restartOkL cfg id cid w h σ Hs ∗ Wt ⟨.handle, b⟩`.
  It consumes the row's `srvHdlPending B.γhw` (`srvHdl_shoot`). Proving it needs the WAL layer-1 handle room (R11 (1)).
- **(H3)** (G-R13b) the revival's crash-mode law: `srvRevLaw cfg Wt B md0 md1 Kp := □ ∀ j Dj, …`, `srvRecLaw`'s shape at
  every revived pair `(j, Dj)`; in `.kept` also a stop law and `Kp`. Not in the target (CrashContractK's header: "Open:
  the revival's take").
- **(H4)** the lent forms of the callees after the open, or a lend-and-return lemma for `wal.restartOk` (see the table).

### G-R13a: `ValidSnapshotEntries` inside `bootstrapBackend` cannot read the lent rows

`specRestartAtM` passes the WAL's files, as an owned form `Fw a id cid σ Hs`, to `recoverSnapshot.specAtM` (`Spec/.../
recoverSnapshot.lean:307`), which passes them to `wal.ValidSnapshotEntries.specFilesAt nt Fw Ph Tk` (`:144`). In crash
mode the files are lent. Reading the WAL row goes through `srvFilesLent`'s opening, which takes code's witness `Wt o`.
At `OpenBackend` the witness went into the open's frame (`srvOpen0Law`: `Qc0 = Wt ⟨w, .open0⟩ ∗ …`; `Qs` after the stop).
`bootstrapBackend`'s proof keeps that frame in the open's output (`openOutM … Qc0 md0`) when it calls `recoverSnapshot`.
So `Fw` alone cannot hold the witness, and no instance of `Fw` satisfies `specFilesAt`. The torn arms are a second
problem: `specFilesAt`'s and the torn arm of `specRestartAtM`'s post return the owned `walFilesTorn a …`, which lent rows
cannot give.

Proposed: restate `specRestartAtM` (and `recoverSnapshot.specAtM`, `specFilesAt`) with:
- (i) the files form indexed by the open's code-held frame (`Fw : IProp GF → WalA GF → … → IProp GF`; the plain form
  ignores the frame). `bootstrapBackend`'s proof moves `Qc0` (resp. `Qs`) out of `openOutM`'s `.crash` arm into the
  form around `recoverSnapshot`, and back after it;
- (ii) the torn arm at a form `FwT` (plain: `walFilesTorn`; crash: the lent rows plus the persistent `walTornI`).

A lent `ValidSnapshotEntries` at `⟨.files false, b⟩` then follows in `walRowAt_auNc`'s pattern. Its update must be
crash-aware, as `IsDirWriteable.specWal`'s is. This changes proved specs (`wp_proofRestartAtM`,
`recoverSnapshot.wp_proofAtM`). No axiom reaches either; re-scan when changing them.

### G-R13b: the target has no law for the torn revival

`walFilesK` may be torn. On torn files `ValidSnapshotEntries` may return a pair above the backend's index, and the
recovery then opens the revived `.snap.db`. That needs `specRestartAtM`'s take with its bundle at that pair (`bkRecParts …
(bmJ j Dj)`), and the target gives no law for it: `.kept` has neither a stop law nor a recovery law, and `.recover` has a
recovery law only at `(j, Ds)`. The take's token itself can be built as in plain mode, because the contract keeps
`snapDirPre` and `monoNatAuthOwn γm` (`srvSnapTake`). Fixing this needs a fourth law in both cases: a target text change,
which etcd-grove-03's dist/crash would discharge (R7's gap 3).

### `srvHdlShot B.γhw h` in the posts

In both posts, inside the `∃ h` (`CrashContractK.lean`, the `bootOkRK … (hw := some h) ∗ ⌜tie⌝` of `.kept` and
`.recover`), the post becomes `… ∗ srvHdlShot B.γhw h ∗ ⌜tie⌝`, so that the caller can tie code's `h` to the row's
(`srvHdlShot_agree`, `walH_eq_of_key`). This is a defs text change of the target, so it needs a ledger entry first.
R10's scan found no axiom reaching `CrashContractK`; re-scan (`nomention bootstrapCrashContractK`, `srvHdlShot`) when
making the change. Not made yet: nothing proves the contract, so nothing needs it before the cores exist.

### G-R13a, decided: the files form at the open's frame (R14, 2026-12-06, session b4r-r14; branch `b4r-r14/2026-12-06`)

Ledger 2026-12-06 "`specRestartAtM`, `recoverSnapshot.specAtM`, `specFilesAt`: the files form at the open's frame".
Three proved specs restated in place (no twins), their proofs redone; the plain instances unchanged in meaning
(`specRestartAt_of_M`, `recoverSnapshot.specAt_of_M`, `specFilesAt_R`/`_T` at `Fw := fun _ => Fw'`,
`FwT := walFilesTorn`). No axiom, `Link` variable or top-level statement changes.

**New vocabulary** (`Spec/.../etcdserver/bootstrapBackendRestartAt.lean`, beside `bkRecParts`):
`openFrameM (md : BMode HasLC.hasLC GF) (Qc : IProp GF) : IProp GF`, `True` at `.plain`, `Qc` at `.crash …`: the
frame `storage.openOutM … Qc md` holds. Lemma `openOutM_frame` (`Proof/.../bootstrapBackend.lean`): `openOutM … Qc md
-∗ openFrameM md Qc ∗ (openFrameM md Qc -∗ openOutM … Qc md)`.

**`wal.ValidSnapshotEntries.specFilesAt`** (`Spec/.../etcdserver/recoverSnapshot.lean`):
- before: parameters `(Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) Ph Tk`; pre `Fw a id cid σ Hs ∗
  walAreaHeld a qp ∗ …`; post `walAreaHeld a qp ∗ ((⌜err ≠ nil⌝ ∗ Fw a …) ∨ ∃ ps snaps, … ((⌜newest = base⌝ ∗ Fw a …) ∨
  ∃ s, ⌜…⌝ ∗ walFilesTorn a id cid σ Hs ∗ (Tk s.1 ∨ …)))`.
- after: parameters `(Fw : IProp GF → WalA GF → … → IProp GF) (FwT : WalA GF → … → IProp GF) Ph Tk`, a new binder
  `(Q : IProp GF)` (after `be`); pre `Fw Q a id cid σ Hs ∗ Q ∗ walAreaHeld a qp ∗ …`; post `walAreaHeld a qp ∗ Q ∗
  ((⌜err ≠ nil⌝ ∗ Fw Q a …) ∨ ∃ ps snaps, … ((⌜newest = base⌝ ∗ Fw Q a …) ∨ ∃ s, ⌜…⌝ ∗ FwT a id cid σ Hs ∗ …)))`.

**`recoverSnapshot.specAtM`** (same file):
- before: parameters `nt Fw Ph Tk` (`Fw` unindexed); pre `Fw a id cid σ Hs ∗ … ∗ Rh ∗ (recovery wand) ∗ …`; posts
  `(Fw a … ∨ ⌜nt = false⌝ ∗ walFilesTorn a …)` (error), `Fw a …` (success), `walFilesTorn a …` (torn).
- after: parameters `nt Fw FwT Ph Tk` (`Fw` indexed as above), a new binder `(Q : IProp GF)` (after `Ir`); pre `Fw Q a
  id cid σ Hs ∗ … ∗ Rh ∗ (Rh -∗ Q ∗ (Q -∗ Rh)) ∗ (recovery wand) ∗ …` (the held resource lends the frame for the
  `ValidSnapshotEntries` call, before any wand needs `Rh`); posts `(Fw Q a … ∨ ⌜nt = false⌝ ∗ FwT a …)`, `Fw Q a …`,
  `FwT a …`. `recoverSnapshot.spec := specAtM true (fun _ => walFilesR) walFilesTorn …`, `specT := … false (fun _ =>
  walFilesRT) walFilesTorn …` (the `Link`'s statements `recoverSnapshot.specT`, unchanged names).

**`bootstrapBackend.specRestartAtM`** (`Spec/.../etcdserver/bootstrapBackendRestartAt.lean`):
- before: parameters `nt Fw Ph Tk`; pre `Fw a id cid σ Hs ∗ walAreaHeld a qp ∗ …`; success post `… ∗ Fw a id cid σ Hs ∗
  Rk ∗ …`; torn post `… ∗ walFilesTorn a id cid σ Hs ∗ …`.
- after: parameters `nt Fw FwT Ph Tk`; pre `Fw (openFrameM md0 Qc0) a id cid σ Hs ∗ □ (Fw (openFrameM md0 Qc0) a … -∗
  Fw (openFrameM md0 Qs) a …) ∗ □ (Fw (openFrameM md0 Qs) a … -∗ Fw (openFrameM md0 Qc0) a …) ∗ walAreaHeld a qp ∗ …`;
  success post `… ∗ Fw (openFrameM md0 Qc0) a id cid σ Hs ∗ Rk ∗ …`; torn post `… ∗ FwT a id cid σ Hs ∗ …`.
- The proof: the open's output is at `Qx` (`Qs` on the recovery branch, `Qc0` else) when `recoverSnapshot` runs; the
  files are moved to `Fw (openFrameM md0 Qx)` by the `□` laws before the call and back after it, and the held
  resource's lend is `openOutM_frame` on its `openOutM … Qx md0` conjunct. `specRestartAt_of_M` (plain) instantiates
  `Fw := fun _ => Fw`, `FwT := walFilesTorn` (the two laws are `Fw -∗ Fw`).

**Crash mode (for the core, not written here):** `Fw Q := walFilesH a ∗ srvFilesLent Nk Wt RowsT RowsP ∗ □ (Q -∗ ∃ b,
Wt ⟨.files false, b⟩ ∗ (Wt ⟨.files false, b⟩ -∗ Q)) ∗ …` (the frame's capability: `Qc0` and `Qs` both hold code's
witness at `.files false`, so the two `□` laws hold), `FwT := walFilesH a ∗ srvFilesLent … ∗ walTornI …`. A lent
`specFilesAt` at that form is the next step (G-R13a's "lent `ValidSnapshotEntries`").

### R18: the lent `openWALFromSnapshot`/`bootstrapWALFromSnapshot` (step 4; design, 2026-12-06, session b4r-r18)

Ledger 2026-12-06 "new lent forms `openWALFromSnapshot.wp_filesLent`, `bootstrapWALFromSnapshot.wp_filesLent`, and the
hypothesis law `bootstrap.walHandleStepK.law`". The plain specs are unchanged. No stop: the plain pre's `walFilesSnapT`
splits as the row's `walFilesK … false` (lent), the code-held `walFilesH B.a` and the persistent newest-or-torn fact,
and the plain loop invariant (`openWALFromSnapshot.lean:179`) holds the files only as `Hdisk`, which the lent form
replaces by `Wt ⟨.files false, b⟩` (the lent `Open`/`ReadAll`/`Repair` give it back at the same phase).

**The law** (`Proof/.../etcdserver/CrashCoreLaws.lean`, defs tier; R13's (H2); a hypothesis of the lent forms, never a
`Link` variable or an axiom; etcd-grove-03's `wal-hdl-room` proves it, their step 5):

```
abbrev bootstrap.walHandleStepK.law : Prop :=
  ∀ [inj : go.BasicIntoValInj] (cfg : ServerConfig) (a : WalA GF) (id cid : w64) (iw : Nat) (w : Loc)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (E : CoPset),
  a.dir = cfg.DedicatedWALDir' → walReadFacts σ →
  walFilesK a id cid iw σ Hs true ∗
    (walOpenWFI walSrvP walSrvMr w a.dir iw ∗ walPurgeW w a.dir ∗ walSyncedLb a.dir iw |walRestartHist Hs| ∗
     walLenLb w a.dir iw |walRestartHist Hs| ∗ walAreaOk walCodec walSrvMr a.R a.jr a.r ∗
     osCallPerm (callKey a.R a.r) ½ ∗ osPathS a.R a.r (own qp) a.jr ∗ walAreaRes a.jr) ⊢
  |={E}=> ∃ h : WalH GF, walHistH h (walRestartHist Hs) true ∗ ⌜h.toWalA = a ∧ h.γ.inc = iw ∧ h.md = walMetaEnc id cid⌝ ∗
    wal.restartOkL cfg id cid w h σ Hs ∗ osPathS a.R a.r (own qp) a.jr ∗ walAreaRes a.jr
```

It is exactly what `srvWalRow_filesHandle`'s wand needs beyond what code already has:
- the wand takes `srvHdlShot B.γhw h`, which the proof makes from the row's `srvHdlPending` (`srvHdl_shoot`), so the law
  does not mention the one-shot;
- `walHistH h (walRestartHist B.Hs) true` and the three-fact tie are the law's;
- the synced mark at `|walRestartHist B.Hs|` is persistent and code's (`RecordSnapshotDrop`'s post, or `ReadAll`'s when
  no drop is pending); the law gets a copy.

Its inputs are `wal.Reopen.specSrv.law`'s `walReopened`, with the durable state, name and old synced mark as the
`.files true` row's `walFilesK` (the lens's output). The area's two pieces are lent and returned, as in the plain law.
The plain law's area share in `wal.restartOk` stays code's, outside `wal.restartOkL`. The law holds at any mask: the
step allocates the shared handle's invariant.

**The lent forms** (`Proof/.../etcdserver/RestartWalBootLent.lean`, defs tier; callee specs and the law as hypotheses;
at the restart rows `srvRowsT id B KT KB`/`srvRowsP dd B KP KB`, phase type `RowPh`, a backend phase `b` kept; `hNk :
↑Nk ⊆ walAuMask`). Notation: `Pf d := walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0` (`srvRowsT_unl`'s fact
at `.files false`), `s := snapPairOf (so.map SnapC.model)`.

- `openWALFromSnapshot.wp_filesLent` (`openWALFromSnapshot.wp_proof`'s callee hypotheses, then `hStep`): the plain
  spec at `a := B.a`, `cid := B.cid`, `σ := B.σ`, `Hs := B.Hs`, with `walReadFacts B.σ` added to the pure premises.
  - Pre: `walFilesSnapT …` replaced by `walFilesH B.a ∗ □ (⌜∀ d, Pf d → some s = walNewestPair (walValidSnaps (d.H.map
    toM) d.cut)⌝ ∨ walTornI B.a.dir B.iw) ∗ Wt ⟨.files false, b⟩ ∗ srvFilesLent Nk Wt (srvRowsT …) (srvRowsP …)`.
  - Post: the plain post with `walReopened …` replaced by `⌜∃ d, Pf d ∧ walReadAllOk (d.H.map toM) d.cut s σr⌝ ∗
    Wt ⟨.handle, b⟩ ∗ ∃ h, srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
    wal.restartOkL cfg id B.cid w h B.σ B.Hs`.
- `bootstrapWALFromSnapshot.wp_filesLent` (`bootstrapWALFromSnapshot.wp_proof`'s callee hypotheses, with `hOpen` the
  lent form above): the plain spec with the same swap in the pre. The post's `walReopened … ∗ ⌜σr facts⌝` is replaced
  by `⌜σr.hs = B.σ.hs ∧ σr.ents.map walEntUnwrap = B.σ.ents⌝ ∗ ⌜∃ d, Pf d ∧ walReadAllOk …⌝ ∗ Wt ⟨.handle, b⟩ ∗ ∃ h,
  srvHdlShot B.γhw h ∗ ⌜tie⌝ ∗ wal.restartOkL …`.
- The proof of the first follows the plain loop, with these swaps:
  - `Hdisk` becomes `Wt ⟨.files false, b⟩`;
  - `Open`, `ReadAll` and `Repair` become their lent forms (`srvRowsT_unl … false b`);
  - `RecordSnapshotDrop` becomes its lent form (`srvRowsT_drop`, to `⟨.files true, b⟩`); `pd = walPendDrop B.Hs` by
    `walPendDrop_srvHist` and the row's `walSrvHist d.H = B.Hs`;
  - then, at the next program step (`wp_notCrashed_acc`), the handle step `walHandleStepLent`: open `srvFilesLent` at
    `⟨.files true, b⟩`, apply `srvWalRow_filesHandle`, the law and `srvHdl_shoot`, and close at `⟨.handle, b⟩` (the
    persistent rows read no WAL phase).

### R20: the crash-mode files form, STOPPED at the torn arm (2026-12-06, session b4r-r20; branch `b4r-r20/2026-12-06`)

R13's step 5: the crash-mode instance of `wal.ValidSnapshotEntries.specFilesAt` (`Spec/.../etcdserver/recoverSnapshot.lean:147`),
so that `bootstrapBackend.specRestartAtM` runs over the slot's lent rows. **Stopped at step 2: the torn arm cannot be
given from the lent rows.** No Lean file changed (the form below is the design; nothing could use it without the instance).

**The form (design).** In a defs module `Proof/.../etcdserver/RestartSnapLent.lean`, over the slot's `Nk Wt RowsT RowsP`
and the WAL incarnation `iw` (the rows' outer binder):
- `Fw Q a id cid σ Hs := walFilesH a ∗ srvFilesLent Nk Wt RowsT RowsP ∗ □ (Q -∗ ∃ b, Wt ⟨.files false, b⟩ ∗
  (Wt ⟨.files false, b⟩ -∗ Q))`, with the read through the lens `srvRowsT_unl` (`RestartWalOpenLent.lean`) at
  `⟨.files false, b⟩` (its fact `walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0` at `B.cid`, `B.σ`, `B.Hs`), as
  R14 suggested.
- The two `□` laws of `specRestartAtM` (`Fw (openFrameM md0 Qc0) -∗ Fw (openFrameM md0 Qs)` and back) are the frame
  capability's only: at `md0 = .crash …`, `openFrameM` is `Qc0 = Wt ⟨w, .open0⟩ ∗ onFs …` resp. `Qs = Wt ⟨w, .stopped⟩ ∗
  onFs …` (`srvOpen0Law`, `srvStopLaw`; `CrashContractK.lean`), each of which lends `Wt ⟨.files false, b⟩` with the rest
  framed (at `w = .files false`), so each capability is a closed `□` fact and each law swaps it. Provable; not written.
- The non-torn arms are provable in `walRowAt_auNc`'s pattern over the crash-aware `wal.ValidSnapshotEntries.spec`
  (`Spec/.../storage/wal/ValidSnapshotEntries.lean:51`, AU with `notCrashed`): the client's update opens
  `srvFilesLent` with the `Wt` the frame lends, reads the row's `d` with its facts and puts it back unchanged; the error
  arm returns `Fw Q`; on the read's not-torn arm the list is `walValidSnaps (d.H…) d.cut`, whose newest pair is `σ`'s
  base pair (`walFilesFacts_base_cut0`, `d.cut = 0`).

**What is missing: the torn arm.** On a torn incarnation the WAL's proved spec gives only `walTornI a.dir iw ∗ ∃ L,
walSnapsAt ps L`, with `L` any list. `specFilesAt`'s post then needs, at `nt = false`: `L ≠ []` (or an error), and its
newest pair `σ`'s base pair, or a pair `s` above the base index with `Tk s.1 ∨ ⌜s.1 ≤ γA.m0.1⌝`. Nothing in the lent
rows says this (`walFilesK` holds `d`, its facts at `Hs`, `walSyncedLb … |Hs|`; nothing about a pre-crash pair past
`Hs`), nor does `CrashContractK` (`srvRevLaw` covers what follows the revived pair, not which pair the torn read
returns). In the plain mode this claim is the server's `?` law `wal.ValidSnapshotEntries.tornLaw`
(`Spec/.../etcdserver/ValidSnapshotEntriesTorn.lean:75`, `Link` variable `h_tornLaw`), which owns `walFilesRT` for the
whole call. Lent rows cannot be owned across `ValidSnapshotEntries`' non-atomic steps, so the crash mode cannot use it.
The crash instance therefore needs **the torn law in a form lent rows can meet**, which is a change to a `Link` `?` law
(a hard stop of this task). Proposed, for a decision (coordinator-E / etcd-grove-03):
- Restate `tornLaw` in the update form of `wal.ValidSnapshotEntries.spec`. The share and the code-held part
  (`walUnlockedTok`, the call permission) stay owned. The files are read through the caller's crash-aware update
  `notCrashed -∗ AU <{∃∃ o, walDirIsI a.dir ic o}> … <{…, COMM notCrashed ∗ Q o}>`, whose commit certifies
  `⌜o = some d ∧ walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝`. `bootMetaAt` and `snapDirInvB` stay as they
  are. The post is today's `tornLaw` post, with `Q o` in place of the files. The plain `specFilesAt_T` follows from it
  (owned files give the update trivially, as in `specFilesR_of_spec`). So the `?` is replaced, not added: the same
  claim, one `Link` variable restated. The crash instance follows over `walRowUnl`.
- `FwT` in crash mode would then be `walFilesH a ∗ srvFilesLent Nk Wt RowsT RowsP ∗ walTornI a.dir iw`: the rows still
  lent and the torn fact persistent, not the owned `walFilesTorn`. Its consumer is `specRestartAtM`'s torn post, which
  the core hands to the revival (G-R13b, `srvRevLaw`).

**Next:** the decision on restating `tornLaw` (ledger 2026-12-06 R20). Then `RestartSnapLent.lean` with `Fw`/`FwT`, the
two frame laws, and the lent `specFilesAt` instance from the restated law.

### Order of work

1. Decisions on G-R13a (the spec restatement) and G-R13b (the fourth law); the `srvHdlShot` post (ledger, edit, scan).
2. `CrashCoreLaws.lean` with (H2) (and (H3), if that law stays a hypothesis); the core statements; the assembly
   `bootstrapCrashContractK_of_core` (small, provable at once).
3. The split/put-back lemma for `bootBackendRowsRX`'s frame; the lent `Open`, `ReadAll` and `Repair` (the
   `walRowAt_auNc` pattern).
4. A lent `openWALFromSnapshot`/`bootstrapWALFromSnapshot` core over (H1) and (H2).
5. G-R13a's restatement and the re-proof of `bootstrapBackend`/`recoverSnapshot`; the lent `ValidSnapshotEntries`.
6. `wp_proofRestartBranchK`, then `wp_proofRestartRecoverK`.

**START HERE (2026-12-06, session b4r-r21; branch `b4r-r21-wip/2026-12-06`, WIP; DRAFT pending coordinator-E's OK,
#50 7461129737). `tornLaw` restated in the update form; the plain form re-derived and building; `RestartSnapLent.lean`
written but NOT green (budget).**
- **Done (builds: `recoverSnapshot` VM exit 0):** `wal.ValidSnapshotEntries.tornLaw` (`Spec/.../etcdserver/
  ValidSnapshotEntriesTorn.lean:98`) restated in the update form (binders `ic`, `Q`; the AU's commit certifies
  `walFilesRT`'s facts and `walNamed a.dir ic`; post `Q o`, the torn arm with `walTornI a.dir ic`; why it claims no more:
  its docstring); the old statement kept as `tornLawRT` (`:129`) and derived, `tornLawRT_of_tornLaw`
  (`Proof/.../etcdserver/recoverSnapshot.lean`), which `specFilesAt_T` now uses (its only user; the `Link` unchanged).
  Ledger R20 entry amended with the before/after.
- **Not green:** `RestartSnapLent.lean` (`fwCap`, `fwCap_files`, `srvFw`, `srvFwT`, `srvFw_swap`, `srvRowsT_named`,
  `wal.ValidSnapshotEntries.specFilesAt_lent`, over the torn law alone). VM build exit 1, errors: (1) `:110`
  `srvRowsT_named`'s `iframe Hd Hn` cannot frame `walNamed B.a.dir B.iw` (probably the instance under `letI`: try
  `iexact`/`iframe` with `(W := B.a.W)` or frame after `iunfold`); (2) `:139`, `:148`, `:173` `Unknown identifier id0`:
  `obtain ⟨rfl, rfl, …⟩` on `id = id0` substitutes `id0` away, so write `id` there.
- **Next:** fix those two, VM build of `RestartSnapLent`, then the full build, tcb `--check`, axiom-tok, mode, tier,
  bounds and the fresh reach scan (`nomention wal.ValidSnapshotEntries.tornLaw tornLawRT srvFw srvFwT fwCap`), then push
  `b4r-r21/2026-12-06` (not landed until coordinator-E's OK).

**START HERE (2026-12-06, session b4r-r20; branch `b4r-r20/2026-12-06`, off `origin/lean` `29445bdaa1`). R13's step 5
STOPPED at the torn arm (section "R20" above). The crash-mode files form `Fw` and the two frame laws are designed and
provable, and so are the non-torn arms of the lent `specFilesAt`. The torn arm needs `tornLaw`'s claim (the torn read's
newest pair is the base pair, or above it with `snapSaved` or at most the backend's index) in a form that lent rows can
meet; today it is a `?` `Link` variable over the owned files. Notes only; no Lean file changed.**
- **Next:** the decision on restating `wal.ValidSnapshotEntries.tornLaw` in the update form (ledger 2026-12-06 R20);
  then `RestartSnapLent.lean`.

**START HERE (2026-12-06, session b4r-r19; branch `b4r-r19/2026-12-06`, on `b4r-r18/2026-12-06` `6a42801f7f` with
`origin/lean` merged). R13's step 4 DONE: both lent forms proved, statements exactly R18's.**
- **Done:** `RestartWalBootLent.lean`: `openWALFromSnapshot.wp_filesLent` (the plain loop with `Wt ⟨.files false, b⟩` for
  `Hdisk`; the lent `Open`/`ReadAll`/`Repair` at `srvRowsT_unl0` (`srvRowsT_unl … false b`, its fact at `B.Hs`); the lent
  `RecordSnapshotDrop` at `srvRowsT_drop`/`srvRowsP_drop`, `pd = walPendDrop B.Hs` by `walPendDrop_srvHist`; then
  `wp_notCrashed_acc` and `walHandleStepLent` before `unmarshalWALMetadata`, the bounds at `|walRestartHist B.Hs|` by the
  new pure `walRestartHist_length_some`/`walRestartHist_none` with `walSrvHist_length`) and
  `bootstrapWALFromSnapshot.wp_filesLent` (the plain proof over it; the read's equations by `walReopenRead_eq`; the
  plain file's three private `hsOpt` helpers copied, private). One presentation choice: the bootstrap form takes the open's
  callee hypotheses and `hStep` in place of a `hOpen` (no Prop for the lent open triple exists); the ledger entry is
  amended. Folded in (#50 7460914758, etcd-grove-03's check against `walOpenWS_alloc`): the law's post, and so
  `walHandleStepLent`'s and both lent forms', give back the half call permission `osCallPerm (callKey a.R a.r) ½` beside
  the path share (`walAreaHeld` needs it); ledger amended. No axiom, `sorry`, opaque, premise, row shape or `Link`
  variable.
- **Next:** R13's step 5 (G-R13a's restatement, `bootstrapBackend`/`recoverSnapshot` re-proved, the lent
  `ValidSnapshotEntries`), then step 6 (`wp_proofRestartBranchK`, `wp_proofRestartRecoverK`, which call
  `bootstrapWALFromSnapshot.wp_filesLent`).

**START HERE (2026-12-06, session b4r-r18; branch `b4r-r18/2026-12-06`, on `b4r-r17/2026-12-06` `240c8ad231` with
`b4r-r16/2026-12-06` merged). R13's step 4, PARTIAL: the design ("R18" above, ledger entry), the law and the handle
step are in; the two lent forms are not written yet (budget).**
- **Done:** `CrashCoreLaws.lean` (`bootstrap.walHandleStepK.law`, R13's (H2)); `RestartWalBootLent.lean`:
  `walHandleStepLent` (`.files true → .handle` on the lent rows: open `srvFilesLent`, `srvWalRow_filesHandle`, the law,
  `srvHdl_shoot`, close), `srvRowsP_handle`, `rowPh_filesTrue_handle`. Full VM build exit 0.
- **Next:** `openWALFromSnapshot.wp_filesLent` in `RestartWalBootLent.lean`, statement as in "R18": copy the plain proof
  (`openWALFromSnapshot.lean:75-442`) with the loop invariant's `Hdisk`/`%hf0` (`:179`) replaced by `Wt ⟨.files false, b⟩`;
  the `au_own`/`au_ownPorPfix`/`au_ownP` + `hOpen`/`hReadAll`/`hRepair`/`hDrop` calls (`:193`, `:237`, `:319`, `:369`)
  replaced by `wal.Open.wp_filesLent`/`wal.WAL.ReadAll.wp_filesLent`/`wal.Repair.wp_filesLent` at `srvRowsT_unl id B KT KB
  false b` and `wal.WAL.RecordSnapshotDrop.wp_filesLent` at `srvRowsT_drop`/`srvRowsP_drop`; then, before `unmarshalWALMetadata`
  or the return, `iapply wp_notCrashed_acc _ _ rfl` and `walHandleStepLent` (the synced/length bounds at
  `|walRestartHist B.Hs|` from the drop's `d.H.length + 1`, or `ReadAll`'s `d.H.length` when `walPendDrop B.Hs = none`:
  a small pure lemma on `walRestartHist`'s length). Then `bootstrapWALFromSnapshot.wp_filesLent`: the plain proof with
  `hOpen` the lent form (`walReopened_read`'s fact from the post's `⌜∃ d, Pf d ∧ walReadAllOk …⌝`, `walReopenRead_eq`).

**START HERE (2026-12-06, session b4r-r17; branch `b4r-r17/2026-12-06`, off `origin/lean` `9a3605b846` (with
etcd-grove-03's `b4r-prefix`)). R15/R15b/R15c's `CrashContractK.lean` (from `b4r-r15/2026-12-06` `60ade5b8f1`) and
R13a's `RestartWalDropLent.lean` (from `b4r-r13a-wip/2026-12-06` `062fdb9f2f`) are on `lean`'s line without
`b4r-wire`'s red `dist/crash/MemberCrashBoot.lean`; their ledger entries appended. Built unchanged over the prefix (no
name adaptations). Full VM build exit 0; tcb 313/0/63, axiom-tok, mode 481, tier 191, bounds 380; fresh reach scan
(10268 roots, `nomention` `bootstrapCrashContractK srvRevLaw srvLogFactsLaw srvHdlShot walRowDrop srvRowsT_drop
wal.WAL.RecordSnapshotDrop.wp_filesLent`): no axiom mentions any.**
- **Next:** the R13 order of work (lent `Open`/`ReadAll`/`Repair`, the cores) on this base; `MemberCrashBoot` stays
  etcd-grove-03's.

**START HERE (2026-12-06, session b4r-r13; branch `b4r-r13/2026-12-06`, on `b4r-wire/2026-12-06` `4b5418f60f`, with
`origin/lean` and `b4r-r12/2026-12-06` merged). Design only (section "R13: crash-mode cores" above). STOPPED at two
findings. G-R13a: `ValidSnapshotEntries`, called inside `bootstrapBackend`, cannot read the lent rows, because
`specRestartAtM` passes the files as an owned `Fw` and its torn arm returns an owned `walFilesTorn`. G-R13b: the target
has no law for the torn revival. No Lean file changed.**
- **Next:** decisions on G-R13a and G-R13b; then the order of work in "R13".

**START HERE (2026-12-06, session b4r-r12; branch `b4r-r12/2026-12-06`, on `b4r-r11-wip/2026-12-06` `6bc04bbe3c` with
`origin/lean` `d1e520954a` merged). R11's finding (2) fixed by option (b): `WAL.ReadAll.spec`'s update raises `unl`
itself (ledger 2026-12-06 "`WAL.ReadAll.spec`: the update raises `unl` itself", coordinator-E's (S2), #50 7457181938).**
- **The spec** (`Spec/.../storage/wal/WAL__ReadAll.lean`): the AU's premise is `⌜walCommitMono …⌝ ∗ (⌜newest pair⌝ ∨
  walTornI)` (the conjunct `walOpenPos (d.H.map WalOpG.toM) s.1 ≤ d.unl` gone), and its post state is `{ d with unl :=
  max d.unl (walOpenPos (d.H.map WalOpG.toM) s.1) }`, `Q d` of the state read (as `Open`'s). Stronger: a lent `ReadAll`
  at the `.files false` row needs no fact on `unl`. The raise is `Open`'s legitimate update (`walInvBody_unl`: no part
  of `walInv` reads `unl`, which only grows).
- **Proofs:** `walInv_readCommitReg` (`ReadAllRegCommit.lean`) raises `unl` before the registration (new parameter
  `pf`; `hPre` bounds the range by `pf dc`; its post's `walDurLe` is at the raised client state);
  `WAL__ReadAll.lean` passes `pf` (`readAll_success1` takes the H/cut/metadata equalities); `openWALFromSnapshot`
  (plain) passes the raise at `d1`, which `Open`'s already raised (`au_ownPorPfix`, new in `OpenWalDefs.lean`);
  WalTester's `restartRead` likewise (`tInv_readAu` takes an update `f` fixing the state; `walOpenRaise_self`).
  `ReadAllPos`/`OpenAtPin`/`LockRange` did not need a change (they never read the AU's premise).
- **Reach scan** (fresh, 10267 roots; scratch collection `roots .`, `axioms ^$`, `nomention` of `wal.WAL.ReadAll.spec`,
  `walDiskAtI`, `walOpenPos`, `walCommitMono`, `walNewestPair`, `walValidSnaps`, `walTornI`, `walOpeningF`, `walPendDrop`,
  `walReadAllOk`, `walOpenWFD`): no axiom mentions `WAL.ReadAll.spec` or any name this change touched. The 8 pairs are
  unchanged controls: `walDiskAtI` in `bootstrap.wp_proofOne`/`Restart`/`Unserved`/`_dist` and `etcd_dist.Serve_dist.wp_proof`,
  `walCommitMono` in `bootstrap.wp_proofRestart`/`_dist` and `Serve_dist.wp_proof`.
- **Task B (lent `RecordSnapshotDrop`, `.files false → .files true`) not started.** Per coordinator-E: do NOT copy
  `walFilesFactsC_restartHist` into etcdserver (etcd-grove-03 moves it into `InvCrashImage.lean` on `b4r-wire`, same
  name and statement); write the lent form with that lemma's statement as a hypothesis, or after it lands. Also
  needed: `walPendDrop (I.map (walOpMapE f)) = walPendDrop I` (`walNeedsDrop`, `walLastHS` read no entries;
  `walLastHS_map` exists), so the handle's `pd` is `walPendDrop Hs` at the row's `walSrvHist d.H = Hs`; the lens:
  `srvWalRowT (.files false)` gives `d` with its facts, and back at `.files true` from `{ d with H := d.H ++
  walDropOps (walPendDrop Hs) }` (`walNamed`, `walSyncedLb … |Hs|`, `walCrashTok` carried), the commit through
  `srvFilesLent`'s close at the higher phase (`walRowAt_auNc`'s pattern).

**Earlier START HERE (2026-12-06, session b4r-r11; branch `b4r-r11-wip/2026-12-06`, on `b4r-r9/2026-12-06` `23ab7b6354` with
`origin/lean` `4e41adae0a` merged). STOPPED: the `.files → .handle` step and the lent `ReadAll` both hit a hard stop. No
Lean file changed.**
- **The path** (`Code/…/etcdserver/chunk0.lean`): `bootstrap`'s haveWAL branch calls `bootstrapWALFromSnapshot(cfg, be)`
  (`:2754`), which calls `openWALFromSnapshot(cfg, be.snapshot)` (`:3281`): a loop of `wal.Open(lg, WALDir, &walsnap)`
  (`:3302`) and `w.ReadAll()` (`:3313`), on a `ReadAll` error `Close`, `errors.Is(err, io.ErrUnexpectedEOF)`, `Repair`
  and again; then `w.RecordSnapshotDrop()` (`:3384`) and `unmarshalWALMetadata`. `bootstrappedWAL.catchUpWithBackend`
  (`:2941`) calls `openWALFromSnapshot` a second time (`:3019`): the lent forms are needed there too.
- **(1) `.handle` is not `wal.Open`'s step.** `Open`'s update only raises `unl` (`{d with unl := max d.unl (walOpenPos
  …)}`) and gives `walOpeningF`; there is no `WalH` yet. The row's own text puts `.handle` after `openWALFromSnapshot`
  (its history is `walRestartHist B.Hs`, after `RecordSnapshotDrop`, which is `.files true`). So the `.files true →
  .handle` step is the lent form of `wal.Reopen.specSrv.law` (`WalReopenLaw.lean`). That law is not discharged (a
  `Link` variable): `walOpenWS_alloc` needs `walHdl`, i.e. `walOpenWFR … walFreshRoom`, the handle's room, and no spec
  of `ReadAll` or `RecordSnapshotDrop` gives it. The row's `h.γ` (`WalShN`) is made by that allocation, so the row's `h`
  cannot be fixed before it. The plain law's post (`wal.restartOk`, `∃ h`) does not give `h.toWalA = a ∧ h.γ.inc = iw`
  either, so the lent step cannot be derived from it. **Decision needed:** a lent law (a new law hypothesis, beside
  `h_walReopenSrv`), or the WAL layer-1 room work (`walInv` with a per-file size bound) first.
- **(2) The lent `ReadAll` needs a row change or a WAL spec change.** `WAL.ReadAll.spec`'s update requires
  `walOpenPos (d.H.map toM) s.1 ≤ d.unl` at its commit. `Open`'s earlier update makes it true, but the rows are closed
  in between. The `.files false` row (`walFilesK`) holds `∃ d` with no fact on `d.unl`, and a crash leaves `unl := min
  d.unl |H|`, so `unl` is arbitrary. `walOpeningF` is sealed and gives no tie to `unl`. Two fixes:
  - (a) a row fact `walOpenPos … ≤ d.unl` after `Open`, which needs a phase (a change to `srvWalRowT`/`WalPh`);
  - (b) `ReadAll`'s update raising `unl` itself in place of the premise. This means re-proving it in the WAL package
    (`ReadAllPos`, `OpenAtPin`, `LockRange` use the bound) and changing the plain `openWALFromSnapshot` proof.

  `ReadAll`'s other premise, the newest pair `s` or `walTornI`, is not in the row either. Code can hold it, as a pure
  fact of `Hs` plus the persistent `walTornI`, from a lent `recoverSnapshot`/`ValidSnapshotEntries`, which does not
  exist yet.
- **`RecordSnapshotDrop`** fits `.files false → .files true`. Its lens updates `d.H ++ walDropOps pd`; c2 is
  `walFilesFactsC_restartHist`, in dist/crash's `CrashImageK.lean`, and etcdserver would need its own copy; it also needs
  `walPendDrop` invariant under `walOpMapE walEntUnwrap`. Its pre phase depends on (2), so it is not written.
- **Next:** etcd-grove-03's decision on (2) (row shape) and coordinator-E's on (1) (a lent reopen law, or the room
  first). Then lent `Open` (`unl` raised, phase per (2)), `ReadAll`, `RecordSnapshotDrop` (the `walRowAt_auNc` pattern
  with an updating lens), and a lent `openWALFromSnapshot` (its loop's `Close`/`Repair` arms too: `Repair`'s update
  commits the state unchanged).

**START HERE (2026-12-06, session b4r-r9fin; branch `b4r-r9/2026-12-06`, the WIP below finished, `origin/lean` `597721db39`
**Earlier START HERE (2026-12-06, session b4r-r10; branch `b4r-r10/2026-12-06`, on `b4r-r8-wip/2026-12-06` `3367511329` with
`origin/lean` merged).**
- **Done, ledger first** (2026-12-06 "`bootOkRK`'s `Hwal` at the open's mode tag, tied to a passed WAL handle;
  `bootstrapCrashContractK`"): (W) coordinator-E #50 7456282612, (H) and (L) etcd-grove-03 #50 7456297652.
  - **`bootOkRK`'s `Hwal` at the tag (W)+(H)** (`InvRestart.lean`): new last parameter `(hw : Option (WalH GF) := none)`;
    `none => wal.restartOk …` (unchanged), `some _ => ∃ h, ⌜hw = none ∨ hw = some h⌝ ∗ wal.restartOkL cfg id cid bw.w' h σ
    Hs ∗ (∃ qp, walAreaHeld h.toWalA qp)`. `bootOkR_eq` stays `rfl`; its only unfolding user (`BootRestartR.lean`) builds
    unchanged. Needs the fresh non-author review (as B1's) before landing.
  - **`bootstrapCrashContractK`** (new defs module `CrashContractK.lean`), not in place: the restated `.kept`/`.recover`
    cannot be proved yet (crash-mode cores, R9's lent WAL callees), so `bootstrapCrashContract` keeps its proof path and
    users; no `sorry`. Generic in `Nk Wt B KT KP KB hKB IC0 gic0` (+ `IC1 gic1 Kp` in `.recover`); pre `srvFilesLent …`,
    `Wt ⟨.files false, .settled⟩`, `walFilesH B.a`, the area's share, code's `nameAtFQJ … srvRowShare B.i0 B.J`,
    `bootIcLaw … (srvBootMd0 …)`, `srvTermPos`, the laws `srvOpen0Law` (both), `srvStopLaw`, `srvRecLaw` (at the WAL
    snapshot's pair) in `.recover`; post `∃ h, bootOkRK … (some B.i0) (hw := some h) ∗ ⌜tie⌝ ∗ Wt ⟨.handle, .open0⟩` /
    `∃ is h, … (some is) … ∗ Wt ⟨.handle, .open1 j⟩`.
- **Gates:** full VM build exit 0 (1803s); `tcb-report --check`, `axiom-tok-check --check`, `mode-check --check`, tier,
  bounds: all 0 (no axiom, `sorry` or opaque added).
- **Reach** (scratch collection, `roots .`, `axioms ^$`, 10259 roots; `nomention` `bootOkRK`, `bootOkR`, `wal.restartOkL`,
  `bootstrapCrashContract`, `bootstrapCrashContractK`, `srvFilesLent`, `bootIcLaw`): 3 pairs, one axiom:
  `bootstrap.wp_proofRestart` × `bootOkRK`, `bootOkR`, `wal.restartOkL`, all `+` (its posts, through `bootOkR :=
  bootOkRK … none`). `wal.restartOkL` is new: it is in the `some` arm's text, which is dead at `none` (iota), as B1's
  `bPathQ`/`nameAtFQJ`; no axiom is instantiated at `some _`. Nothing reaches the contracts, `srvFilesLent` or
  `bootIcLaw`.
- **Next:** the review of (W)+(H); the revival's take in crash mode (open, ledger); R9's lent WAL callees; crash-mode
  cores; then prove `bootstrapCrashContractK` and switch `bootContract`'s `.crashed` arm to it.
**Earlier START HERE (2026-12-06, session b4r-r9fin; branch `b4r-r9/2026-12-06`, the WIP below finished, `origin/lean` `597721db39`
merged). Green.**
- **Fixed** the two errors below as proposed (proof-internal); nothing else followed.
- **Gates (on `0a88293493`):** full VM build 74451 jobs exit 0; `tcb-report --check` 0 (312 axioms, 0 `sorry`s, 63
  opaques, unchanged); `axiom-tok-check --check` 0; `mode-check --check` 0 (480); tier ok (191); bounds ok (380). Reach
  scan (scratch collection, all 10259 roots, no `--reuse`): `nomention` `IsDirWriteable.specWal`, `walRowAt`,
  `walRowAt_auNc`, `wal.Unsaved.wp_filesLent`, `bootstrapWalDirWriteable.wp_filesLent`, `walDiskAtI_auNc`,
  `bootstrapWalDirWriteable.spec`: no axiom mentions any.

**Earlier START HERE (2026-12-06, session b4r-r9; branch `b4r-r9-wip/2026-12-06`, on `b4r-r8-wip/2026-12-06` with `origin/lean`
`2009af5af1` merged). WIP: NOT green; stopped at the context budget.**
- **What is written** (ledger 2026-12-06 "`fileutil.IsDirWriteable.specWal`'s caller view made a crash-aware update"):
  `IsDirWriteable.specWal` restated in place with `wal.Exist.spec`'s crash-aware update (COMM `notCrashed ∗ ⌜o ≠ none⌝ ∗
  Q o`, post `∃ o, Q o`), `wp_proofWal` re-proved over `walInv_existStartNc` (**builds**); `walDiskAtI_auNc` and
  `bootstrapWalDirWriteable.wp_proof` through it; in `RestartWalProbeLent.lean`: `walRowAt` gives `¬ walBlank`,
  `walRowAt_auNc`, `walHist_ne_nil_of_not_blank`, `wal.Exist.wp_filesLent` over the lemma, new `wal.Unsaved.wp_filesLent`
  and `bootstrapWalDirWriteable.wp_filesLent`. `RecordSnapshotDrop` runs after `Open` (a method of the open WAL in
  `openWALFromSnapshot`): no lent form before `Open`.
- **First errors (VM module build, log in the job dir `tmp/b4r-r9/b1.log`):**
  (1) `bootstrapWalDirWriteable.lean:50`, `walDiskAtI_auNc`'s abort branch: the AU's private part is `walDiskAtI ∗
  notCrashed` (both were in context at `iauintro`): `iframe Hnc; iunfold WalFs.walDiskAtI; iexact Hd`.
  (2) `RestartWalProbeLent.lean:99`, `walHist_ne_nil_of_not_blank`: the binder is `{H : List (WalOpG WalEnt)}` (the
  `d.H` type), not `WalHist`. Then the rest of `RestartWalProbeLent.lean` is unchecked.
- **Steps left:** fix (1), (2); build the three modules (`…storage.wal.IsDirWriteableWal`,
  `…etcdserver.RestartWalProbeLent`, `…etcdserver.bootstrapWalDirWriteable`), then the full build; gates (tcb `--check`,
  axiom-tok `--check`, `etc/mode-check.py --check`, tier, bounds); the reach scan (`nomention` of
  `IsDirWriteable.specWal`, `walRowAt`, `walRowAt_auNc`, `wal.Unsaved.wp_filesLent`,
  `bootstrapWalDirWriteable.wp_filesLent`, `walDiskAtI_auNc`); STATUS; push `b4r-r9/2026-12-06`.

**START HERE (2026-12-06, session b4r-r8; branch `b4r-r8-wip/2026-12-06`, on `b4r-r7/2026-12-06` `0b8bb7d659` with
`origin/lean` `2009af5af1` merged, clean). STOPPED at task 1: nothing applied.**
- **What was done:** etcd-grove-03's target (#50 7453997344) was written out as text, with its before/after:
  `bootstrapCrashContract.kept`/`.recover` with the rows `srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB)` and
  `Wt ⟨.files false, .settled⟩`, plus `walFilesH B.a`, code's `nameAtFQJ … srvRowShare B.i0 B.J`, `bootIcLaw` and `srvTermPos`.
  The posts are `bootOkRK … (some B.i0) ∗ Wt ⟨.handle, .open0⟩` and `∃ is, bootOkRK … (some is) ∗ Wt ⟨.handle, .open1 j⟩`.
  The text is in the worker's job dir, `tmp/b4r-r8/contract.md`, and was relayed in the session report. The reach scan
  (scratch collection, `roots .`, no `--reuse`) is in the report.
- **Why it stopped (three points, each needing a decision):**
  - (1) **`bootOkRK`'s `Hwal` must move to the tag**, as B1's `Hpath` did: `none => wal.restartOk …`,
    `some _ => ∃ h, wal.restartOkL … h … ∗ (∃ qp, walAreaHeld h.toWalA qp)`. After a crash-mode `bootstrap`, the WAL row
    is at `.handle`, holding `walHistH h …`, so code cannot hold the whole `wal.restartOk`. `bootstrap.wp_proofRestart`
    reaches the body through `bootOkR` (the meaning at `none` is unchanged by iota-reduction): coordinator-E's call, as B1.
    Also open: whether the `some` arm ties `h` to the rows' handle (`h.toWalA = B.a …`).
  - (2) **Layering.** The contract (etcdserver) cannot name dist/crash's `srvKBWF`/`srvICF`/`bkImgAny`, which
    `srvOpen0Lent`/`srvRecLawK` are stated at. Proposed: the contract is generic in `KT KP KB IC0 gic0` and takes the kept
    open's `newFileM`, the stop law and the recovery law as premises, as `specRestartAtM` does; the dist/crash caller
    discharges them. The alternative is to move the payload and the lemmas down into etcdserver.
  - (3) **The lent WAL callees do not exist:** `wal.Unsaved`, the directory probe, `openWALFromSnapshot`/`wal.Open` (the
    `.files → .handle` step), `ReadAll` and `RecordSnapshotDrop`. Only `wal.Exist.wp_filesLent` exists. The crash-mode
    cores (`bootstrap.specRestartBranchAt`/`RecoverAt` over `specRestartAtM` and the lent WAL) are several sessions' work.
- **Next:** coordinator-E's decision on (1), and 03's on (2) and the `h` tie. Then the ledger entry (drafted in
  `contract.md` §3), the contract text, the lent WAL specs (3), and the crash-mode cores.

**START HERE (2026-12-06, session b4r-r7; branch `b4r-r7/2026-12-06`, on `b4r-r6/2026-12-06` `0df3102422`).**
- **Gates (on `134148dd17`):** full VM build 74287 jobs exit 0; `tcb-report --check` 0 (312 axioms, 0 `sorry`s, 63
  opaques, unchanged); `axiom-tok-check --check` 0; tier ok (191), bounds ok (380). Reach scan (scratch collection,
  roots `.`, no `--reuse`): `nomention` `bootstrapBackend.specRestartAtM`, `bkRecParts`, `isStopChansM_tagIno`,
  `srvOpen1Qc`, `srvOpen1Lent`, `srvRecLent`, `srvRsbRecPreK`, `srvRecBundleK`, `srvRecLawK`: no axiom mentions any.
  `etc/mode-check.py --check` fails only on R6's inherited twins `recoverSnapshot.specM`/`wp_proofM` (483 vs 481),
  which the fix on `b4r-r6/2026-12-06` removes; this branch adds none.
- **Done (gap 1): `specRestartAtM`'s recovery laws take `tagIno γo.db md0.tagOf -∗`** (ledger 2026-12-06
  "`bootstrapBackend.specRestartAtM`'s recovery laws take the old backend's inode tag"; adopted by the worker, no
  axiom reaches the spec): the `□` law and the take's wand, after `Kp -∗`. `True` at `.plain`, so
  `specRestartAt_of_M` only gains a `-` in its two law intros. `wp_proofRestartAtM` passes it from the open's `HnSC`
  through `isStopChansM_tagIno` (in `Proof/…/etcdserver/bootstrapBackend.lean`, by unfolding).
- **Done (gap 2): (P1)'s treatment for `srvOpen1Lent`** (lemma statements only): its `Qc` is `srvOpen1Qc Wt B w j dst`
  (`KBStep.lean`) = `Wt ⟨w, .open1 j⟩ ∗ ∃ i D, srvSnapShot B.γs i D ∗ onFs (nameAtFQJ dst srvRowShare i B.J)`: code
  keeps half of the directory's side through the open (as `srvOpen0Lent`), and the commit hands back code's half of
  the claim. The inode and data are under `∃` because `rsbRecPreM`'s `Qc` and `specRestartAtM`'s `QcJ j` are fixed
  before the call learns them; the shot names the inode, so a caller holding the shot at the recovered tag's `is`
  (the rows' `.open1` persistent part holds `srvSnapShot B.γs is Ds` with the open's record) gets `i = is`
  (`srvSnapShot_agree`) and with the tag's `boltIno γB.db is` the `bPathQ` of `bootOkRK`'s `Hpath`. `srvRecLent`,
  `srvRsbRecPreK`, `srvRecBundleK` restated over it, re-proved.
- **Done (task 3, part): `crashK.srvRecLawK`** (`RecPreK.lean`, now importing `bootstrapBackendRestartAt`): the
  crash-mode instance of `specRestartAtM`'s recovery law at `md0 := .crash B.i0 (srvKBWF … B.γr B.Dn) IC0 gic0 B.γt`,
  `Qs := Wt ⟨w, .stopped⟩ ∗ onFs (nameAtFQJ path srvRowShare B.i0 B.J)`, `Kp := token B.γt1`: from `srvFilesLent`,
  `□ bkImgAny γ B.ρo Dj`, the saved `srvICF … B.γr1 B.Dn` at `gic`, the tag and the stopped open's output, to
  `bkRecParts cfg j Dj γo (some B.i0) srvRowShare (some srvRowShare) (srvRecMode γ B gic) (srvOpen1Qc …) (fun is =>
  Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Dj)`, given `metaIdxOf B.Dn < metaIdxOf Dj = j` (pure). The `□` law is
  its instance at `(σ.base.index', Ds)` (index facts from `metaIs D m0`, `metaIs Ds ms`); the take's law is its
  instance at the take's `(j, Dj)`, given the take also yields `□ bkImgAny γ B.ρo Dj` (the caller's take, gap 3).
  Not yet done: the
  whole `specRestartAtM` instantiation (the file input `Fx` with `srvOpen0Lent`, the stop law by `srvStopLent`, the
  `bootIcLaw`s, the take), shaped to the target below.
- **Next (gap 3, target from etcd-grove-03, #50 7453997344; coordinator):** not a new contract:
  `bootstrapCrashContract`'s `.kept`/`.recover`, generalized in place. Pre: `srvFilesLent Nk` (rows at `B`) with the
  rows' witness half `Wt ⟨.files false, .settled⟩`; code's `nameAtFQJ (backendPathOf dd) srvRowShare B.i0 B.J`;
  `bootIcLaw`; `srvTermPos`. Post: `bootOkRK … (some is)`, the witness at `.open0`, or at `.open1 j` on `.recover`.
  The plain instance: `bootOkR` stays `rfl`-equal, for `wp_proofRestart`. The rows: 03 forms them in
  `srvKeepRestart_alloc` after their M3, so the contract takes them as a premise. (Another session is generalizing
  `bootstrapCrashContract*`; hands off until then.) Also: R6's `recoverSnapshot.specM`/`wp_proofM` failed the land
  queue's mode ratchet (`etc/mode-check.py`); the fix (renaming the M forms over the old names) is on
  `b4r-r6/2026-12-06` by another session: merge it when it moves.

**Earlier START HERE (2026-12-06, session b4r-r6; branch `b4r-r6/2026-12-06`, on `b4r-r5/2026-12-06` `0bdd7616d8`; merged `lean`
at `539aa9d7ae` (b4r-r5, imgrow7's B3, one-spec-m0), clean).**
- **Gates (on the merge):** full VM build 74287 jobs exit 0; `tcb-report --check` 0; `axiom-tok-check --check` 0; tier ok
  (191), bounds ok (380). Reach scan (scratch collection, all 10221 roots, no `--reuse`): `nomention`
  `recoverSnapshot.specM`, `specTM`, `specAtM`, `bootstrapBackend.specRestartAtM`: no axiom mentions any.
- **Done (task 1): `recoverSnapshot`'s M instances, linked** (ledger 2026-12-06 "`recoverSnapshot.specM`,
  `recoverSnapshot.specTM`"): `recoverSnapshot.specM`/`specTM` (`Spec/…/etcdserver/recoverSnapshot.lean`) are
  `specAtM` at `spec`'s/`specT`'s arguments, proved by `wp_proofM`/`wp_proofTM` (`wp_proofAtM` at
  `specFilesAt_R`/`_T`); no existing statement changed. Link: `etcdserver_recoverSnapshot+M`/`+TM` replace the plain and
  `+T` entries (`wp_recoverSnapshotM`, `wp_recoverSnapshotTM`; `wp_recoverSnapshot`/`T` were used by nothing else).
  Then folded (the mode check counts `specM`/`wp_proofM` as twins): the old `spec`/`specT`/`wp_proof`/`wp_proofT`
  deleted and the M names renamed to them; the Link's entries are the plain and `+T` ones again.
- **Done (task 4): the dedup.** `bootstrapBackend.wp_proofRestartAt` is now `specRestartAt_of_M (wp_proofRestartAtM …)`,
  its hypothesis `recoverSnapshot.specAtM` (its 1100-line copy deleted); `bootstrapBackend.wp_proof` takes
  `recoverSnapshot.specM`, `wp_proofRestartT` takes `specTM`. So `wp_proofRestartAtM` is linked (through both).
- **STOPPED (task 2), a statement gap in `bootstrapBackend.specRestartAtM`: its recovery laws cannot be met in crash
  mode.** Both laws (the `□` recovery law and the take's returned wand) are `∀ γo P0 W0 Pk0 P W Pk, … Kp -∗ openOutM …
  Qs md0 -∗ bkRecParts cfg j Dj γo md0.tagOf …`, and `bkRecParts` starts with `bPathQ γo.db path c2 J` = `onFs (∃ i,
  boltIno γo.db i ∗ nameAtFQJ path c2 i J)`. In crash mode (`md0 = .crash B.i0 …`) `openOutM` is `cmtInvKc γo … ∗ Qs ∗
  onFs (∃ j b, nameDirF path j b)`: nothing in it, nor in `Kp`/`Qs` (fixed before `γo` is allocated), names
  `boltIno γo.db _`; `srvBPathQ_of_open0` needs `tagIno γo.db (some B.i0)`, which only the open's `newPostKM`
  (`isStopChansM … md0.tagOf` → `bModeTag` → `tagIno`) holds, and the laws do not receive it. Proposed fix (a change
  to `specRestartAtM`'s text, so not done): give both laws `tagIno γo.db md0.tagOf -∗` (persistent; `True` at
  `.plain`, so `specRestartAt_of_M` is unaffected); the proof passes it from `HnSC` (a lemma `isStopChansM_tagIno`,
  by unfolding). Everything else the crash instance needs is available: `srvFilesLent` and `cmtInvKc` persistent,
  `token B.γt1` in `Kp`, `Wt ⟨w, .stopped⟩` ∗ code's half in `Qs` (`srvStopLent` as the stop law), the index premise
  from pure facts (`metaIs D m0`, `metaIs Ds ms`), `bmJ := fun _ _ => srvRecMode γ B gic`.
- **Also found (task 2, for the recovered branch's `bootOkRK … (some is)`):** `srvOpen1Lent`'s `Qc` is `Wt ⟨w, .open1
  j⟩` only: code's half of the renamed name (`fileAtID dst srvRowShare is B.J …`, consumed into the open) does not come
  back, so `bootOkRK`'s `Hpath` (`∃ J, bPathQ d.γB.db path srvRowShare J`) has no source after a recovery. (P1)'s
  treatment of `srvOpen0Lent` is needed for `srvOpen1Lent` too (lemma statements only: `srvOpen1Lent`, `srvRecLent`,
  `srvRsbRecPreK`, `srvRecBundleK`; no spec). And no crash-mode contract of `bootstrap` exists yet whose post is
  `bootOkRK … (some _)` (the crash contract `bootstrapCrashContract` posts `bootOkR`, the tag `none`, over the whole
  `backend.fileHolds`): the caller of task 2 needs that contract (new spec text, over `srvFilesLent`, the rows'
  `B`, code's `nameAtFQJ`, `bootIcLaw`) first.
- **Next:** the decision on the `tagIno` premise of `specRestartAtM`'s laws (ledger first); then the crash instance
  of `wp_proofRestartAtM` (a lemma over the crash bundle), (P1) for `srvOpen1Lent`, and the crash-mode contract.

**Earlier START HERE (2026-12-06, session b4r-r5; branch `b4r-r5/2026-12-06`, on `b4r-r4/2026-12-05` `8cb520dff3`; merged `lean` at
`48fde23594` (B4-R landed, nocmp-a/a2), clean).**
- **Done: `bootstrapBackend.specRestartAt_of_M`** (`Spec/…/etcdserver/bootstrapBackendRestartAt.lean`, from the draft, now
  deleted): `specRestartAtM`'s plain instance (`Fx := fileHolds`, modes `.plain`, `Qc0 = Qs = Kp = True`, `c2 = 1`, `s2 =
  none`, `QrJ := fun _ Dj i => onFs (fileHoldsMDurS i Dj)`) is `specRestartAt`, given `existHolds.law`. So the statement
  is right at the plain instance (no ledger entry: nothing changed). The draft's two faults: `repeat' isplitr` splits the
  premise `⌜… ∧ …⌝` into pure goals (closed by `ipureintro; assumption` over its `obtain`ed parts), and `rw
  [bootBackendRowsR_X]` needs `Lk` explicitly (its default is `TLink.triv`).
- **Done: `bootstrapBackend.wp_proofRestartAtM`** (`Proof/…/etcdserver/bootstrapBackend.lean`), `wp_proofRestartAt`'s
  text generalized over `hRS : recoverSnapshot.specAtM` (no `hExH`: `Exist` is the spec's premise on `Fx`). Helpers in
  the same file: `openOutM_stop`, `openOutM_toQx`/`openOutM_toQs` (the output at `Qx`: `Qs` on the recovery branch,
  `Qc0` else; the stop is run under `wp_ncfupd` before `recoverSnapshot`, and in the revival under the take's update),
  `openOutM_congr` (the post's `W`/`Pk` at `d`'s names: `iframe` does not see through the `match`), `bootIcLaw_fresh`
  (`openPre`'s update in mode `md` from the plain one and `bootIcLaw`), instance `bootIcLaw_persistent`. Rh holds
  `openOutM … Qx md0 ∗ Kp` in `bPath`'s place; every `Close` at the backend's tag. `wp_proofRestartAt` is kept as it was
  (its callers take `recoverSnapshot.spec`/`specT`, not `specAtM`): the two are duplicates until a caller takes the M
  form; then `wp_proofRestartAt := specRestartAt_of_M (wp_proofRestartAtM …)` once its hypothesis is `specAtM`.
- **Not linked:** nothing in the server's `Link` provides `recoverSnapshot.specAtM` (`recoverSnapshot.wp_proofAtM` is
  unlinked; the Link has `wp_recoverSnapshotT`, a `specT`). Linking needs a `recoverSnapshot` M instance at the crash
  contract's files (`specTM`, new spec text) first.
- **Next:** `bootstrap`'s crash-mode caller (the previous START HERE's last item: the crash bundle, `srvOpen0Lent`,
  `srvStopLent`, `srvRecLent` with `srvBPathQ_of_open0`, to `bootOkRK … (some _)`), which instantiates
  `wp_proofRestartAtM`; and the dedup above.

**Earlier START HERE (2026-12-06, merge session b4r-m3; branch `b4r-r4/2026-12-05`; merged `lean` at `bb932a04c8`, with #88's
i88-sync (one `DB.Close.spec` over `CloseHold` caller/inv/tok, one bbolt `fdatasync.spec`) and i88-view (`DB.View`)).**
- **Done: `lean` merged.** Three conflicts: (1) `Spec/…/backend/backend__Close.lean`, docstring: ours kept (`bClosedM γ t D`,
  `recClosed γ`, T1), naming `lean`'s `DB.Close.spec` at `inv` for `DB.Close.specC`; (2) `Proof/…/backend/backend__Close.lean`
  (`kvGlue_DB__CloseK`): `h (bbolt.CloseHold.inv true iprop(recClosed γ)) db γ.db i C` with `lean`'s `simp only
  [closeHold, closeGot, closeErr, ncAU]`, our `iframe Hnc Hrc` kept (`CloseHold.inv nc Q`'s `Q` is the old `specC`'s `Q`:
  `closeGot (.inv _ Q) = Q`); (3) `Proof/go_etcd_io/bbolt/Link.lean` regenerated (`etc/gen-link.py --bbolt` on the VM): it
  differs from `lean`'s only by our `os.wp_OpenFileCreateSnc` for `wp_OpenFileCreateS` in `wp_Open`. `Open.lean` merged
  without a conflict and needed no change: `lean`'s side already took one `fdatasync.spec` and one `DB.Close.spec` (the
  error exits at `CloseHold.tok`), our side's (C1′) fold over `specCreateSnc` is untouched. No spec statement changed (no
  ledger entry), no axiom, `sorry`, opaque or trusted text; `cmtInvKc`, `isBackend`, `bootOkRK` untouched.
- **Gates:** full VM build 74253 jobs exit 0; `tcb-report --check` matches (312 axioms, 0 sorries, 63 opaques); `axiom-tok-check
  --check` ok (303 Prop axioms walked: 255 pass, 48 by an entry or pair); tier ok (200), bounds ok (379), api-check backend 0
  errors. Reach scan (`scratch-fold-reach.txt`, not committed, all roots; the earlier list plus `bbolt.CloseHold`,
  `bbolt.closeHold`, `backend.recClosed`): no axiom mentions `CloseHold`/`closeHold` or any earlier name; 27 axioms mention
  `backend.recClosed` (`bootstrap.wp_proofRestart`/`One`/`Unserved`/`_dist`, `auth.NewAuthStore`, three `EtcdServer` ones,
  and the `etcd_dist` ones). Not from this merge (it changed only docstrings in the backend's invariants): `recClosed` is in
  the `some` arm of T1's `bClosedM`/`recClosedM` (`InvStop.lean`, on the branch since 2026-12-05), which the scanner walks
  without reducing the match; T1's sessions did not scan for it. To review with T1 (whether those axioms name `bClosedM` only
  at `none`).
- **Next:** as the fold session's "Next" below.

**Earlier START HERE (2026-12-06, the B7′ fold's green-up session; branch `b4r-r4/2026-12-05`, a fast-forward of `fa94d8be98`
through `b4r-fold-wip/2026-12-06`'s `0217d09c5d`).**
- **Done: the full build is green** (VM, 74091 jobs, exit 0). Two fixes, no statement, def, axiom, `sorry` or opaque
  changed:
  1. `crashK.bkRowK_next_rec` (`dist/crash/CrashImageKRFHolds.lean`, b57933be's file, proof only): `bkOpenRow_crash`
     now gives B7′'s `fileHoldsMDurCI i0 D'`; the proof reads the floored payload as `srvKBW` at `(D', D')` first
     (`srvKBWF_notRetired`, `srvKBW_at`), then refutes the torn-`init` case `D' = ∅` by the payload's image
     (`bkImgAny_not_fresh`), as `CrashImageKLaw`'s `bkRowNext` does. Nothing else in the build was B7′ fallout.
  2. `Proof/go_etcd_io/bbolt/Link.lean` regenerated by `etc/gen-link.py --bbolt` (on the VM: it needs
     `.lake/packages`). The generator linked `os.OpenFile.specCreateS` through `Open.lean`'s **private**
     `openFile_specCreateS_of_Snc`, which the Link cannot name; `etc/link_bbolt.py` now skips private declarations.
     The regenerated Link drops `os.wp_OpenFileCreateS` (nothing uses it: `Open.wp_proof` takes `specCreateSnc`).
     Note: `gen-link.py --bbolt --check` does not check (the flag is ignored and the Link is printed); compare by diff.
- **Gates:** full VM build 74091 jobs exit 0; `tcb-report --check` matches (313 axioms, 0 sorries, 63 opaques);
  `axiom-tok-check --check` ok (304 Prop axioms walked: 256 pass, 48 by an entry or pair); tier ok (202), bounds ok
  (379), api-check backend 0 errors. Reach scan (`scratch-fold-reach.txt`, not committed: all 10206 roots, the
  earlier `nomention` list plus `bbolt.fileHoldsMDurCI`, `bbolt.openHold`): no axiom mentions any of them.
- **Next:** as the fold session's "Next" below (etcd-grove-03's confirmation of (C1′) with the fold).

**Earlier START HERE (2026-12-06, the B7′ fold session; branch `b4r-r4/2026-12-05`; merged `lean` at `deab4ab773`; the fold is
a proposal of the upamanyus worker, ledger 2026-12-06 "(C1′) folded onto B7′'s one `Open.spec`").**
- **Done: `lean` merged (B7′: one canonical `bbolt.Open.spec` over `hd : OpenHold`, `Open.specC` deleted), and (C1′)
  folded into it.** `bbolt.openHold`'s holder `inv` is now an `osAUnc` at `boltAuMaskC N` (outcome one triple `(γ, oc,
  i)`; mask, N1's whole claim at `qo = none`, `osCrOwn`, `openFileC` all B7′'s). No `Open.specC` anywhere. `Open.wp_proof`
  takes `os.OpenFile.specCreateSnc` (the plain holder gets `specCreateS` from it). Callers re-proved: `kvGlue_OpenC`
  (reads the log's bound off the caller's `osAUnc` under `wp_ncfupd`: B7′ moved it to the caller), `srvOpen0Lent` and
  `srvOpen1Lent` (B7′'s `newFileM` takes `fileHoldsMDurCI`: the opening hands the settled file as its left case, the
  abort refutes the empty case by the payload's images, `srvKBWF_live_ne`). `newFileM`'s crash arm keeps (C1′)'s
  `osAUnc` and (P1)'s payload inside the update, at `fileHoldsMDurCI`.
- **WIP, NOT GREEN (pushed to `b4r-fold-wip/2026-12-06`, not over `b4r-r4/2026-12-05`).** Built green in isolation:
  `Proof.os.OpenFileS`, `Proof.go_etcd_io.bbolt.Open`, `…storage.backend.newBackend`, `…dist.crash.KBStep`. The full VM
  build (exit 1, 46041/48047) stops first at
  `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/CrashImageKRFHolds.lean:320:6: iexact: cannot unify
  bbolt.fileHoldsMDurCI i0 D' and bbolt.fileHoldsMDurC i0 D'`: our branch's module (not in `lean`) still expects the
  pre-B7′ `fileHoldsMDurC` where a B7′ lemma (`dbCrash`/`CrashImageK`) now gives `fileHoldsMDurCI`; refute the
  empty case with the payload's images as B7′'s `BackendKeep` does (`bkImgAny_not_fresh`, or `srvKBWF_live_ne`).
  Modules after it in the build were not reached: rebuild in full after the fix.
- **Left:** that fix and any further B7′ fallout; full build; `tcb-report --check`, `axiom-tok-check --check`; the
  `nomention` reach scan (scratch collection `scratch-fold-reach.txt` in the worktree root, not committed: `roots .`,
  `axioms ^$`, `nomention` `Perennial.EtcdGrove.bbolt.Open.spec`, `Perennial.Fs.osAUnc`,
  `Perennial.EtcdGrove.backend.newFileM`, `Perennial.EtcdGrove.bootstrapBackend.specRestartAtM`,
  `Perennial.EtcdGrove.{bootBackendRowsRX,bootBackendNewM,bootIcLaw,bkRecParts}`); then push over
  `b4r-r4/2026-12-05`. Local gates already ok: tier 202, bounds 379, api backend 0 errors.
- **Next:** etcd-grove-03's confirmation of (C1′) with the fold; then the items of the previous START HERE below (its
  "Also left: merge `lean`" item is this session's).

**Earlier START HERE (2026-12-06, `specRestartAtM` statement session; branch `b4r-r4/2026-12-05`; merged `lean` at `9dbbdf2376`;
the statement is a proposal of the upamanyus worker, ledger 2026-12-06 "`bootstrapBackend.specRestartAtM`").**
- **Done: the statement, not the proof.** `bootstrapBackend.specRestartAtM nt Fw Ph Tk`
  (`Spec/…/etcdserver/bootstrapBackendRestartAt.lean`), with its vocabulary in the same file: `bootBackendRowsRX` (the
  rows with the path row `Hp` a parameter; `bootBackendRowsR_X`, rfl), `bootBackendNewM` (tag; `bootBackendNew_M`, rfl),
  `bootIcLaw cl P md` (the certificate law `kbIcM … md` at the server's batch lock for every `γA π γB gx Ir'`),
  `bkRecParts cfg j Dj γo t c2 s2 bm Qc Qr P W Pk` (`rsbRecPreM`'s `∃ J, bPathQ … ∗ (recClosedM -∗ renStep …) ∗ (∀ is,
  fileAtID … -∗ renamedDur … -∗ newFileM … (bm is))` row), and `bkRecParts_plain` (`bPath ⊢ bkRecParts … none 1 none
  (fun _ => .plain) True (fun i => onFs (fileHoldsMDurS i Dj))`, proved: the plain instance's recovery law). Nothing
  uses the spec yet; no theorem states it is true, so nothing rests on it (no axiom, no `sorry`).
- **The shape** (see the docstring and the ledger): binders `Fx md0 Qc0 Qs Kp c2 s2 bmJ QcJ QrJ`; premises `fracRest c2
  s2` and `Fx`'s `Exist` triple; pre `Fx`, `Fx -∗ ∀ P W Pk, newFileM … D Qc0 P W Pk md0`, `bootIcLaw … md0`, `□ ∀ j Dj
  is, bootIcLaw … (bmJ j Dj is)`, the stop `□ (Qc0 -∗ |NC={⊤}=> Qs)`, `Kp`, the recovery law `□ ∀ γo P0 W0 Pk0 P W Pk,
  ⌜m0.1 < base⌝ -∗ Kp -∗ openOutM … Qs md0 -∗ bkRecParts cfg base Ds γo md0.tagOf … (bmJ base Ds) (QcJ base) (QrJ base
  Ds) P W Pk`, the take's update also returning `∀ γo …, Kp -∗ openOutM … Qs md0 -∗ bkRecParts cfg j Dj …` (the revival's
  bundle at the taken data: the crash take can make its image fact there). Posts: kept `Kp ∗ bootBackendRowsRX …
  (openOutM … Qc0 md0) ∗ bootBackendNewM … md0.tagOf`; recovered `∃ is, bootBackendRowsRX … (openOutM … (QcJ base)
  (bmJ base Ds is)) ∗ bootBackendNewM … (bmJ base Ds is).tagOf`.
- **Also done:** `bootBackendRowsRX_mono` (monotone in the path row). `specRestartAt_of_M` is drafted, not compiling
  (`notes/etcd-crash-b4r-r4-ofm-draft.txt`: the pre side builds but one leftover `False` goal before the take; the post's
  `icases` patterns): finish it first, as the check that the statement's plain instance is exactly `specRestartAt`.
- **Note (N1 review, `notes/axiom-review/b4r-n1-cmtinvkc.md`):** no proof may assume two crash-mode `isBackend`s of one
  backend agree on `KB`/`γt` (only `IC` is pinned): after a crash-mode `Close` a second one can be built from the
  persistent `bStopped ∗ recClosed`.
- **Also left: merge `lean` at `deab4ab773` (B7: canonical `Open.spec` over `hd : OpenHold`, `Open.specC` deleted)** and fold
  (C1′)'s `osAUnc` shape (notCrashed in, back at commit and abort, mask parameter) into its crash-holding case (ledger the
  fold, before/after against B7's text; adopt B7's if it already carries `notCrashed`); then full build, gates, push, and a
  `nomention Open.spec` scan. Do not edit `cmtInvKc`/`isBackend`'s body (T1, d74d66dc13, under review).
- **Next: the proof `bootstrapBackend.wp_proofRestartAtM`**, a copy of `wp_proofRestartAt` (`Proof/…/bootstrapBackend.lean`
  lines 69-1180) with `hRS : recoverSnapshot.specAtM nt Fw Ph Tk` and without `hExH`:
  1. line 136, `hExH … $$ Hfile` → the spec's `Exist` premise on `Fx`;
  2. lines 183-196, `OpenBackend.spec_plain` → `hOB cfg … md0 Qc0` with `newFileM` from the `Fx` wand and `openPre`'s
     update from `freshK`-like framing of `Hcreate` with `bootIcLaw … md0` instantiated at `γ0 π0 _ gx Ir0`; the
     post's `Hpath` is now `openOutM … Qc0 md0` (and `newPostKM … md0.tagOf`: the `newPostK` unfolds at lines 197-198
     become `newPostKM` at the tag);
  3. before `hRS` (line 335): by cases on `m0.1 < base`; on the recovery branch run the stop inside `wp_ncfupd` (a
     `openOutM_Qc_mono` lemma by cases on `md0`, to move `Qc0` to `Qs`); put `(⌜rec⌝ ∗ openOutM … Qs md0) ∨ (⌜¬rec⌝ ∗
     openOutM … Qc0 md0)` and `Kp` into `Rh` in `Hpath`'s place;
  4. the recovery wand (lines 363-405): `iunfold recSnapPreM rsbRecPreM`, the recovery law applied to `Kp` and the
     stopped output gives the `∃ J` row; `openPre` at `bmJ base Ds is` for every `is` from the `□` law (the
     `freshK_plain` call becomes the same framing with the law);
  5. the revival (lines 412-475): after `Htw` (now also returning the bundle wand), in the `¬rec` case run the stop
     (we are under the take's `|NC={⊤}=>`), then the bundle wand; `recoverSnapshot.specAtM`'s `bmR QcR QrR` are
     `fun p D1 => bmJ p.1 D1`, `fun p => QcJ p.1`, `fun p D1 => QrJ p.1 D1`, `c2 s2` the spec's;
  6. posts (lines 509-990): `Hpath` sites 545, 683 (kept: `openOutM … Qc0 md0`, plus `Kp`), 805, 944 (recovered:
     `openOutM … (QcJ base) (bmJ base Ds is)`, `∃ is` from `specAtM`'s post), into `bootBackendRowsRX` and
     `bootBackendNewM`;
  then `bootstrapBackend.specRestartAt_of_M : specRestartAtM nt Fw Ph Tk → specRestartAt nt Fw Ph Tk` (instance:
  `Fx := fileHolds`, all modes `.plain`, `Qc0 = Qs = Kp = True`, `c2 = 1`, `s2 = none`, `QrJ j Dj := fun i => onFs
  (fileHoldsMDurS i Dj)`; `hEx` from `existHolds`, `bootIcLaw … .plain` trivial (`kbIcM` is `emp`), the recovery and
  take laws from `bkRecParts_plain`, posts by `bootBackendRowsR_X`/`bootBackendNew_M` dropping `dbOpts`), and
  `wp_proofRestartAt := specRestartAt_of_M (wp_proofRestartAtM …)` with `hRS` lifted by `recoverSnapshot.specAt`… (note:
  `wp_proofRestartAt` takes `hRS : specAt`; it needs `specAtM`, which the Link has as `recoverSnapshot.wp_proofAtM`:
  pass it, or keep `wp_proofRestartAt` taking `specAtM`, adjusting `Link` only through `etc/gen-link.py`).
  Then the crash bundle and `bootstrap`'s crash-mode caller to `bootOkRK … (some _)`.
- **Also left (from the (B1) review, `notes/axiom-review/b4r-b1-hpath.md`):** `maybeDefragBackend` and the `Defragment` RPC rename onto `db` while running; in crash mode they need the rows' half (as `renStep` borrows it).

**Earlier START HERE (2026-12-06, (P1) and (G1) = (B1) session; branch `b4r-r4/2026-12-05`; (G2) = (P1) decided locally by the
upamanyus worker, (G1) = (B1) decided by coordinator-E #50 7448393024; a non-author `axiom` review of (B1) comes before
landing, arranged by coordinator-E).**
- **(P1) done (no spec text).** `crashK.srvOpen0Lent` (`KBStep.lean`) now returns, in its `Qc`, code's half of the
  backend path's claim with it: `newFileM dst false B.Dn (Wt ⟨w, .open0⟩ ∗ onFs (nameAtFQJ dst srvRowShare B.i0 B.J)) …
  (.crash B.i0 …)`. Before the open it splits off half of the directory side (`osPathS_dfracHalf`, `osCallPerm_halves`),
  keeps it in the update's coinductive state, and the commit hands back code's half of `osNames` (it was dropped)
  with it. New lemmas, in the file extension (ours, `GooseLang/Ext/Fs`): `dfracHalf`, `dfracHalf_op`,
  `osNames_dfracHalf`, `osSpine_dfracHalf`, `osPathS_dfracHalf` (`TreeSharedClaims.lean`), `osCallPerm_halves`
  (`TreeShared.lean`), over `Fs.gElem_op` (`Ghost.lean`): a LOCAL COPY of a fact about Perennial's `ghostMapElem`
  (the split at any `DFrac` composition), noted in `notes/perennial-changes.md` ("`ghostMapElem_op`").
- **The recovery bundle from what the open returns** (`dist/crash/RecPreK.lean`): `srvBPathQ_of_open0` (`tagIno γd
  (some i0) ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢ bPathQ γd path srvRowShare J`); `srvRsbRecPreK` takes `tagIno γd
  (some B.i0) ∗ onFs (nameAtFQJ … srvRowShare B.i0 B.J)` in place of `bPathQ … B.J` (a lemma, no spec); and
  `srvRecBundleK`, **the end-to-end check**: `OpenBackend`'s crash output `openOutM … (Wt ⟨w, .open0⟩ ∗ onFs (nameAtFQJ
  …)) (.crash B.i0 …)` with the inode tag and `notCrashed` gives, through `srvStopLent`, `srvRsbRecPreK`'s
  `rsbRecPreM … γo.db … srvRowShare (some srvRowShare) (srvRecMode γ B gic) (Wt ⟨w, .open1 j⟩) …`. Proved.
  `srvRecLent` needed no change (it does not take the path).
- **(G1) = (B1) done (ledger 2026-12-06 "`bootOkRK`'s `Hpath` at the open's mode tag").** `bootOkRK`'s row: `"Hpath" ∷
  (match t with | none => backend.bPath d.γB.db path | some _ => ∃ J, backend.bPathQ d.γB.db path srvRowShare J)`;
  `bootOkR_eq` stays `rfl`. `srvRowShare` moved from `InvCrashImage.lean` down to `InvRestart.lean` (same name and body),
  `InvRestart` now imports `backend.RenStep`, which `etc/api/backend.txt` lists as importable (five modules already
  imported it, so `api-check` was failing on the branch; now 0 errors).
- **Build and gates:** Full VM build 74049 jobs exit 0; tcb-report --check matches (313 axioms, 0 sorries, 63 opaques, unchanged); tier ok (202), bounds ok (379), api-check backend 0 errors. Fresh reach scan (all 10204 roots; nomention of bootOkRK bootOkR srvRowShare bPathQ srvOpen0Lent srvRsbRecPreK srvBPathQ_of_open0 srvRecBundleK gElem_op dfracHalf osNames_dfracHalf osSpine_dfracHalf osPathS_dfracHalf osCallPerm_halves): one axiom, `bootstrap.wp_proofRestart`, mentions bootOkRK, bootOkR, srvRowShare and bPathQ; its statement names only `bootOkR` (= `bootOkRK … none`, post); no axiom or spec names `bootOkRK` at `some`; srvRowShare and bPathQ are reached through the body of `bootOkRK` (the `some` arm, dead at `none`: the scanner walks bodies without reducing the match). No other axiom mentions any changed name
- **Next:** `bootstrapBackend.specRestartAtM` (ledger first), now targeting the backend-level post with `openOutM … md0`
  in place of `bootBackendRowsR`'s `Hpath` (the shape in the previous START HERE); with (B1), its crash instance's
  caller ends at `bootOkRK … (some _)` (`Hpath`'s `some` arm from `srvOpen0Lent`'s `Qc` and the tag:
  `srvBPathQ_of_open0` on the `.kept` path; on the recovery path, `RecoverSnapshotBackend`'s post). Not started.

**Earlier START HERE (2026-12-06, crash-mode `bootstrapBackend` arm session; branch `b4r-r4/2026-12-05`; STOPPED on two design
questions, (G1) and (G2) below, for 03 / coordinator-E; (Q2) still open with 03/b57933be).**
- **Done: `bootstrapBackend.existNamed.law` (ledger 2026-12-06), proved.** The arm's first file step is
  `fileutil.Exist(cfg.BackendPath())` (`bootstrap.go:256`), whose law `existHolds` takes the whole `backend.fileHolds`;
  the crash arm holds only code's half `onFs (nameAtFQJ (backendPathOf dd) srvRowShare B.i0 B.J)`. New spec
  `bootstrapBackendExistNamed.spec` (`Spec/…/etcdserver/bootstrapBackendExistNamed.lean`): `{{ isPkgInit fileutil ∗ onFs
  (nameAtFQJ p q i J) }} Exist p {{ RET #true; onFs (nameAtFQJ p q i J) }}`, proved by `bootstrapBackendExistNamed.wp_proof`
  (`os.Stat.wp_fileAnySW` at the fraction, `fsNoErrAt_of_all`; `existHolds`' file case), linked
  (`etc/link-lean-first-server.txt`, `=…fileutil.wp_Exist`). Nothing uses it yet.
- **The arm's shape (worked out, not written; the generic form, as `recoverSnapshot.specAtM`):**
  `bootstrapBackend.specRestartAtM nt Fw Ph Tk` = `specRestartAt`'s with `backend.fileHolds (backendPathOf dd) D`
  replaced by an abstract file input `Fx` and the open's mode `md0 : BMode`, its frame `Qc0`, plus:
  `Fx`'s `Exist` (plain: `existHolds`; crash: `existNamed`, `Fx` holding code's `nameAtFQJ`); `Fx -∗ ∀ P W Pk,
  newFileM path nf D Qc0 P W Pk md0` (plain: `fileHolds` is `newFileM … .plain`; crash: `srvOpen0Lent`, which is
  already `∀ P W Pk`); the fresh-names update's `kbIcM … md0` (crash: the certificate law, quantified over the
  protocol names the proof allocates: `∀ γA π γB gx, kbIcLaw γB (bootP …) (mvccW gx) (batchLockInv (γA.withPh (futPhys
  π γB)) (metaTMR cl … (Ir γB))) (srvICF …)`, option (A)); on the recovery branch, `∀ γB P W Pk, openOutM path γB P W Pk
  nf Qc0 md0 -∗ |NC={⊤}=> (rsbRecPreM's mode-specific parts at γB.db)` (crash: `srvStopLent` then `srvRsbRecPreK`'s
  inputs), and `recoverSnapshot.specAtM` in place of `specAt`; posts with `newPostKM … md0.tagOf` /
  `(bm is).tagOf` and `openOutM … md0` / `openOutM … (bm is)` in place of `bootBackendRowsR`'s `Hpath` (`bPath`).
  `specRestartAt` is the instance at `.plain`, `Fx := fileHolds` (so `Link` stays unchanged). The two questions
  below decide that wand's and the post's text.
- **(G1) STOPPED: `bootOkRK … (some _)`'s `Hpath` has no source in crash mode.** `bootOkRK`'s row `"Hpath" ∷ backend.bPath
  d.γB.db (backendPathOf dd)` is the **whole** claim on `db` (`bPath = onFs (∃ i, boltIno γ i ∗ nameAtF path i)`,
  `nameAtF` at fraction 1). Q4 parametrized only `Hnew` by the tag `t`. A crash-mode open leaves the rows `½` of `db`'s
  claim (`srvOpen0Lent`'s commit closes the `.open0` row with `Hn0`, `osNames B.J {db} ½ h0`; the `.open0`/`.stopped`
  rows keep it through the restart, the crash law `bkRowNext.law` needs it), so code can never hold the whole claim:
  `bootOkRK … (some _)` is unprovable as written, and `bootstrap`'s crash-mode caller cannot end there. `bootOkRK` is
  mentioned by the axiom `bootstrap.wp_proofRestart` (post, through `bootOkR := bootOkRK … none`), so a change is for
  the coordinator. Candidate (B1): `Hpath` at the tag, `match t with | none => bPath d.γB.db path | some _ => ∃ J,
  bPathQ d.γB.db path srvRowShare J` (or at a fraction parameter), so `bootOkR` (`t = none`) is unchanged by `rfl`;
  then `NewServer.wp_proofR`'s use of `Hpath` (`NewServerR.lean:2089-2151`, into the server's snapshot resources; the
  snapshot rename's `rsbRecPreM` already takes the path's claim at `c2`/`s2` since (F)) takes the fraction (not checked). Candidate (B2): the crash post carries `openOutM … md0`
  in place of `Hpath` (a separate row family for the crash `bootOkRK`).
- **(G2) STOPPED: the recovery branch's `bPathQ γB.db path ½ B.J` has no source after the crash-mode open.**
  `srvRsbRecPreK` takes code's `bPathQ γd (backendPathOf dd) srvRowShare B.J` (`rsbRecPreM`'s path claim at `c2 = ½`).
  After `OpenBackend` in crash mode code holds `openOutM … (.crash B.i0 …)` = `cmtInvKc … ∗ Qc ∗ onFs (∃ j b, nameDirF
  path j b)` and `tagIno γB.db (some B.i0)` (the `boltIno`); `srvOpen0Lent`'s commit **drops** code's half (`icases
  (hsplit h0).1 $$ Hn with ⟨-, Hn0⟩`) and its `Qc` is `Wt ⟨w, .open0⟩` only, and `openOutM`'s `nameDirF` forgets the
  directory inode (`∃ j`), so `nameAtFQJ … B.J` cannot be rebuilt. Candidates: (P1) `srvOpen0Lent`'s `Qc` becomes `Wt
  ⟨w, .open0⟩ ∗ onFs (nameAtFQJ dst srvRowShare B.i0 B.J)`: the commit hands code's half back, with a share of the
  directory's `osPathS`/`osCallPerm` split off before the open (`osCallPerm_split` exists; `osPathS` at a general `DFrac`
  needs a split lemma: `osPathS_frac` is for `own`), the rest going to `newFileM`'s `nameDirF`; a lemma statement only,
  no spec. (P2) `openOutM`/`newOutM`'s crash case keeps the inode (`nameDirF path j b` at `newFileM`'s `j`, which then
  becomes a parameter): `OpenBackend.spec`'s text, ledger. (P1) looks local; (G1) decides what fraction the post keeps,
  so they are asked together.
- **Next after the decisions:** write `specRestartAtM` (ledger first) in `Spec/…/bootstrapBackendRestartAt.lean`, the
  proof by generalizing `wp_proofRestartAt` (`Proof/…/bootstrapBackend.lean` lines 69-1180: `hExH` → `Fx`'s `Exist`; the
  `OpenBackend.spec_plain` call (line 196) → `hOB … md0 Qc0` with `newFileM` from `Fx` and `openPre`'s `kbIcM` from the
  law; `Hpath` (lines 335-405, 545, 683, 805, 944) → `openOutM … md0` and, on the recovery branch, the `|NC` wand run
  in a `wp_ncfupd` before `hRS`'s call; `hRS` → `recoverSnapshot.specAtM`), then `specRestartAt_of_M`; then a crash
  bundle beside `RecPreK.lean` (`srvOpen0Lent`, `srvStopLent`, `srvRsbRecPreK`, `existNamed`) and `bootstrap`'s caller.
- **Build and gates (2026-12-06, after merging `lean`):** full VM build 74049 jobs, exit 0; `tcb-report --check` matches
  (313 axioms, 0 `sorry`s, 63 opaques: `lean`'s T5(b) added 4 and 2); tier ok (202); bounds ok (379). Fresh reach scan, all
  10204 roots, `nomention bootstrapBackend.existNamed.law bootstrapBackendExistNamed.spec`: no axiom mentions them.

**Earlier START HERE (2026-12-05, (M1) session; branch `b4r-r4/2026-12-05`; (Q1) = (M1) decided by coordinator-E #50 7447471832;
(Q2) still open with 03/b57933be).**
- **(M1) done (ledger "(M1): …").** `OpenSnapshotBackend.spec`, `rsbRecPreM`, `RecoverSnapshotBackend.spec` take `bm :
  Fs.Ino → BMode`: `∀ is, openPre … (bm is)` (the mode enters `openPre` only through `kbIcM`: (M1)'s reading of the one
  other place the mode is in the pre), the continuation's `newFileM … (bm is)`, the success post under `∃ is` with
  `(bm is).tagOf` and `openOutM … (bm is)`. Plain corollaries and `rsbRecPre` unchanged (`fun _ => .plain`).
  `srvRecLent`'s continuation is already the family `fun is => .crash is …` (docstring updated); `snapHeld` untouched.
- **`recoverSnapshot`'s crash-mode arm, as a generalization (ledger "`recoverSnapshot.specAtM`").** New proved spec
  `recoverSnapshot.specAtM` (`Spec/…/etcdserver/recoverSnapshot.lean`): `specAt` plus the base recovery's `c2 s2 bm Qc Qr`
  and the revival's `bmR QcR QrR` (functions of the revival pair `p` and its data `D1`, so the plain instance can read
  the post back), premise `fracRest c2 s2`; `recSnapPreM` (over `rsbRecPreM`), `recSnapNewM` (tag), `recSnapNew_eq`.
  `recoverSnapshot.wp_proofAtM` is the old proof generalized (about 30 local edits: Hrd's existentials gain the mode,
  the RSB call is `hRSB` at the mode, the posts carry `is`). `recoverSnapshot.specAt_of_M` derives `specAt` (text
  unchanged; `recSnapPre_M`, `recSnapPreM_plain`); `wp_proofAt` is its instance, so `Link.lean` is untouched.
- **The crash bundle (`dist/crash/RecPreK.lean`, new, defs).** `srvRecMode γ B gic : Fs.Ino → BMode` (the family
  `srvRecLent` opens at), `srvRowShare_fracRest`, and `srvRsbRecPreK`: the old backend's crash-mode `Close` premises
  (stop channels at `some B.i0`, its `cmtInvKc γo … B.i0`), `snapHeld`, code's `bPathQ γd (backendPathOf dd) srvRowShare
  B.J`, `∀ is, openPre … (srvRecMode … is)` and `srvRecLent`'s inputs give `rsbRecPreM … (some B.i0) … srvRowShare (some
  srvRowShare) (srvRecMode γ B gic) (Wt ⟨w, .open1 j⟩) (fun is => Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)`; the
  update's `recClosedM γo (some B.i0)` is `recClosed γo`, which `RecoverSnapshotBackend`'s `Close` supplies (T1).
- **Ordering decided here (no statement needed):** `srvStopLent` (`open0 → stopped`) runs in the caller **before**
  `recoverSnapshot`, on the recovery branch (known from `m0.1 < σ.base.index'`, a pure fact): `srvRecLent` needs `Wt
  ⟨w, .stopped⟩` when the recovery wand is applied, which is before `Close` (inside `RecoverSnapshotBackend`), and that
  wand is not an update. The two phases' rows are the same text, so stopping early is sound; the skip branch keeps
  `.open0` (`.kept`). A revival (torn files) recovers at `p.1 > σ.base.index'` and needs the same, at `bmR p D1`.
- **Next (START HERE for the crash-mode `bootstrapBackend` arm, about 1512 lines plain):**
  1. its statement (new proved spec, ledger first): `specRestartAt`'s with the slot's rows in place of
     `backend.fileHolds (backendPathOf dd) D`: `srvFilesLent Nk Wt (srvRowsT …) (srvRowsP …)`, `Wt ⟨w, .settled⟩`, the
     rows' `B` (`B.Dn = D`, `B.i0`, `B.J`), **(Q2) where `nameDirF` enters: the arm's pre takes code's half
     `onFs (nameAtFQJ (backendPathOf dd) srvRowShare B.i0 B.J)` (`srvOpen0Lent`'s input), the product of `nameDirF`
     at the split site (`srvBkRow_init` = `bkNameH_split` of code's `onFs (nameDirF (backendPathOf dd) B.J db)` and the
     image's whole claim, run where the rows are formed at `RowPh.init`, before the arm); so `nameDirF` is a premise of
     the split site, not of the arm, and (Q2)'s answer changes only who calls `srvBkRow_init`**, the certificate law `kbIcLaw … (srvICF
     …)` as an explicit hypothesis (#50 7436498119, option (A)), `token B.γt`, `token B.γt1`, `□ bkImgAny γ B.ρo Ds` on
     the recovery branch, and fresh `gic`s (`savedPredOwn gic □ (srvICF …)`, allocatable in the arm); post: today's
     with the new backend's tag `some _` (`newPostKM … (some B.i0)` kept / `(some is)` recovered) and `Wt` at `.open0` /
     `.open1 j`.
  2. the proof: `OpenBackend.spec` at `.crash B.i0 (srvKBWF … B.γr B.Dn) (srvICF …) gic B.γt` with `srvOpen0Lent`
     (`newFileM`), then on the recovery branch `srvStopLent` (needs `notCrashed`: `wp_ncfupd` around a step), then
     `recoverSnapshot.specAtM` at `srvRowShare (some srvRowShare) (srvRecMode γ B gic1) (Wt ⟨w, .open1 j⟩) (…)`, its
     recovery wand from `srvRsbRecPreK` plus `recSnapPreM`'s ghost vars (`recSnapPre`'s, as today); the old backend's
     `cmtInvKc γo …` comes from `OpenBackend`'s `openOutM … (.crash B.i0 …)`.
  3. then `bootstrap`'s crash-mode caller to `bootOkRK … (some _)`, and the `.kept` path.
- **Build and gates:** full VM build 74015 jobs, exit 0; `tcb-report --check` matches (309 axioms, 0 `sorry`s, 61
  opaques); tier ok (202); bounds ok (379). Fresh reach scan, all 10199 roots, `nomention OpenSnapshotBackend.spec
  RecoverSnapshotBackend.spec rsbRecPreM rsbRecPre rsbRecPre_M recSnapPreM recSnapPre recSnapNewM recSnapNew
  recoverSnapshot.specAtM recoverSnapshot.specAt srvRecMode srvRsbRecPreK`: no axiom mentions any of them.

**Earlier START HERE (2026-12-05, task 4 session; branch `b4r-r4/2026-12-05`; STOPPED on two design questions, for 03).**
- **Setup change:** `notes/etcd-crash-b4r-r4-krf.patch` is folded in (commit `c621731206`, OK worker-b57933be #50
  7447202762: the three proof-internal lines of `CrashImageKRFHolds.lean`); the branch builds without applying it. The
  patch file stays for reference; delete it once b57933be's branch has merged this.
- **Where task 4 wires:** no crash-mode restart proof exists. `bootstrap`'s restart is the axiom
  `bootstrap.wp_proofRestart` over `bootstrapRestartContract`, whose pre hands code the whole backend file
  (`srvFilesRTA`'s `backend.fileHolds`); the proved `bootstrapBackend.specRestartAt`/`recoverSnapshot.specAt` open the
  backend in plain mode (`OpenBackend.spec_plain`, `RecoverSnapshotBackend.spec_plain`). The crash-mode site is a new
  `bootstrapBackend` restart arm (and `recoverSnapshot`'s) over `srvFilesLent`: `OpenBackend` at `.crash B.i0` with
  `srvOpen0Lent` (`settled → open0`, both cases), on `.recover` `srvStopLent` after `Close`, then
  `RecoverSnapshotBackend`'s wand from `srvRecLent`; post tag `bootOkRK … (some _)`.
- **Done (`KBStep.lean`, proved, no statement or definition changed):**
  - `srvRecIdx`: `metaIdxOf B.Dn = c`, `metaIdxOf Ds = jx`, `uint.Z c < uint.Z jx` give `srvRenStepLent`'s
    `uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)` (`word`).
  - `srvStopLent`: the `open0 → stopped` ghost step through `srvFilesLent` (`notCrashed` in and out; the two phases'
    rows are the same text).
  - `srvRecLent`: `rsbRecPreM`'s two lent parts in crash mode, from `srvFilesLent`, the old backend's `cmtInvKc γo …
    B.i0`, `□ bkImgAny γ B.ρo Ds`, `Wt ⟨w, .stopped⟩`, `token B.γt1` and `savedPredOwn gic □ (srvICF γ B.ρo B.γr1 B.Dn)`,
    the index premise by `srvRecIdx`: `(recClosed γo -∗ renStep …)` (`srvRenStepLent`) and `∀ is, fileAtID … is B.J Qr
    -∗ renamedDur … -∗ newFileM … (.crash is (srvKBWF … B.γr1 B.Dn) (srvICF …) gic B.γt1 …)` (`srvOpen1Lent`, its
    `kbStepI` by `srvKBWF_step`, the shot read off the renamed name's file part).
  - (T3a)'s code half: `bkNameH_split` (`onFs (nameDirF dst J db) ∗ onFs (bkNameH J i0) ⊢ |={E}=> onFs (bkNameHQ J i0
    srvRowShare) ∗ onFs (nameAtFQJ dst srvRowShare i0 J)`, `osShN ⊆ E`; `h.cur !! db = some (.file i0)` from the
    promise at `K := True` and `osNames_histCoh`) and `srvBkRow_init` (the image's `bkImgRow`, code's `nameDirF` and
    the row's other contents give `srvBkRowT … .settled`, the shared mode and code's half).
- **STOPPED, design question 1 (for 03): the snapshot backend's mode names an inode code learns only at the rename.**
  `BMode.crash i0 …` carries the file's inode, and `OpenSnapshotBackend.spec`, `rsbRecPreM` and
  `RecoverSnapshotBackend.spec` fix `bm` before the call; the continuation is `∀ is, fileAtID … is … -∗ … -∗ newFileM
  … bm`. The `.recover` open's inode is the renamed `is` (`os.Rename.spec`'s `∃ is`, `snapHeld` hides the inode), so
  `srvRecLent`'s continuation is at `.crash is …`, which no fixed `bm` matches. Candidates: **(M1)** a mode family: the
  three specs take `bm : Fs.Ino → BMode` (continuation `newFileM … (bm is)`, success post `∃ is, newPostKM … (bm
  is).tagOf ∗ openOutM … (bm is)`), plain corollaries at `fun _ => .plain` (texts unchanged); `bootstrapBackend`'s crash
  post then has the tag `some is` under an `∃` (`bootOkRK`'s `t` chosen by the caller, no change to `bootOkRK`'s
  text). Proved specs only, ledger-first. **(M2)** code learns `is` first: `snapHeld` exposes the inode (trusted text:
  `snapHeld` is in `bootstrap.wp_proofRestart`'s pre) and `os.Rename.spec` ties the renamed inode to `src`'s. (M1)
  looks least invasive.
- **STOPPED, design question 2 (for 03 / b57933be): where code's directory side of the backend path comes from.**
  `srvOpen0Lent` takes `onFs (nameAtFQJ (backendPathOf dd) srvRowShare B.i0 B.J)`; `srvBkRow_init` makes it from the
  image's whole claim and `onFs (nameDirF (backendPathOf dd) B.J db)` (the snapshot directory's `osPathS` at `J` and a
  share of its call permission). Today the crash contract's pre hands code the whole `backend.fileHolds` (path, claim and
  file), while the keep-form image (`srvCrashImageAtK`) holds the claim in `bkImgRow`; neither holds `nameDirF` alone.
  The crash-mode contract's pre (beside `srvFilesLent`, `walFilesH`) must carry it, and the image-to-rows split site
  (where `srvKeepRF`'s rows are formed at `RowPh.init`) does not exist on the branch yet.
- **Left after the decisions:** the crash-mode restart arms of `recoverSnapshot` and `bootstrapBackend` (the plain proofs
  are 951 and 1512 lines; the crash-mode ones go through `OpenBackend.spec`/`RecoverSnapshotBackend.spec` at the crash
  bundles above), the `.kept` open's call, the old backend's crash-mode `Close` (`recClosed γo` for `srvRecLent`'s
  update), the contract and the image-to-rows split.
- **Build and gates:** full VM build 74013 jobs, exit 0; `tcb-report --check` matches (309 axioms, 0 `sorry`s, 61
  opaques); tier ok (202); bounds ok (379). Reach: no definition or statement changed (only new theorems, which no
  axiom can mention), so no new `nomention` scan was needed; the last one (items 2 and 3) stands.

**Earlier START HERE (2026-12-05, items 2 and 3 session; branch `b4r-r4/2026-12-05`; (O2′) and (T3a) provisionally OK'd by
coordinator-E #50 7446561541, etcd-grove-03 may still redirect; nothing lands before review).**
- **Merged `origin/lean`** (the bootstrap restatement): `bootOkRK` takes `Lk`/`Ir` after `Rw` (its `Hcons` and `Hnew`
  rows lean's, `Hnew` at the mode tag `t`); `bootOkR … Rw Lk Ir := bootOkRK … none Rw Lk Ir`, `bootOkR_eq` by `rfl`.
- **Item 2, (O2′) (ledger "(O2′): …").** New `backend.nameAtFQJD`/`fileAtID` (`fileAtI` with `nameCrash h J b
  (durNamed i)` at the claim's own `h`), `fileAtID_fileAtI` (`RenStep.lean`). `OpenSnapshotBackend.spec`'s and
  `rsbRecPreM`'s continuations take `fileAtID` (docstrings cite Go: `server/storage/backend.go:75`, `syncDir` after the
  `os.Rename` of line 71, `fileutil.Fsync` at 133, pin `d60ae0595`). Proof: `osNames_next` on code's share before
  `syncDir`, which is called at `max (x + 1) h.next`; `osNames_histCoh` + `crashLeaves_of_coh`. Plain corollaries'
  texts unchanged. **`crashK.srvOpen1Lent`** (`KBStep.lean`): the `renamed → open1` crash-mode `newFileM` from
  `srvFilesLent`, the continuation's `fileAtID … srvRowShare is B.J (Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)`,
  `token B.γt1`, `kbStepI`/`savedPredOwn` (Qc := `Wt ⟨w, .open1 j⟩`); payload at `(Ds, Ds)` by `srvKBWF_top`.
- **Item 3, (T3a) (ledger "(T3a): …").** `srvBkRowT .settled` holds `bkNameHQ B.J B.i0 srvRowShare`;
  `srvBkRow_settled` gives `bkImgRowQ … srvRowShare` (new, `bkImgRowQ_one`). **`crashK.srvOpen0Lent`**: the `.kept`
  `settled → open0` `newFileM` from `srvFilesLent`, code's `onFs (nameAtFQJ dst srvRowShare B.i0 B.J)` and `Wt ⟨w,
  .settled⟩` (Qc := `Wt ⟨w, .open0⟩`); payload by `srvKBW_split`/`srvKBWF_open`, abort by `srvKBWF_counters`. Where
  code's half comes from (splitting the image's whole claim when the slot's rows are minted) is the wiring's.
- **b57933be's `CrashImageKRFHolds.lean` breaks under (T3a)** (`bkRowK_next_settled`): not edited on the branch; the
  VM-tested patch is `notes/etcd-crash-b4r-r4-krf.patch` (three lines: `bkImgRow` → `bkImgRowQ`, `bkNameF` → `bkNameFQ`,
  `DFrac.own 1` → `DFrac.own srvRowShare`). **The branch builds only with it applied** (the full build below had it).
- **Build and gates.** Full VM build with the patch applied (merge + these changes) 74013 jobs, exit 0. Fresh reach
  scan, all 10199 roots, `nomention nameAtFQJD fileAtID fileAtID_fileAtI OpenSnapshotBackend.spec
  RecoverSnapshotBackend.spec rsbRecPreM rsbRecPre srvBkRowT srvBkRowP srvRowsT bkImgRowQ srvBkRow_settled srvOpen1Lent
  srvOpen0Lent srvKBWF_top srvKBWF_counters bootOkR bootOkRK`: only `bootstrap.wp_proofRestart` through `bootOkR`/
  `bootOkRK` (Q4's, signed off; post only); none of (O2′)/(T3a)'s names. Tier ok (202), bounds ok (379).
- **Not started: task 4** (`.kept`/`.recover` over `srvFilesLent`, discharging `srvRenStepLent`'s
  `metaIdxOf B.Dn ≤ metaIdxOf Ds` from the `View`'s `c`, `metaIdxOf_encMeta`'s `j` and `RecoverSnapshotBackend.spec`'s
  `uint.Z c < uint.Z md.Index'`): no wiring site consumes `srvRenStepLent`/`srvOpen*Lent` yet.

**Earlier START HERE (2026-12-05, step 4 (C1′) session; branch `b4r-r4/2026-12-05`; (C1′) pending etcd-grove-03's confirmation).**
- **Done, (C1′) with placement (i) (ledger "(C1′): …"):** `Fs.osAUnc` (`Proof/os/SharedAu.lean`) takes its outer mask
  as a last explicit argument with default `osAuMask` (`osAUncPre α β Q M Ψ u`, `osAUnc α β Q (M := osAuMask)`,
  `osAUnc_unfold`/`osAUnc_coiter` the same), so every existing use is the same term; new `osAUnc_mask_weaken` and
  `osAUnc_au` (`notCrashed ∗ osAUnc α β Q M ⊢ AU <{α}> @ M, ∅ <{∀∀ o, β o, COMM notCrashed ∗ Q o}>`). `bbolt.Open.specC`'s
  update is `osAUnc iprop(osNames … ∗ fileHoldsMDurC i D) (fun γ => ⌜γ.ns = N⌝ ∗ boltCrashRec γ i D D ∗ osNames …) Q
  (boltAuMaskC N)`, `newFileM`'s crash update `Fs.osAUnc iprop(osNames … ∗ fileHoldsMDurC i0 D ∗ KB D D) (fun _ : Unit =>
  bkRecAt … ∗ osNames …) (fun _ => Qc) (…)`. `Open`'s proof: the peek under `wp_ncfupd`; `os.OpenFile`'s `osAUnc` built
  from bbolt's by coinduction (token passed through), mask widened; the commit under `wp_ncfupd` with `osAUnc_au` into
  `open_commit` (unchanged). `kvGlue_OpenC` rebuilds bbolt's update from `newFileM`'s by coinduction. One more spec change
  was needed: `os.OpenFile.specCreateSnc`'s error arm had lost `specCreateS`'s `¬ FsNoErr ∨ ¬ PathFits (child d b)`
  (which `Open.specC`'s error post needs); now the same as `specCreateS`'s (proof: `specCreateS`'s case split, the
  no-error triple generalized to `osAUnc`; `specCreateS` from it by `osAU_osAUnc`). bbolt's `Link` regenerated
  (`gen-link.py --bbolt`, on the VM: it reads Perennial's sources), `Open.wp_proofC`'s `hCS` is `specCreateSnc`.
  (ii), a `boltAUnc` in bbolt's `Api.lean`, was not needed.
  Full VM build (`vmlake -j 40 build`, at `3f281d010f` plus notes) 74011 jobs, exit 0. `tcb-report --check`: matches (309 axioms, 0 `sorry`s, 61 opaques); tier ok (202); bounds ok (379). Fresh reach scan, all 10199 roots, `nomention osAUnc osAUncPre osAUnc_mask_weaken osAUnc_au Open.specC newFileM specCreateSnc specCreateS kvGlue_OpenC openFileDbC boltAuMaskC`: no axiom mentions any of them.
- **STOPPED on two design questions (for 03), items 2 and 3.**
  - **Item 2 (`renamed → open1`): the promise upgrade has no commit bound tied to the row's history.** The `.open1`
    row holds `bkNameHQ B.J is srvRowShare` (`nameCrash h J db (durNamed is)`); the `.renamed` row has `bkRenNameHQ B.J
    B.i0 is srvRowShare` (`durOldNew`, minted at the rename's entry `x`, the row's `h = h0.log x e cd`, existential in
    the row). Upgrading needs every entry of `h` committed (`osNames_histCoh` + `crashLeaves_of_coh`): a commit bound
    `≥ h.next = x + 1` for the row's `x`. The continuation of `OpenSnapshotBackend`/`RecoverSnapshotBackend` gets
    `renamedDur src dst = ∃ x', renameEntF src dst x' ∗ osCommitLb (x' + 1)`, whose `x'` is not tied to the row's `x`
    (nor to code's half's history from `fileAtI`). Candidates: **(O2′)** the continuation's renamed name comes back
    durable: `fileAtI dst c2 is J Qr` → a `fileAtI` whose `nameAtFQJ` also holds `nameCrash h J b (durNamed is)` for its
    own `h` (proof inside `OpenSnapshotBackend`: before `syncDir`, `osNames_next` on code's half gives `osLogLb h.next`;
    pass `max (x+1) h.next` to `syncDir`, `osCommitLb` past every entry, `osNames_histCoh`, `crashLeaves_of_coh`); the
    accessor then gives the row's half code's promise (`osNames_agree`: the same `h`). Changes `OpenSnapshotBackend.spec`,
    `RecoverSnapshotBackend.spec`, `rsbRecPreM` (the continuation's hypothesis; plain corollaries unchanged), no
    trusted text. **(O1)** the rename's log index through `renStep`'s `Qr` (indexed by the outcome) and `os.Rename.spec`/
    `renamedDur` tied to it: changes `renStep`, `os.Rename.spec` and its proof, both storage specs. (O2′) looks least
    invasive.
  - **Item 3 (`.kept`'s `settled → open0`): code cannot pin the claim's history.** `newFileM`'s crash arm fixes `h`
    outside the update (`∃ j b h, … ∗ osAUnc iprop(osNames j {b} 1 h ∗ …)`, as `Open.specC`, `os.OpenFile`'s specs:
    `∀ h`). At `.renamed` code holds `½` of `db`'s claim (from `fileAtI`), so the row's `h` agrees with code's
    (`osNames_agree`). At `.settled` the row holds the whole claim (`bkNameH`), code none: the `h` code names when
    building `newFileM` cannot be shown equal to the one the update's opening finds (a peek returns it, but the row is
    re-quantified at the next opening; there is no persistent witness of a claim's history). Candidates: **(T3a)** code
    holds `½` of `db`'s claim from the restart's start (the `.settled` row at the rows' share, `bkNameHQ`, as `.open0`
    on), so the `h` agrees as at `.renamed`: changes `srvBkRowT .settled` (b57933be's `CrashImageKRF*` read it; the
    exact texts to send); **(T3b)** a persistent lower bound of a claim's history in the file extension (a Perennial-
    side / `GooseLang/Ext/Fs` change, trusted text): no. (T3a) looks right.
- **Not started:** items 2–4 (item 4 wires them; its index premise discharge as planned).
- **For worker-b57933be:** nothing in this session touches `CrashImageKRF*.lean` or the `.renamed` row's inputs to
  `bkRowK_next_ren`; (T3a), if chosen, changes the `.settled` row.

**Earlier START HERE (2026-12-05, step 4 (P1) session; branch `b4r-r4/2026-12-05`; decision etcd-grove-03 #50 7442867425).**
- **Done (ledger "(P1): the payload inside `newFileM`'s crash update"):** the check held: the crash-mode `New`
  (`newBackend.wp_proof` → `wp_core` over the private `bbolt.kvGlue_OpenC`) uses `KB D D` only at bbolt's commit point
  (into `recInv` with the record; the abort hands it back). `newFileM`'s crash arm now has `KB D D` in its update's `α`
  (`AU <{ osNames j {b} 1 h ∗ fileHoldsMDurC i0 D ∗ KB D D }> … <{ bkRecAt … ∗ osNames …, COMM Qc }>`), not beside it;
  `kvGlue_OpenC`'s pre follows (`… ∗ Z`, no `KB D D`), its opening takes the payload out of the caller's update and its
  abort puts it back. No spec text changes (every spec naming `newFileM` is generic in the mode).
- **STOPPED on a design question (for 03), item 4 (`renamed → open1`), and the same for `.kept`'s `settled → open0`:**
  `newFileM`'s crash update is a **plain** `AU`, and so is bbolt's `Open.specC`'s, which it feeds
  (`Spec/go_etcd_io/bbolt/Open.lean`). Its accessor must open the rows (`srvFilesLent` at `⟨w, .renamed j⟩`: the
  file `is`, the payload and the row's `½` of `db`'s claim are there), and `srvFilesLent`'s opening takes
  `notCrashed`, which a plain `AU` never hands its accessor (this file's "The decision": "the callee updates need
  crash-aware (`…Nc`) forms"). Taking them out before `OpenBackend` is the crash window (P1) closed. So `Open.specC`
  and `newFileM` need the crash-aware form. Where `Open`'s proof opens the update (`Proof/go_etcd_io/bbolt/Open.lean`):
  (i) `openFileDbC_shared`'s peek for the log's bound (`Hlb`, a ghost step before `os.OpenFile`: `wp_ncfupd` gives the
  token there, as in `DB.Close`'s proof); (ii) `os.OpenFile`'s update, which lends the claim from bbolt's update
  (`Hoau'`): it must become `os.OpenFile.specCreateSnc`, the `osAUnc` variant (`OpenFileS.lean`, which exists: its opening
  gets `notCrashed`), so `Open.specC`'s callee `hCS` changes, and `Link`'s; (iii) the commit (`open_commit` at `⊤`
  inside the WP: `wp_ncfupd` again). Candidates: (C1) as `wal.Exist` (step 0, `ff8cdee506`): `Open.specC`'s update
  becomes the crash-aware form itself, `notCrashed -∗ AU <{…}> … <{…, COMM notCrashed ∗ Q γ}>` (its only caller is
  `kvGlue_OpenC`), and `newFileM`'s crash update the same (`notCrashed -∗ AU … COMM notCrashed ∗ Qc`), the crash-mode
  `New` passing the token through; (C2) bbolt's `ncAU nc` with a parameter `nc` (as `DB.Close.specC`/`Tx.Commit`), the
  restart passing `nc := true`: more general, but no caller wants `false` today. (C1) looks least invasive.
- **03 chose (C1) (#50 7443092245), and (C1) in `wal.Exist.spec`'s shape does not work for `Open` (found before
  writing; STOPPED again, for 03).** The shape `notCrashed -∗ AU <{α}> @ M, ∅ <{β, COMM notCrashed ∗ Q}>` hands the token
  over once, for good: an abort gives back the `AU`, with the token still inside it (the client keeps it in its
  `iauintro` frame, as `wal.Exist.wp_filesLent` does). `wal.Exist`'s proof opens its update once and commits. `Open`'s
  proof opens the caller's update and aborts it twice: (i) `openFileDbC_shared`'s peek for the log's bound (`Hlb`); there
  `wp_ncfupd` must get the token back before the step, but it is gone into the `AU`; (ii) every opening of
  `os.OpenFile`'s update (`Hoau'`), which aborts bbolt's update (outcome `none`, or an abort); under
  `specCreateSnc` each opening of the `osAUnc` gets `notCrashed` and must hand it back at once (`osAUncPre`), which the
  wand form cannot do. What works is the `osAUnc` shape: each opening takes `notCrashed` and gives it back right away
  (`notCrashed -∗ |={M, ∅}=> α ∗ notCrashed ∗ ((α ={∅, M}=∗ itself) ∧ ∀∀ γ, β γ ={∅, M}=∗ Q γ)`, a greatest fixpoint).
  The restart's accessor is exactly that (`srvFilesLent` returns the token at the opening). Candidates: (C1') a bbolt
  `osAUnc`-shaped update (`boltAUnc`: `osAUnc`'s definition with bbolt's mask `boltAuMaskC N` and a binder in the
  commit; in bbolt's `Api.lean`, or as `osAUnc` with the mask a parameter, `Proof/os/SharedAu.lean`, `osAUnc M α β Q`, the
  existing one at `osAuMask`). `Open.specC`'s update and `newFileM`'s crash update both become that, in place. `Open`'s
  proof: the peek under `wp_ncfupd`, `os.OpenFile`'s `osAUnc` from it (each opening passes its token to bbolt's
  update's), the commit under `wp_ncfupd` (`open_commit` needs a plain `AU`: unfold the fixpoint once, or a variant of
  `open_commit` over the accessor). `kvGlue_OpenC` builds bbolt's from `newFileM`'s by coinduction (`…_coiter`). No
  generic one exists in Perennial (`grep`: only `osAUnc`, fixed at `osAuMask`); a generic `AUnc` there would be a
  Perennial change (`notes/perennial-changes.md`), so a local definition here first.
- **Not started:** items 4 (the `renamed → open1` update itself), the `.kept` `settled → open0` update, item 5
  (`.kept`/`.recover` over `srvFilesLent`, with `srvRenStepLent`'s index premise discharged in the wiring). The plan for
  item 4 stands once the update can open the rows: open them at `.renamed j` (the row's `KB B.γr1 (if Ds = Dn then Dl
  else Dn) Ds` gives `srvKBWF … Ds Ds` by `bkPayload`'s persistence and `□ bkImgAny Ds`), join `fileAtI … ½ is B.J Qr`'s
  claim with the row's `½` at `B.J`, upgrade the promise with `syncDir`'s `osCommitLb (x+1)`, close at `.open1 j` with
  `bkRecAt` and `token B.γt1`.
- **For worker-b57933be:** nothing in this session touches `CrashImageKRF*.lean`.

**Earlier START HERE (2026-12-05, step 4 (J1) session; branch `b4r-r4/2026-12-05`; decision etcd-grove-03 #50 7442029890).**
- **Done (ledger "(J1): the destination's directory named …"):** `nameAtFQJ path q i J` (`nameAtFQ` with the directory a
  parameter; `nameAtFQ_J`), `bPathQ γ path q J` and `fileAtI path q i J F` generalized in place (`bPath_bPathQ` replaces
  `bPathQ_one`), `renStep src dst γ s1 s2 j' F Qr` (the update's `j'` binder now the parameter, and its pure facts gain
  `NameOk bs ∧ NameOk bt`, found by the instance's proof: `child` is injective only on valid names), `renStep_plain …
  J F`. `os.Rename.spec` (binder `J`, pre `bPathQ γ dst c2 J ∗ renStep … J F Qr`, post `fileAtI dst c2 is J Qr`),
  `OpenSnapshotBackend.spec` (binder `J`, error post at `J`), `rsbRecPreM` (`∃ J, bPathQ … J ∗ (… renStep … J …) ∗ (∀ is,
  fileAtI … J Qr -∗ …)`: the bundle's maker picks `J`, since `RecoverSnapshotBackend`'s binders are fixed before the wand
  gives the claim) and `RecoverSnapshotBackend.spec`'s error post (`∃ J, bPathQ … J`) generalized in place; the plain
  statements unchanged (proofs through `bPath_bPathQ`).
- **Done, item 2 (`KBStep.lean`, `srvRenStepLent`, proved):** from `srvFilesLent Nk Wt (srvRowsT id B KT KB)
  (srvRowsP dd B KP KB)` (`KB := fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn`), code's `cmtInvKc γo … B.i0 (KB B.γr) IC gic
  B.γt`, `recClosed γo`, `□ bkImgAny γ B.ρo Ds`, `⌜metaIdxOf B.Dn ≤ metaIdxOf Ds⌝` and `Wt ⟨w, .stopped⟩`, with `↑Nk ⊆
  osAuMask`, `↑cmtN ⊆ osAuMask \ ↑Nk` and `dst = dsn/db`: `renStep src dst γd none (some srvRowShare) B.J (fun i => onFs
  (fileHoldsMDurS i Ds)) (fun is => Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)`. The opening opens the rows at
  `.stopped`, takes (`cmtKc_take`), joins the row's `½` of `db`'s claim with code's lent half (`osNames_agree` at `B.J`);
  an abort, or a commit with no effect, untakes (`cmtKc_untake`) and closes at `.stopped`; a commit that renamed mints
  `durOldNew` (`nameCrash_rename`), runs `srvBkRow_renameStepS` and closes at `⟨w, .renamed j⟩`. Code passes it to
  `OpenSnapshotBackend` with `c2 := ½`, `s2 := some srvRowShare`, `J := B.J`.
- **Item 3** (the index facts) has no standalone statement: they are `srvRenStepLent`'s `⌜metaIdxOf B.Dn ≤ metaIdxOf
  Ds⌝` premise, discharged in the `.recover` wiring (`metaIdxOf B.Dn = c` from the caller's `View`, `metaIdxOf Ds = j` by
  `metaIdxOf_encMeta`, `c < j` from the branch).
- **STOPPED on a design question (for 03), item 4 (`renamed → open1`):** `newFileM`'s crash arm (`InvNew.lean`) is
  `⌜noFsync = false⌝ ∗ onFs (∃ j b h, … ∗ nameDirF path j b ∗ AU <{osNames j {b} 1 h ∗ fileHoldsMDurC i0 D}> … <{bkRecAt
  … ∗ osNames j {b} 1 h, COMM Qc}>) ∗ KB D D ∗ kbStepI KB IC ∗ savedPredOwn gic □ IC`: the payload `KB D D` is handed
  over **outside** the update, when the continuation builds `newFileM` (before `OpenBackend` runs). At `.renamed j` the
  payload is in the row (`KB B.γr1 (if Ds = Dn then Dl else Dn) Ds`, with `srvKBWF`'s exclusive counters
  `monoNatAuthOwn γm 1 _`, `γf 1 _`), and the row's crash law (`bkRenRow_crash`) reads it. Taking it out before the
  open's commit leaves a window where a crash finds the `.renamed` row without its payload. Also the row's payload is
  at `(if Ds = Dn then Dl else Dn, Ds)`, `newFileM` wants `(Ds, Ds)` (the counters' bounds are at the floor `B.Dn`, so
  `srvKBWF … Ds Ds` follows from the row's by `bkPayload`'s persistence and `□ bkImgAny Ds` twice; that part is fine).
  The (J1) tie for the claim itself works: the continuation gets `fileAtI … ½ is B.J Qr`, and the update's opening can
  join it with the row's `½` at `B.J`. Candidates: (P1) `newFileM`'s crash arm takes `KB D D` inside its update's `α`
  (`AU <{osNames … ∗ fileHoldsMDurC i0 D ∗ KB D D}>`): a change to `newFileM` and to the crash-mode `New`'s proof, which
  must then put the payload into its commit invariant at the commit (how it uses `KB D D` today not checked); (P2) the counters move out of the payload
  into the rows (the payload keeps only `bkPayload`, persistent), so `KB D D` is persistent-plus-nothing and can be
  copied out; changes `srvKBWF`, the crash law's reader (b57933be's `CrashImageKRFHolds`) and `.kept`'s rows; (P3) a
  crash law for `.renamed` that tolerates the payload's absence once the continuation has started (a sub-phase): more
  ghost state. (P1) looks least invasive. The same question meets `.kept`'s `settled → open0` (no crash-dir user of
  `newFileM` exists yet).
- **For worker-b57933be:** nothing in this session touches `CrashImageKRF*.lean`; the full build is green with it as is.
- **Then (after the decision):** item 4 (the `renamed → open1` update: open the rows at `.renamed j`, join `fileAtI`'s
  `½` with the row's at `B.J`, upgrade the promise to `durNamed is` with `syncDir`'s `osCommitLb (x+1)`, close at
  `.open1 j` with `bkRecAt`), then item 5 (`.kept`/`.recover` over `srvFilesLent`, with item 3's facts in the wiring).

**Earlier START HERE (2026-12-05, step 4 (A) session; branch `b4r-r4/2026-12-05`; decision etcd-grove-03 #50 7441459898).**
- **Done (ledger "(A): the snapshot file's identity as a one-shot agreement …"):** `SrvRowsB`'s `is`/`Ds` replaced by
  `γs`; `srvSnapPending γs` (whole `dghostVar` at `none : Option (Ino × Data)`) and `srvSnapShot γs is Ds` (discarded
  `some (is, Ds)`), with `srvSnapPending_alloc`, `srvSnap_shoot`, `srvSnapShot_agree`, `srvSnapPending_shot`
  (`InvCrashImage.lean`). The `.settled`/`.open0`/`.stopped` T arms hold `srvSnapPending B.γs` (no law reads it:
  `srvBkRow_settled`/`_open0`/`_stopped` unchanged); `.renamed j`'s T arm and `.open1 j`'s T and P arms read
  `∃ is Ds, srvSnapShot B.γs is Ds ∗ …`; `srvBkRow_renamed`/`_open1` return `∃ is Ds, srvSnapShot B.γs is Ds ∗ <row at is
  Ds> ∗ …`; `srvBkRow_renameStep(S)` take `srvSnapPending B.γs` and explicit `is Ds`, and give `srvSnapShot B.γs is Ds`.
- **Done (ledger "the take at the lent update's opening …"):** `osAUncPre` hands `notCrashed` back at the opening, so
  the commit branch has none and cannot run `cmtKc_take`: the lent update must take at the opening and, on an abort, put
  back. `cmtKc_take` now also returns `bStopped γ`; new `cmtKc_untake` (file and payload back, `token γt` out, no
  `notCrashed`) and `dbFileDurC_excl` (`InvNew.lean`).
- **For worker-b57933be (`CrashImageKRFHolds.lean`):** `bkRowK_next`'s `.renamed`/`.open1` cases and `bkRowK_next_ren`
  read `(is, Ds)` from the laws' existential; `srvBkRow_shared` is unaffected (the arms keep their conjunct counts). The
  rows' creator allocates `γs` (`srvSnapPending_alloc`). Tested (full build green with it, not committed):
  `bkRowK_next_ren` gains `(is : Ino) (Ds : Data)` after `(j : w64)`, and `B.is j B.Ds` becomes `is j Ds` in its
  `bkRenRow …` premise and its `bkRenRow_crash …` call; in `bkRowK_next`, `.renamed j`: `icases Hrow with ⟨%is, %Ds, -,
  Hrow, -, Hv⟩` and `bkRowK_next_ren L L' V' Q γ B B.γr1 j is Ds R' tt Dx hDx`; `.open1 j`: `icases Hrow with ⟨%is, %Ds,
  -, Hrow, Hv⟩` and `bkRowK_next_rec L L' V' Q hQ γ B B.γr1 is Ds R' tt Dx hDx`.
- **STOPPED on a design question (for 03): which directory the lent update's `db` claim is in.** `renStep`'s update
  receives `osNames j' (.only [bt]) l2 h'` with `j'` universally quantified (it is `nameAtFQ`'s existential inside code's
  `bPathQ γ dst c2`, which `os.Rename`'s proof unfolds), while the `.stopped` row holds `osNames B.J (.only [db]) ½ h`.
  To join the two halves (the AU's `α` needs `fracPlus l2 (some ½)` of one claim) the update must know `j' = B.J`, and
  nothing it receives says so (`osNames_agree` needs the same `j`; the update gets no path fact about `j'`; the rows'
  `srvSpineRow` is a durable spine, with no agreement law against `osPathS`). The same holds at `renamed → open1`
  (`newFileM`'s crash update over `db`'s claim). Candidates: (J1) name the destination directory: `bPathQ`/`nameAtFQ` gain
  the directory inode (`bPathQJ γ dst c2 J`, `bPathQ = ∃ J, bPathQJ … J`), `renStep`'s update gets `⌜j' = J⌝`;
  `os.Rename.spec`, `OpenSnapshotBackend.spec`, `rsbRecPreM` generalized in place (plain callers destructure); code
  instantiates `J := B.J`, known when the claim was split at `.open0`. (J2) The update receives a persistent path fact of
  `j'` from `os.Rename`'s proof, with a new file-extension law tying it to the rows' durable spine. (J3) a ghost tie
  minted at the `.open0` split between code's half and the rows' half. (J1) looks least invasive (no new
  file-extension law, the same shape as (a)).
- **Then (after the decision):** item 3 (`metaIdxOf B.Dn = c` from the caller's `View` at the old backend's data,
  `metaIdxOf Ds = j` by `metaIdxOf_encMeta`: both part of the `.recover` wiring, no standalone statement), item 4 (the
  lent `renStep` instance: at the opening, open `srvFilesLent` at `.stopped` (`notCrashed` in and out), `cmtKc_take` with
  code's `cmtInvKc γo`/`recClosed γo` and the row's `token B.γt`; abort: `cmtKc_untake`, close at `.stopped`; commit:
  `nameCrash_rename`, `srvBkRow_renameStepS` (shooting `γs`, retiring `B.γr`), close at `.renamed j`; `Qr is` the
  code-held witness at `.renamed j` with `srvSnapShot B.γs is Ds`), the `renamed → open1` step, then `.kept`/`.recover`.

**Earlier START HERE (2026-12-05, step 4 (a) session; branch `b4r-r4/2026-12-05`; decision etcd-grove-03 #50 7440876005).**
- **Done (ledger "(a): the moved file through `renStep`'s update …"):** `os.Rename.wp_proof` is a proof (not an axiom);
  no axiom mentions `renStep`, `os.Rename.spec`, `fileAtQ`, `fileAtI`, `OpenSnapshotBackend.spec`, `rsbRecPreM`
  (`DBFilePath`'s axiom is over `nameAtFQH`, untouched). `renStep src dst γ s1 s2 F Qr` (the update gets `F is`),
  `fileAtQ path q F`/`fileAtI path q i F` over a file predicate (`F` wraps its instances in `onFs`), `os.Rename.spec`
  generalized in place (pre `fileAtQ src c1 F ∗ … ∗ renStep … F Qr`, post `fileAtI dst c2 is Qr ∗ fileFreeQ ∗ renamed`),
  `renStep_plain … F : renStep … none none F F`. `OpenSnapshotBackend.spec`/`rsbRecPreM` pass the snapshot file settled
  (`F := fun i => onFs (bbolt.fileHoldsMDurS i D)`, from `snapHeld`'s `fileAtDurS` by `fileAtDurS_fileAtQ`); the
  continuation takes `fileAtI (backendPathOf …) c2 is Qr`. Plain callers unchanged (`fileAtI_durS_fileAt`). Item 2's
  pure part: `bkImg_fileHoldsMDurS_C`, `srvBkRow_renameStepS` (`KBStep.lean`: the rename's row step from the settled
  `fileHoldsMDurS B.is B.Ds`, upgraded with `B.Ds`'s image).
- **STOPPED on a design question (for 03): the snapshot file's identity in the rows.** `SrvRowsB`'s `is` and `Ds` are
  fixed when the slot's rows are formed (the restart's start, `srvKeepRF … B`), but the restart learns them only later:
  `Ds` at the directory's take (`snapDir_take` → `snapHeld p D R'`, sealed) and `is` at the rename (the update's `is`,
  from `os.Rename`; `snapHeld` hides the inode). So the lent update cannot show `is = B.is` (nor, without the take's
  data being tied to the rows, `D = B.Ds`), which `srvBkRow_renameStepS`'s `.renamed j` row needs. Candidates:
  (A) `SrvRowsB` gets a ghost name `γs` in place of `is`/`Ds`: a one-shot agreement set to `(is, Ds)` at the rename's
  commit (by the update), and `.renamed j`/`.open1 j` (T and P) read `∃ is Ds, □ agree γs (is, Ds) ∗ …`; the crash law's
  readers destructure it. (B) The phase carries them: `BkPh.renamed j is`, `.open1 j is` (an `Ino` encodes into
  `RowPh.enc`), `Ds` still needs (A) or a tie from the directory's keep. (C) The rows' creator picks `is`/`Ds` from the
  snapshot directory's keep (`snapDirKeep`'s file at the WAL's snapshot index), which needs `snapHeld` to expose the
  inode and the take to agree with it: a change to the sealed take. (A) looks least invasive; it changes `SrvRowsB`,
  `srvBkRowT/P`'s two phases, `srvBkRow_renamed/_open1`, `bkRenRow_crash`/`bkRowNext.law`'s readers and
  `CrashImageKRFHolds.lean`'s (b57933be).
- **Then (after the decision):** item 3 (`metaIdxOf B.Dn = c` from the caller's `View` at the old backend's data, and
  `metaIdxOf B.Ds = j` by `metaIdxOf_encMeta`), item 4 (the lent `renStep` instance: open `srvFilesLent` at `.stopped`
  inside the update's `osAUncPre`, join the row's `½` of `db`'s claim with code's lent `l2`, abort back at `.stopped`;
  commit: `nameCrash_rename`, `cmtKc_take` with the `recClosedM` witness, `srvBkRow_renameStepS`, close at `.renamed j`;
  `Qr is` the code-held witness at `.renamed j`), the `renamed → open1` step, then `.kept`/`.recover`.

**Earlier START HERE (2026-12-05, R2 session; branch `b4r-r4/2026-12-05`; decisions etcd-grove-03 #50 7440349588).**
- **Done (ledger "R2: the retired disjunct …"):** `srvLive γr`/`srvRetired γr` (`InvCrashImage.lean`, a `Bool`
  `dghostVar`: whole at `false` / discarded `true`; `srvLive_retired`, `srvLive_retire`, `srvLive_alloc`); `srvICF γ ρo γr D0 S
  := srvRetired γr ∨ □ bkImgAny S ∗ ⌜floor⌝`; `srvKBWF γ ρo γm γf γr D0 Dl Dn := (srvRetired γr ∨ bkPayload Dl Dn ∗ ⌜floors⌝)
  ∗ counters`; `srvKBWF_step` re-proved; `srvKBWF_notRetired` (replaces `srvKBWF_srvKBW`: `srvKBWF … ∗ srvLive γr ⊢ srvKBW …
  ∗ srvLive γr`), `srvKBWF_regen`, `srvICF_img`; `Timeless`: `mvccImage_timeless` (mvcc's API, a new instance),
  `bkImgAny_timeless`, `srvKBWF_timeless`. `SrvRowsB` gains `γr γr1` (old/snapshot backend generations); the rows' payload is a
  family `KB : GName → Data → Data → IProp`; `srvBkRowT`'s `.settled/.open0/.stopped` hold `srvLive B.γr ∗ srvLive B.γr1`,
  `.renamed/.open1` `srvLive B.γr1`; the `srvBkRow_*` laws return them. `srvBkRow_renameStep` (`KBStep.lean`): the stopped
  row's tokens, the take's file and payload (`cmtKc_take`), the snapshot file settled with `B.Ds`'s certificate, `db`'s
  renamed claim `⊢ |={E}=>` the `.renamed j` row and `srvRetired B.γr`. Why two generations: the rename retires the old
  backend, so the snapshot backend's payload (read at `.open1`'s crash) needs a live name of its own.
- **For worker-b57933be:** `CrashImageKRFHolds.lean` breaks further (new outputs of `srvBkRow_*`, `KB` a family,
  `srvKBWF_srvKBW` gone): the read at `:316` uses `srvKBWF_notRetired` with the row's `srvLive`; the next generation's
  `.settled` rows need `srvLive` of fresh `γr γr1` (`srvLive_alloc`).
- **Next, STOPPED on a design question (the settled snapshot file across `os.Rename`):** `os.Rename.spec` takes `fileAtQ src c1
  D` (`nameAtFQ ∗ bbolt.fileHoldsM i D`), and its proof (`Proof/os/Rename.lean`) only frames the file part (`Hf`); its one
  user is `OpenSnapshotBackend`. So the spec generalizes cheaply over the framed file predicate (`fileAtQF src c1 F`,
  `fileAtIF dst c2 is F`, `F := fileHoldsM · D` giving today's). But the `.renamed j` row needs the settled file
  `fileHoldsMDurC B.is B.Ds` (exclusive: `osMeta`/`osBytes` at `1`) *at the rename's commit*, and `renStep`'s update sees only
  the names' fractions. Candidates: (a) `renStep`'s update also receives `F is` and returns `F' is` (the spec frames `F` into
  the AU: code then gets back whatever the update leaves, e.g. `emp`, and the crash-mode open of the snapshot backend borrows
  the file from the row at `renamed → open1`); (b) code hands the file into the `renStep` closure before the call (the
  closure must then identify the captured inode with the `is` it is given: it holds no fraction of `src`'s claim, `s1 = none`,
  so it cannot); (c) the row takes the snapshot file before the rename (a `.stopped` field), crash-read by dropping it. (a)
  looks right; for 03.
- Then: `metaIdxOf B.Dn = c` from the caller's `View` (`RecoverSnapshotBackend.spec`'s `View m ∗ ⌜m.1 = c⌝`, the caller's
  choice: pick the old backend's meta view at `B.Dn`), `metaIdxOf B.Ds = j` (`metaIdxOf_encMeta`), the `renamed → open1` step,
  the lent `renStep` instance, then `.kept`/`.recover` over `srvFilesLent`.

**Earlier START HERE (point 3; branch `b4r-r4/2026-12-05`; Q4 signed off, #50 7436969112: `bootOkRK` may
be built on).** Do not edit `dist/crash/CrashImageKRF.lean` (worker-b57933be assembles `srvKeepRF_crash_law_holds` on
`b4r-item5/2026-12-05`); keep `srvBkRowT/P .settled` and the WAL arms stable. **Landing condition (03, #50
7436436528): the `.recover` rows' `False`/`True` placeholders (`.stopped`, `.renamed j`, `.open1 j`) must be filled
before B4-R goes to the land queue.**
1. **(F) through the storage specs: the backend path's side DONE (2026-12-05, ledger "(F) through the snapshot
   backend's storage specs"); the snapshot file's side STOPPED for 03.** `OpenSnapshotBackend.spec`/`rsbRecPreM`/
   `RecoverSnapshotBackend.spec` take `c2 s2` (`fracRest c2 s2`, `bPathQ γo … c2`, `renStep … none s2`, `fileAtI … c2`);
   plain at `1 none`. The `<j>.snap.db` claim cannot be at `c1 < 1`: `DBFilePath`'s axiom takes `fileAt` whole, so
   `s1 = none` and the rename's update can give the row no share of the source. Candidates (A) `DBFilePath` over
   `fileAtQ` (axiom change), (B) the update keeps part of the lent source claim, (C) the renamed row holds only `db`'s
   claim with a per-name old-or-new promise: in the ledger entry. `snapHeld` unchanged.
2. **Done, db side and both claims' fractions (2026-12-05):** `bkNameFQ R J i0 r` (`bkNameFQ_one`: `bkNameF`),
   `bkOpenRow`'s name `∃ r, bkNameFQ R J i0 r`, `bkRenNameF`'s claims at `∃ r r'`, `bkOpenRow_crash`/`bkRenRow_crash`
   return them at `∃ dq`, `bkRowNext.law`'s post `∃ N dq h`. If 03 picks (C), `bkRenNameF` changes again.
   Full VM build at `53e2fb1116` exit 0 (73919 jobs); fresh reach scan (10189 roots): no axiom mentions the changed
   definitions (ledger).
3. **The `.recover` rows.** A′ blocked, option C decided (#50 7438107634): `bkRenNameF` holds `db`'s claim only, at
   some `r`, with `nameCrash h J db (durOldNew i0 is)` (minted by `nameCrash_rename`); `CrashLeaves2`/`nameCrash2` and
   their lemmas removed; code keeps `c1 = 1`, `s1 = none`. **Done:** `.open0` at `bkNameHQ … srvRowShare` (`½`),
   `.stopped` = `.open0`'s row (the old file and payload stay in the record's commit invariant after the crash-mode
   `Close`; `srvBkRow_stopped` gives `bkOpenRow`). **Blocked (for 03, ledger "the `.recover` rows … PROPOSED"):**
   `.renamed j`/`.open1 j` need the old backend's payload (its exclusive counters) out of `cmtInvKc`'s stopped side,
   which nothing allows without `crashed`; proposed a taken side and `bkRecAt_take` (backend package) with a closed
   witness from `Close`'s crash-mode post.
   **Take side OK'd (#50 7438323290), then STOPPED again (2026-12-05, ledger "the take side and the snapshot file's
   settled form: two gaps"):** (gap 1) a closed witness from `Close` is about the code's backend `γo`, and nothing ties
   `γo` to the backend `bkRecAt`'s existential `recInv` forwards to, nor refutes `recInv`'s first arm: candidates (T1)
   the mode reaches `Close`'s caller and the take is over `cmtInvKc γ` itself, (T2) the link minted at the handoff;
   (gap 2, check (b)) the snapshot directory keeps `fileHoldsMDur` (not the settled `C` form) and `snapDir_take` drops
   even that. Check (a): `Dl Dn` are binders (pinned only by `srvKBWF … B.Dn`'s floor). Merged `b4r-item5` (`19a6539085`,
   clean). Nothing of the take applied.
   **Gap 2, option (i) checked (read-only, 2026-12-05, for coordinator-E after #50 7438514244).** The entailment
   `fileHoldsMDur i D ⊢ fileHoldsMDurC i D` is **false**. `C` adds three facts: `m.cut = none`, `m.xs = some l` with
   every size in `l` equal to the length, and `0 < length`. These are ghost bookkeeping in `OsMeta`
   (`GooseLang/Ext/Fs/Ghost.lean`), and `fileHoldsMDur` allows `xs = none` (a `pwrite` past the size) or `cut = some c`
   (after `wp_osFsyncB`). No ghost update resets them; only an operation does.
   No extension-semantics change is needed: the current `Impl`/`Specs` already decide them for an fsync'd file.
   `wp_osFsync` (the sync with the bytes, `Specs.lean:843`) gives `m.synced` (`lo = hi = size`, `xs := some [size]`)
   and leaves `cut` alone; `cut` becomes `some c` only through `wp_osFsyncB`. `SaveDBFrom` creates the temporary
   file (so `cut = none`), writes it and syncs it with its bytes, and the `os.Link` and the directory sync touch
   names, not the file's meta. So the file it saves is in the settled form, but no law gets that out of `fileHoldsMDur`.
   **Proposal instead of a law:** carry the `C` form where the file is kept.
   - `snapFileAt`'s saved arm over `fileAtCrashF` with `fileHoldsMDurC` in place of `fileHoldsMDur`. That is a variant
     or parameter of `fileAtCrashF` in `storage/backend/FileDur.lean`; `fileAtPend` can stay `MDur` or also become `C`.
   - Since `snap.Snapshotter.SaveDBFrom.wp_proof` is an axiom whose ghost steps build `snapDirBody`, this strengthens
     what that axiom asserts. It needs an axiom review, but it is justified by the `Impl` facts above.
   - Re-prove `snapDir_crash_law_holds` (a crash gives `S`: `backend.fileHoldsMDurS_crash`, (iii′)), `ReleaseSnapDBs`'s side and
     `snapDir_take(Q)`.
   - A durable take: `snapDir_take` returning a sealed `snapHeldDur p D R'` (`fileAtCrashF … durNamed` with `C`, plus
     `R'`, with `snapHeldDur ⊢ snapHeld`). It goes in `storage/SnapHeld.lean` beside `snapHeld`.
   - `0 < length` should follow from `boltImage` (the meta pages); not checked.
   (Option (ii), `Open.specC` taking `fileHoldsMDur`, would change bbolt's crash-mode `Open`, which needs `cut = none`
   for its crash invariant.)
   **T1 DONE (2026-12-05, gap 1, decided by etcd-grove-03 #50 7438529639; ledger "T1: the record token as a `Bool`…").**
   - The open's post needed no change: `newOutM`/`openOutM … (.crash …)` already give `cmtInvKc γ … i0 KB IC gic γt` at
     the caller's mode. `bootOkRK` unchanged (no crash-tag instance yet).
   - Record token: `recTokD γ dq b` (a `Bool` `dghostVar` at the tag's `gk`); `recTokF` (whole, running arm), `recTok` (the
     stop's half: one stays beside the record, `stopOutM` hands out the other), `recClosed` (discarded `true`, persistent),
     `recTok_close` (`Close`'s commit), exclusions `recTok_recTokF`, `recTok_recClosed`, `recTokF_recClosed`.
   - `cmtBodyK … γt` (new parameter): stopped side `keep ∗ recTok ∨ recClosed ∗ (file ∗ KB ∨ token γt)`, the last the
     taken arm. `cmtKc_take` (`InvNew.lean`, beside `bkRecAt_crash`): `cmtInvKc … γt ∗ recClosed γ ∗ token γt ∗
     notCrashed ={E}=∗ notCrashed ∗ ∃ Dl Dn, dbFileDurC i0 Dn ∗ KB Dl Dn` (needs `KB` timeless, `↑cmtN ⊆ E`).
   - `bClosedM` over `BNames`, crash arm `boltIno ∗ recClosed γ` (so `Close`'s crash post carries the witness);
     `recClosedM`, `bClosedM_recClosedM`; `rsbRecPreM`'s update is `recClosedM γo t -∗ renStep …`, and
     `RecoverSnapshotBackend` passes it (`dbCloseOk` is `True`, so `Close` always gives it).
   **The rows (`.renamed j`/`.open1 j`): NOT started, design question.** To use `cmtKc_take` the row needs the old
   backend's `cmtInvKc B.γb …` (a `SrvRowsB` field `γb`, in `.open0`/`.stopped`'s persistent part beside `bkRecAt`). Open
   for 03: `.renamed j`'s payload over both images. The take gives `KB Dl Dn` at unknown `Dl Dn` (check (a)). `kbStepI`
   with the certificate `IC Ds` (`srvICF … B.Dn Ds`: `□ bkImgAny Ds ∗ ⌜metaIdxOf B.Dn ≤ metaIdxOf Ds⌝`: where from? the
   snapshot's `srvImageM … j Ds` and the index order) gives `KB (if Ds = Dn then Dl else Dn) Ds`. `bkRenRow`, though,
   wants `fileHoldsMDurC i0 D ∗ KB D Ds` with one `D`, which this matches only when `Ds ≠ Dn`. So either `bkRenRow` takes
   the `if` form (and `bkRowNext.law`'s renamed case reads it), or `.renamed j` keeps the two payloads apart.
   T1 build: full VM build after merging `b4r-item5` (`662f3a9def`), 73921 jobs, exit 0. Reach scan in the T1 ledger
   entry: no axiom statement strengthens.
   **Durable take: PROPOSED (ledger "the durable take: `snapHeld` keeps `fileAtDur`").** Its contract-level before/after
   goes to 03 first. Gap 2's (ii)/(iii) is still pending with 03.
   **Gap 2: (iii) chosen (03 #50 7438921548, Frans's approval; coordinator-E 7438553197: OK in principle, non-author
   `axiom` review, the post must not claim `0 < length` unless it follows). Check 1 DONE (2026-12-05, read-only):
   `0 < length` does NOT follow from `boltImage`, so (iii) as drafted would be false. STOPPED, reported.**
   - `boltImage bs D` (`Spec/go_etcd_io/bbolt/Api.lean`) is `fileOK bs bs.length D`, whose first arm is
     `size = 0 ∧ D = ∅`: `boltImage [] ∅` holds. `SaveDBFrom`'s pre (`∀ t, Φ (r0 ++ t) → boltImage t D`, `□ img id D`,
     `img` universally quantified) admits `D = ∅` and an empty stream, and Go (`db.go`: `CreateTemp`, `io.Copy` of 0
     bytes, `Fsync`, `Link`) then saves an empty file and succeeds. A post claiming `0 < length` is refuted there.
   - It does follow from `boltImage bs D ∧ D ≠ ∅` (the second arm's `fileImage bs C ∧ C.metaOk`, and
     `fileImage_nil_not`), and every server image is non-empty: `bkImgAny_not_fresh` (`dist/crash/BackendImage.lean`,
     the `members` bucket); `srvImage`'s `imageRestAt` the same way.
   - `fileHoldsMDur_crashC`, which the notes cite, does not exist: the snapshot directory's crash law gives
     `fileHoldsMDur` (`backend.fileHoldsMDur_crash`, new meta `initMeta f`: `cut = none`, `xs = some [size]`, so a
     settled form without positivity is what a crash gives too).
   - **Proposal (iii′):** split `fileHoldsMDurC`. A new `fileHoldsMDurS i D` (bbolt `ApiCrash.lean`): `C` without
     `0 < length` (`cut = none`, crash sizes known). Laws `fileHoldsMDurC ⊢ fileHoldsMDurS`, and
     `fileHoldsMDurS i D ∗ ⌜D ≠ ∅⌝ ⊢ fileHoldsMDurC i D` (from a new pure bbolt law `boltImage_pos : boltImage bs D →
     D ≠ ∅ → 0 < bs.length`, proved in `Api.lean` by `fileImage_nil_not`). `SaveDBFrom`'s strengthened post, through
     `snapFileAt`'s saved arm, claims `fileHoldsMDurS` only. `snapHeldDur p D R'` carries `S`, and the consumer (the
     `.renamed j` row, `bkRenRow`) upgrades to `C` with `D ≠ ∅` from its certificate (`IC Ds`'s `bkImgAny Ds`, or the
     take's `□ img i D`). `Open.specC` is unchanged.
   **03's rulings #50 7439004809 (T1 OK'd; durable take OK'd in place; one predicate if possible; one trusted diff with
   `bootstrap.wp_proofRestart`) checked, read-only, 2026-12-05: STOPPED again, two findings.**
   - **`snapHeld` cannot be generalized in place.** Its one opener, `OpenSnapshotBackend`'s proof, passes the file to
     `DBFilePath`'s axiom, which takes `backend.fileAt` whole and gives `fileAt` back (`Snapshotter__DBFilePath.lean`),
     and then to `os.Rename`'s, which takes `fileAtQ` (`Spec/os/Rename.lean`). Every durable/settled fact (the
     `nameCrash`, `osMeta`'s `cut`/`xs`) is gone after `DBFilePath`. So its error branch (`¬ dirReadOk ss`) cannot
     re-seal a durable `snapHeld` (`iunfold snapHeld; iframe Hf HR'`, `OpenSnapshotBackend.lean:166`), and the error
     posts that hand `snapHeld` back (`OpenSnapshotBackend.spec`, `RecoverSnapshotBackend.spec:180`,
     `bootstrapBackend.spec:171`, `bootstrapRestartBranch`'s `:182/:192`) break with it. Two predicates are forced:
     `snapHeld` stays `fileAt`, `snapHeldDur ⊢ snapHeld` (or those error posts give a weaker token back).
   - **The same loss on the success path:** the settled form the durable take would deliver does not survive
     `DBFilePath` either, so it cannot reach the `.renamed j` row through code. The row needs the new file's `C` form
     some other way (an axiom change to `DBFilePath`, outside this brief, or a design where code never holds the
     snapshot file as plain `fileAt`). Design question for 03 before any trusted diff.
   - **`bootstrap.wp_proofRestart` names `snapHeld` in one place only:** the pre of `bootstrapRestartContract`'s
     `.snap.db` recovery conjunct (`InvRestart.lean:1147`). Its error post is `⌜err ≠ nil⌝` and its success post
     returns `R'`, not the file. So a stronger `snapHeld` there only strengthens a pre (the axiom claims less). The
     T1 report's "a `.recover` error post that claims more" was wrong; that post is in the proved
     `bootstrap.specRestartRecoverAt` (`bootstrapRestartBranch.lean`), not in the axiom.
   - **Item 3 (for later):** `RecoverSnapshotBackend.spec`'s rename branch gives `uint.Z c < uint.Z md.Index'` (`c` the
     old backend's stored index read through `View`, or `0` without `beExist`), not `metaIdxOf B.Dn ≤ metaIdxOf Ds`.
     The caller must add `metaIdxOf B.Dn = c` (the row's tie from the meta view to the data) and `metaIdxOf Ds = j`
     (the image certificate's `imageRestAt`).
   **APPLIED (2026-12-05): (α), (iii′) and the durable take, as one trusted diff** (approvals #50 7439045295,
   7439080696, 7439081520, 7439004809; ledger "the trusted diff (α)+(iii′) and the durable take"; exact texts in the
   section "Trusted diff (α)+(iii′)" below). `DBFilePath`'s spec over `backend.nameAtFQH … q j b h i` (the name's
   claim, its identity as binders: see that section's one deviation from the approved `nameAtFQ … q i`);
   `snapFileAt`'s saved arm at `backend.fileAtDurS` (`fileAtCrashFS`, `bbolt.fileHoldsMDurS`), `SaveDBFrom`'s
   interim docstring; `snapHeld := fileAtDurS p D ∗ R'` in place, `snapHeld_intro`, `snapRowB2`'s file arm (no
   producer); new laws `fileHoldsMDurC_S`, `fileHoldsMDurS_C` (`boltImage_pos`), `fileHoldsMDurS_dur`,
   `fileHoldsMDurS_crash`, `fileAtCrashFS_split/_join/_F`, `fileAtDurS_name`. Re-proved: `OpenSnapshotBackend` (the
   name lent to `DBFilePath`, the durable file re-sealed on the error branch), `snapDir_takeQ`, the snapshot
   directory's crash law (`step_file` gives a kept file settled). Nothing else broke. **Not yet:** the success path
   still drops the durable form at `os.Rename` (whose spec takes `fileAtQ`); carrying `S`/`C` to `.renamed j` is
   step 4's lent rename. **Before landing:** one non-author `axiom` review of the three axioms by name.
   **Session of 2026-12-05 (later), state at the end (branch head, see the ledger's three newest entries):**
   - **Trusted-diff additions** (pending arm at `S`, `4d74d0630e`; `SaveDBFrom` docstring and the defrag note,
     `f63a748768`): split off and landed by another session (coordinator-E #50 7439865782). Do not edit `snapFileAt`,
     `SnapHeld.lean`, `DBFilePath`, `SaveDBFrom` here.
   - **`.renamed j`/`.open1 j` DONE** (ledger "the `.recover` rows' last two phases"): `SrvRowsB` gains `is Ds γt1`;
     `bkRenRow` in the `if` form with `∃ Dl Dn` (no `D` parameter); `srvBkRowT B KT KB` (new payload parameter, so
     `srvRowsT id B KT KB o`); `srvBkRow_renamed` (→ `bkRenRow … ∗ £ 2`), `srvBkRow_open1` (→ `bkOpenRow` at `B.is B.Ds`);
     `bkRenRow_crash` and `bkRowNext.law`'s renamed case re-proved. **Breaks `CrashImageKRFHolds.lean`**
     (worker-b57933be's): its `False` refutations of the two phases and the new parameter.
   - **`γb`: not added** (design question): `SrvRowsB` is fixed before the old backend's names exist. Proposed: the
     `stopped → renamed j` step uses code's own `cmtInvKc γo` (`openOutM … bm`) with `Close`'s `recClosed γo` and the
     row's `token B.γt` (`cmtKc_take`); the row needs no `cmtInvKc`.
   - **Decision (4): path check done, the witness STOPPED** (ledger "decision (4) …"): every non-image commit comes after
     a durable rename (the pin's `syncDir`), but no witness "from the rename's log entry" is refutable against the rows'
     `nameCrash … (durNamed i0)` without a file-extension law (R1) or a ghost mint at the rename (R2). For 03.
   - **Open for step 4:** `metaIdxOf B.Dn = c` (the caller's `View` at the old backend's data); `srvKBWF`'s timelessness
     (`srvRowsT_timeless`'s new hypothesis, and `BMode.crash`'s `hKBt`); the settled snapshot file through `os.Rename`.
4. Then step 4's crash instances: `renStep`'s lent instance (accessor opens `srvFilesLent`, adds the row's share,
   steps `stopped → renamed j`, mints with `nameCrash2_rename`), `recoverSnapshot`/`bootstrapBackend` passing `bm`/`Qr`/the
   fractions (`bootOkRK`'s tag), the certificate law as an explicit hypothesis (#50 7436498119).
Scan collection used for Q4 (not committed): `roots .`, `axioms ^$`, `nomention <names>`. Q1/Q2's reach scan (fresh, every
root, on the VM after the full build): `nomention BkPh RowPh CrashLeaves2 nameCrash2 bkRenNameF bkRenRow srvBkRowT
srvBkRowP`: no axiom mentions any of them.

## Point 4: the payload's step law (2026-12-05; `KBStep.lean` in `dist/crash/`, VM build exit 0)

- **v2's `IC0 := ⌜S = D⌝` does not give `kbStepI`.** `kbStepI KB IC` quantifies over every `Dl Dn`. At `Dn ≠ D` the
  step must make `srvKBW Dn D` from `srvKBW Dl Dn`, and that needs `□ bkImgAny D` and `c ≤ metaIdxOf D + 1`, which
  `KB Dl Dn` does not give. No `IC` of the committed data alone works for `srvKBW`: its counter bounds are relative to
  `Dl`/`Dn`.
- **Proved:** the payload pinned at a floor `D0`:
  - `srvKBWF γ ρo γm γf D0 Dl Dn` holds `srvKBW`'s contents, with the counters bounded by `D0`'s meta index, and
    `metaIdxOf D0 ≤` the index of `Dl` and of `Dn`;
  - its certificate is `srvICF γ ρo D0 S := □ bkImgAny γ ρo S ∗ ⌜metaIdxOf D0 ≤ metaIdxOf S⌝`;
  - `srvKBWF_step : ⊢ kbStepI (srvKBWF … D0) (srvICF … D0)`;
  - `srvKBWF_srvKBW`: it gives `srvKBW` (what the crash lemma reads);
  - `srvKBWF_open`: `srvKBW D0 D0` gives it at the opening data.
- **One payload, three backends.** The old backend, the new one and `.kept`'s are its instances, at their opening data.
  The review's "`.kept`'s IC for the old backend" is `srvICF` at the old `D`. No `metaIs_writes_id` and no `W0` are needed.
- **For 03:** `srvKeepRF`'s open row passes `srvKBW γ ρo γm γf` as `bkOpenRow`'s `KB`. With this law it passes
  `srvKBWF … Dn` instead (the closed row's `srvKBW Dn Dn` converts by `srvKBWF_open`). That is part of point 1's
  `srvKeepRF` before/after.
- **Open: the certificate law** `kbIcLaw γ P W Pk (srvICF … D0)`, i.e. `obsIn`/`obsInW` at `S` give an image at an index
  at least `D0`'s. It needs `W`'s instance for the bootstrap backend (the meta writes of `CreateMetaBucket`/`UnsafeSave`
  keep the image; R1-c1) and the index's monotonicity.
- **The certificate law is blocked (2026-12-05, stopped for a decision; ledger "the certificate law needs an image row
  in the batch lock").** `kbIcLaw` is an update-free wand (K-17), so the image of `S` must come from `obsIn`/`obsInW`'s
  resources, and they carry none: `mvccW` (sealed `lateW`) gives no `mvccImage`, `metaTMR` only `metaIs` of a data
  agreeing on the hook keys, and nothing gives the raft-side rows (`srvRLogLb A`, `confAt`, `confRowW`) or the floor
  `metaIdxOf D0 ≤ metaIdxOf S`. R1-c1 covers the boot window only; the commit invariant keeps the law through every
  apply's `Unlock`, so this is d6's riskiest step (the image row of `batchLockInv` at every unlock) plus mvcc's
  `mvccImage_commit.law`. Proposal (three shared statements) in the ledger entry; nothing applied.

## Point 1: the rows lent over outer binders (2026-12-05; OK'd by etcd-grove-03, #50 7436436528)

Merged `b4r-split` at `a86a66f5fb` first (clean). Ledger entry 2026-12-05 "the restart's rows lent from the keep slot".
- **Why outer binders.** `srvFilesLent_keep` needs `srvArmLends` for *fixed* `RowsT RowsP`; `srvKeepRF` bound the rows'
  binders existentially, so no fixed family could match. They are now one record `SrvRowsB` (`ρo γm γf Dn σ Hs a J i0
  cid iw γt`), a parameter of `srvKeepRF` with the rows' phase name `γp` (and so of `srvKeepAt` when 03 wires it, as `Sr`
  and `kr` are). A ghost variable cannot carry them instead: `WalA` is not countable.
- **`γt` outer.** `bkOpenRow` binds the crashed side's token name existentially, shared by the token (timeless) and
  `bkRecAt` (an invariant): the split `RowsT ∗ □ RowsP` would lose the link. So `γt` is an outer binder and `token γt`
  sits in the backend row from `.settled` on; the crash-mode open's mode names `γt := B.γt`.
- **Rows** (`InvCrashImage.lean`, `srvRowsT`/`srvRowsP`, generic in the payload `KT KP KB` so the contract can name
  them later): see the ledger entry. `.recover`'s backend phases are `False`/`True` until point 3.
- `RowPh`/`WalPh`/`BkPh` moved to `InvCrashImage.lean`; `RowPh.slotPh` (the `phOf`) and `srvArmLends_congr` in
  `SrvFilesLent.lean`; `srvKBWF` and its two conversions moved from `KBStep.lean` to `CrashImageK.lean`.
- New laws: `fileHoldsMDurC_timeless` (bbolt `ApiCrash.lean`), `walFilesK_crash`, `walFilesK_RT`, `srvWalRow_files`,
  `srvBkRow_settled`, `srvBkRow_open0`, `srvKBW_split`, `srvKeepRF_lends`, `wal.restartOkL` + `wal.restartOkL_bundle`.
- **Statement changes outside my files:** `srvKeepRF_crash.law` (`CrashImageKRF.lean`) gains `(γp : GName) (B : SrvRowsB GF)`.
- **For the crash law:** `bkRowNext.law` is stated over `srvKBW` as the open row's payload; the open row now carries
  `srvKBWF … Dn`, so its `.opened` case goes through `bkOpenRow_crash` (generic in `KB`) and `srvKBWF_srvKBW`.

## Trusted diff (α)+(iii′) (2026-12-05; for the non-author `axiom` review and Upamanyu's sign-off)

Approvals: (iii′) coordinator-E #50 7439045295, Frans via etcd-grove-03 7439081520; (α) coordinator-E 7439080696, Frans
via etcd-grove-03 7439081520; the durable take etcd-grove-03 7439004809. Ledger: 2026-12-05 "the trusted diff
(α)+(iii′) and the durable take". Three axioms change meaning; no axiom is added or removed, no name changes.

### 1. `snap.Snapshotter.DBFilePath.wp_proof` (α): its statement text

Before:
```lean
abbrev snap.Snapshotter.DBFilePath.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64) (D : backend.Data),
  {{ isSnapshotter (GF := GF) ss sd ∗ backend.fileAt (snapDBPath sd id) D }}
    (App (Val (ss @!! go.GoType.PointerType … @!! go!"DBFilePath")) (Val #id))
  {{ (p : GoString) (err : GoInterface), RET (PairV #p #err);
      backend.fileAt (snapDBPath sd id) D ∗
      (⌜err = GoInterface.nil ∧ p = snapDBPath sd id⌝ ∨
        (⌜err ≠ GoInterface.nil ∧ ¬ dirReadOk ss⌝ ∗ fmtErrorOk err)) }}
```
After:
```lean
abbrev snap.Snapshotter.DBFilePath.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64) (q : Qp) (j : Fs.Ino) (b : GoString) (h : Fs.NamesH) (i : Fs.Ino),
  {{ isSnapshotter (GF := GF) ss sd ∗ backend.onFs (backend.nameAtFQH (snapDBPath sd id) q j b h i) }}
    (App (Val (ss @!! go.GoType.PointerType … @!! go!"DBFilePath")) (Val #id))
  {{ (p : GoString) (err : GoInterface), RET (PairV #p #err);
      backend.onFs (backend.nameAtFQH (snapDBPath sd id) q j b h i) ∗
      (⌜err = GoInterface.nil ∧ p = snapDBPath sd id⌝ ∨
        (⌜err ≠ GoInterface.nil ∧ ¬ dirReadOk ss⌝ ∗ fmtErrorOk err)) }}
```
with the new definition (`backend/FileDur.lean`):
```lean
def nameAtFQH (path : GoString) (q : Qp) (j : Ino) (b : GoString) (h : NamesH) (i : Ino) : IProp GF :=
  iprop(∃ (R : Roots) (d : GoString) (dq : DFrac) (qc : Qp),
    ⌜path = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i) ∧ PathFits path⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j (.only [b]) (DFrac.own q) h)
```
(`fileAt p D` was `onFs (∃ i, nameAtF p i ∗ bbolt.fileHoldsM i D)`, `nameAtF p i` the same body as `nameAtFQH` at
`q = 1` with `j b h` existential too.)
- **One difference from the approved wording.** The approval says `nameAtFQ (snapDBPath sd id) q i`. That predicate
  binds the claim's directory `j`, name `b` and history `h` existentially, so the post would not say the history is
  the one the caller lent, and the caller's crash promise `nameCrash h j b (durNamed i)` (the durable take) is about
  that `h`: the error branch could not re-seal `snapHeld`. (Getting `j' = j` back from two `osPathS` of one path
  needs a lemma the file extension does not have.) So the binders are `q j b h i` (`nameAtFQH`): the same claim,
  framed through unchanged. It claims what `nameAtFQ` would plus "the claim comes back at the history it went in
  at", which reads cannot change (`DBFilePath` logs nothing). For the reviewer to check.
- **The ground (docstring):** `ReadDir(s.dir)` (`os.Open` of the directory, `Readdirnames(-1)`, `sort.Strings`,
  `Close`) and `Exist(fn)` (`os.Stat`): the file is never opened, read or written, so its content and `OsMeta` are
  framed (a durable or settled file keeps its crash facts across the call).

### 2. `snap.Snapshotter.SaveDBFrom.wp_proof` (iii′): its unfolding through `snapFileAt`

Statement text unchanged. It reaches the change through its pre `snapDirInvH sd γd img Rm` (`∃ γk γl γh, inv snapDirN
(snapDirInvK sd γd γk γl γh img Rm) ∗ snapDirOpen γl`), `snapDirInvK` (`… ∗ (snapDirBody sd γd img Rm ∨ crashed ∗ token
γk)`), `snapDirBody` (`∃ M E F, … ∗ ([∗map] i ↦ D ∈ M, snapFileAt sd E i D ∗ □ img i D) ∗ …`), whose ghost steps the
axiom makes (at the directory's sync the index joins `E`, its file in the saved arm). Before:
```lean
def snapFileAt (sd : GoString) (E : GMap w64 Unit) (i : w64) (D : backend.Data) : IProp GF :=
  iprop((⌜E.lookup i ≠ none⌝ ∗ backend.fileAtDur (snap.snapDBPath sd i) D) ∨
    (⌜E.lookup i = none⌝ ∗ backend.fileAtPend (snap.snapDBPath sd i) D))
-- fileAtDur p D = onFs (fileAtCrashF p D durNamed), fileAtCrashF = ∃ R d b dq j qc h i, … ∗
--   osNames j (.only [b]) (DFrac.own 1) h ∗ nameCrash h j b (P i) ∗ fileHoldsMDur i D
def fileHoldsMDur (i : Ino) (D : Data) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List w8), osMeta i (DFrac.own 1) m ∗ osBytes i 0 (DFrac.own 1) (bs.map durB) ∗
    ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧ bbolt.boltImage bs D ∧
      bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt bs)
```
After:
```lean
def snapFileAt (sd : GoString) (E : GMap w64 Unit) (i : w64) (D : backend.Data) : IProp GF :=
  iprop((⌜E.lookup i ≠ none⌝ ∗ backend.fileAtDurS (snap.snapDBPath sd i) D) ∨
    (⌜E.lookup i = none⌝ ∗ backend.fileAtPend (snap.snapDBPath sd i) D))
-- fileAtDurS p D = onFs (fileAtCrashFS p D durNamed), fileAtCrashFS = fileAtCrashF with fileHoldsMDurS i D
def fileHoldsMDurS (i : Ino) (D : Data) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List w8), osMeta i (DFrac.own 1) m ∗ osBytes i 0 (DFrac.own 1) (bs.map durB) ∗
    ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧
      m.cut = none ∧ (∃ l, m.xs = some l ∧ ∀ x ∈ l, x = bs.length) ∧ bbolt.boltImage bs D ∧
      bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt bs)
```
- So the axiom now also asserts `m.cut = none` and the crash sizes known of every file it puts in the saved arm; it
  does not assert `0 < length` (`fileHoldsMDurC`'s extra fact; `boltImage [] ∅` holds and an empty stream saves an
  empty file). Interim docstring added: why true of Go (`os.CreateTemp` starts `cut = none`; `fileutil.Fsync`, the
  extension's `wp_osFsync`, sets `xs := some [size]` and leaves `cut`; only `wp_osFsyncB` sets a cut, never called;
  `os.Link` and the directory sync touch names), and the follow-up below.
- **For the review: the kept-file path.** At a kept file (`os.Link` gives `ErrExist`) the axiom's sync step moves a
  file that may be in the pending arm (`fileAtPend`, `fileHoldsMDur` only) to the saved arm, so it asserts the
  settled facts of a file it did not write. True of Go: every pending file is one a save linked (synced with its bytes
  first) or one a crash left (`initMeta`: no cut, the crash sizes the size), and nothing writes or `FsyncB`s these
  files. Not derivable inside the logic, since the pending arm does not carry them. Putting the pending arm at `S`
  too would make the step derivable (`SaveDBFrom` would then claim `S` at its link, where it already holds; the crash
  law gives it, `fileHoldsMDurS_crash`); not done, outside the approved diff.
- **Other axioms reaching `snapFileAt`** (they take or give `snapDirInvH`/`snapDirPre`): see the reach list below.
- **Follow-up (recorded here, per coordinator-E 7439045295):** prove `SaveDBFrom` from `snap/db.go`'s body over the
  file extension (`os.CreateTemp`, `io.Copy`, `Fsync`, `Link`, the directory sync), retiring this interim claim.

**Addendum (2026-12-05, coordinator-E #50 7439731848): the pending arm settled too.** `fileAtPend` (the pending arm of
`snapFileAt`), before:
```lean
def fileAtPend (path : GoString) (D : Data) : IProp GF := onFs (fileAtCrashF path D pendNamed)
```
after:
```lean
def fileAtPend (path : GoString) (D : Data) : IProp GF := onFs (fileAtCrashFS path D pendNamed)
```
So the kept-file path's step (pending → saved) keeps the settled facts, and `SaveDBFrom` claims them at its link
instead. Re-proved: `fileAtPend_fileAt`, the crash law's `fileOldF`/`step_index` (new `fileAtCrashFS_mono`). The
"For the review: the kept-file path" item above is resolved by this. The non-author review passed (coordinator-E, #50,
2026-12-05) and recommended this form (true in all three crash cases); its wording fix to `SaveDBFrom`'s docstring
(a body uses `wp_osFsync`, the spec of Go's `Sync` holding the bytes, not the alternative `wp_osFsyncB`) is applied.
**Recorded for later (the review):** the backend's defragmentation creates `db.tmp.*` in `member/snap` and renames it
to `db` (`storage/backend/backend.go:519,591`, the review's citation), i.e. under the snapshot invariant's
`snapDirOwn` claim (every name but `db` and the canonical ones). `Defragment` is not served today; if `Serve_dist`
ever serves it, its steps must be accounted on that claim.

### 3. `bootstrap.wp_proofRestart`: its `snapHeld`

Statement text unchanged. `snapHeld` occurs once, in the pre of `bootstrapRestartContract`'s `.snap.db` recovery
conjunct (`InvRestart.lean`, `storage.snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Ds R'`); its error
post is `⌜err ≠ nil⌝`, its success post returns `R'`. Before:
```lean
@[no_expose] def snapHeld (p : GoString) (D : backend.Data) (R' : IProp GF) : IProp GF :=
  iprop(backend.fileAt p D ∗ R')
```
After:
```lean
@[no_expose] def snapHeld (p : GoString) (D : backend.Data) (R' : IProp GF) : IProp GF :=
  iprop(backend.fileAtDurS p D ∗ R')
```
A stronger pre: the axiom claims less. (The `.recover` error post that hands `snapHeld` back is the proved
`bootstrap.specRestartRecoverAt`, not the axiom.)

### Build, gates and the reach scan (2026-12-05, at `f8eec65e17`)

- Full VM build (`vmlake -j 40 build`): 73921 jobs, exit 0. `etc/tcb-report.py --check`: matches the baseline (316
  axioms, 0 `sorry`s, 62 opaques). All 77 collections `--check`: exit 0, no update needed (their baselines list axiom
  names, unchanged). `etc/tier-check.py --check`: ok (202 known). `etc/bounds-check.py --check`: ok (384).
- **Reach scan** (fresh, every root; `nomention` of `nameAtFQ nameAtFQH snapHeld snapFileAt fileAtCrashF fileAtCrashFS
  fileAtDurS snapDirBody fileHoldsMDurS fileHoldsMDurC snapRowB2`): 67 (axiom, name) pairs.
  - `snap.Snapshotter.DBFilePath.wp_proof`: `nameAtFQH`, pre and post (the claim framed through). No axiom mentions
    `nameAtFQ`.
  - `snap.Snapshotter.SaveDBFrom.wp_proof`: `snapDirBody`, `snapFileAt`, `fileAtDurS`, `fileAtCrashFS`,
    `fileHoldsMDurS` (and `fileAtCrashF`, the pending arm), through its pre's `snapDirInvH` (an invariant: the axiom's
    ghost steps put files in the saved arm, so it claims the settled facts: the approved (iii′) item).
  - `bootstrap.wp_proofRestart`: `snapHeld` (pre only, the `.snap.db` conjunct: claims less), and the snapshot
    directory's names (`snapDirBody`, `snapFileAt`, `fileAtDurS`, `fileAtCrashFS`, `fileHoldsMDurS`) through the
    handle `snapDirPre ∨ snapDirInvH` of its pre and the `snapDirInvH` of its success post; `fileHoldsMDurC` through
    `isBackend`'s crash mode (the T1 route, text unchanged).
  - **Not in the approved list, reached through the same invariant handle:** `snap.Snapshotter.ReleaseSnapDBs.wp_proof`
    (pre `snapDirInvH`; its ghost steps only remove files from `M`, never put one in the saved arm, so the stronger arm
    only gives it more), `etcd_dist.Serve_dist.wp_proof` (pre only, inside `memberUpL`/`memberUpOnL`; post `True`;
    also `snapRowB2` there) and `etcd_dist.NewPeerHandler_dist.wp_proof` (inside `srvPeerServeOk`/the handler's
    resources). None of the three makes a snapshot file: the invariant's body changes only by `SaveDBFrom`'s and
    `ReleaseSnapDBs`'s steps and the proved laws (`snapDir_init`, `snapDir_takeQ`, the crash law). An invariant's body
    is neither a pure pre nor a pure post, so the reviewer should confirm this reading; the same route carried T1's
    `cmtBodyK` change.
  - `fileHoldsMDurC`: the 34 axioms of T1's route (`cmtInvKc` under `isBackend`'s `∃ md`), definition unchanged (only
    its docstring).
