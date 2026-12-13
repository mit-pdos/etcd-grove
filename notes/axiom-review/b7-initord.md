# bbolt's init ordering in the crash invariant (review-initord, 2026-12-05)

A non-author review, by the `axiom` skill, of the conjunct `InitOrd` that branch `i88-b7/2026-12-05`
(commit `40751dc956`, "B7 step C4(a)") adds to bbolt's crash invariant at phase `init`. The conjunct
reaches about 27 trust-boundary axioms through `backend.dbCrashKeep` → `bbolt.boltCrashRec`. The
worktree `/shared/etcd-grove-wt/i88-b7` was only read. Nothing was built (no `lake` on this machine),
and no Lean counterexample was attempted, because no attack reached a crash point where the conjunct is
false.

The Go evidence is the translated bbolt fork, read at its pin: `upamanyus/bbolt@8ca0aa7c0435` (branch
`goose-lean-init-torn`; `etc/goose.py:359`), in a scratch clone. Its `DB.init` is
`Code/go_etcd_io/bbolt.lean:7237`. The translation has the same order (`initImage`, `pages`, `writeAt`,
`fdatasync`, `writeAt`, `fdatasync`).

## Target

The axioms whose posts hand out (or whose pres take) `boltCrashRec`, and with it the sealed `fileInitC`:

- `bootstrap.wp_proofOne`, `wp_proof_dist`, `wp_proofUnserved`, `wp_proofRestart`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/`);
- the `etcd_dist.*_dist` axioms;
- `auth.NewAuthStore`;
- `EtcdServer.monitorStorageVersion`, `rangeStream`, `leaseTimeToLive`;
- and the rest of the ~27 that reach `InitOk` through `dbCrashKeep`.

Their texts are unchanged. Their meaning grows: the invariant they carry is stronger.

## The new conjunct

`Proof/go_etcd_io/bbolt/Crash/Dur.lean`:

- `InitRight s := 16384 ≤ s.vmeta.lo ∧ ∀ b ∈ [8192, 16384), every crash candidate of b is initByte b`
- `InitOrd s := (∀ b < 8192, every crash candidate of b is 0) ∨ InitRight s`
- `InitOk s` gains `∧ InitOrd s`.

There are two mirrors of it:

- **`InitImg f`** (`Crash/Ok.lean`, a crash image). Either the meta pages' cache bytes and candidates are
  zero, or `f.size = 16384` and pages 2 and 3 are `initByte`.
- **`fileInitC i`** (`Spec/go_etcd_io/bbolt/ApiCrash.lean`, the durable file a boot finds). Either the
  meta pages' bytes, and their candidates past the size, are zero, or `bs.length = 16384` and pages 2 and
  3 are `initByte`.

In words: whenever a crash could show a nonzero meta byte, the file is four pages and pages 2 and 3
(the freelist and the root leaf) are durably `init`'s.

## Verdict

**Survives.** The conjunct is true of the fork at every crash point of a first boot. It is also true at
every crash point of a re-initialization over a partly initialized file that an earlier crash left.
No counterexample.

## Evidence

### 1. `init`'s order (`db.go:751-776`)

`init` takes these steps:

1. It builds `buf = initImage()`.
2. It builds `pages`: four pages with zero meta pages and `buf`'s pages 2 and 3
   (`copy(pages[2*ps:], buf[2*ps:])`).
3. `writeAt(pages, 0)`, then `fdatasync`.
4. Only after that, `writeAt(buf[:2*ps], 0)` (both metas), then `fdatasync`.

Every error returns before the next step. `fdatasync` (`bolt_linux.go:8`) is unconditional: `NoSync` does
not gate it. The page size is 4096 in scope:

- `OptsM.ok` requires `PageSize = 0` (`Spec/go_etcd_io/bbolt/Options.lean:91`);
- `DefaultPageSize = os.Getpagesize()` is 4096 by `bboltCommonInit` (`Proof/go_etcd_io/bbolt/internal/common/Init.lean`).

So the hard-coded 8192 and 16384 in `InitOrd` are the fork's page boundaries.

### 2. Every crash point inside `init`

The case split is on the state `init` starts from: the left disjunct (meta zero) or the right
(`InitRight`).

- **Starts meta-zero** (always true of a fresh file):
  - The first write puts zeros on bytes 0..8191. Every meta candidate stays zero, whether the write is in
    flight, landed or torn byte-wise, and whatever crash size is chosen. The left disjunct holds.
  - After the first `fdatasync`, the size is durable (`lo = size = 16384`, since the write covered
    `[0, 16384)`) and pages 2 and 3 have the single candidate `initByte`. That is `InitRight`.
  - The meta write touches only bytes below 8192. `InitRight` holds until the second sync ends the phase.
- **Starts `InitRight`** (a re-initialization of a torn meta write; the size is 16384 and durable):
  - The first write zeroes the meta pages and rewrites pages 2 and 3 with the same bytes. Each page 2/3
    candidate list is the old durable `initByte` plus the new `initByte`.
  - The size cannot fall below 16384: `lo` only grows at a write (`cfMeta_lo`, `pwPostK_lo`).
  - So `InitRight` holds throughout, whatever the meta pages show (old `init` bytes, zeros, a mix).

The proof checks exactly this:

- `initRight_inflight` and `initOrd_inflight` (`Crash/Phases.lean:586-640`): the write in flight;
- `bDur_write_init` (`:678`): landed and partial writes, `WReach`;
- `bDur_sync_init` (`:761`): it yields `.inr` (`InitRight`) from `m.size = 16384` and pages 2 and 3 in the
  cache;
- `bDur_init_done` (`:793`): the end of the phase.

`DB.init.wp_proofC` (`Proof/go_etcd_io/bbolt/DB__initC.lean:129`) is a theorem, not an axiom. It supplies:

- `InitData` (`Phases.lean:576`): the first write has meta bytes 0, and the second is made under
  `InitRight`;
- `fdatasync.specI`'s premise (pages 2 and 3 `initByte`, size 16384).

So, given the file-system model, the conjunct's preservation through `init` is kernel-checked. A review of
it reduces to three things: the entry states (§3), the model's faithfulness (§4), and nothing else writing
the file in phase `init` (§5).

### 3. Entry states (`Open`, `db.go:182-316`)

- **Fresh create** (`O_CREATE`, size 0, `needsInit` returns true at `size == 0`). `bCsOk_initA_new`
  (`Proof/go_etcd_io/bbolt/Open/CommitInit.lean:42`) proves the left disjunct (`.inl`) for `newMeta`.
- **Boot over a partly initialized file** (`fileInitC`). Its ordering is produced from `InitOk` at the
  crash:
  - `init_view_img` and `initImg_ord` (`Crash/Ok.lean`);
  - `boltCrashRec_crash_one` and `fileInitC_crash` (`ApiCrash.lean`), which are theorems.

  The first boot after a fresh create starts meta-zero, so by induction over crashes every `fileInitC`
  satisfies the ordering. `Open` then takes one of two branches:
  - **`needsInit` returns true** (`initRedo`). `bCsOk_initA_dur` (`Open/InitRedo.lean:482`) carries the
    ordering into `init`'s start state, and §2 applies.
  - **`needsInit` returns false** (both metas validate, not the whole image, `validMetaOverPages`). This is
    not phase `init`. `fileInit_openOK` (`InitRedo.lean:538`) uses the ordering: slot 0 valid implies a
    nonzero meta byte, which implies `InitRight`. It concludes the file is `init`'s database with
    possibly torn page headers. Note that a meta page's header id/flags bytes are not covered by
    `Meta.Validate`, so a file whose only torn byte is page 1's flags opens on this branch, as the
    theorem's docstring says.

**The case the brief flagged.** Re-init over a file whose meta pages hold `init`'s bytes while pages 2
and 3 are not whole.

- **It is not reachable.** Such a file arises only from a crash between the meta write and something
  making pages 2 and 3 durable. Every `init` run syncs pages 2 and 3 before any meta write, including a
  run over such a file.
  - Within one run: the meta write follows the first sync.
  - Across runs: a re-run starts by rewriting pages 2 and 3, never by trusting them.
- **Older files are out of scope.** A file left by an older, unordered `init` (etcd-io/bbolt#567) could
  have this shape. But no deployment the axioms describe starts from one: the first `Open` is a fresh
  create.
- **The re-run would still be safe.** Over such a file, a re-run would keep meta candidates nonzero while
  pages 2 and 3 are in flight. `fileInitC` would not hold of it, so it is excluded by the premise, which is
  the correct reading: it is excluded, not mis-handled.

### 4. The file-system model (the trusted part this rests on)

- **`fdatasync` makes data and size durable**: `examples/osfs/semantics/meta_file_fsync.go`. In Lean,
  `OsFile.synced`, through `csSynced`, sets `lo = size`, which gives `InitRight`'s `16384 ≤ lo`.
- **A crash picks a size since the last sync and one candidate per byte, independently. Pages past the
  durable size are zeros, never stale bytes**: `data_durable_zeros.go`, `data_crash_candidates.go`,
  `data_inflight_pwrite_size.go`.
  - A meta byte therefore cannot become nonzero in any crash image without a write that puts a nonzero
    byte there.
  - The only such write in phase `init` is the second `writeAt`.
  - `data_durable_zeros.go`'s "Client" paragraph is exactly this `init`.
- **The per-byte model is the weakest ordering, and it suffices.** The argument needs no order among the
  bytes of one write, only the sync barrier between the two writes.
- **Errors.** Crash mode requires `FsNoErr` (`bMode`; the `fdatasyncI` specs return `nil`). A failed
  `fdatasync` (EIO) would not break the ordering anyway: `init` returns before the meta write.
  Outside crash mode there is no `BDur`, so no `InitOk`.

### 5. Nothing else writes in phase `init`

Between the file's open and the end of `init`, `Open` writes nothing to the file:

- `flock`, `Stat`, `needsInit`'s `ReadAt` and `initImage` only read.

`poisonInvalidMeta` and the early `fdatasync` (`db.go:307-316`) run after `init` returns. Both metas are
valid then, so `poisonInvalidMeta` writes nothing, and the phase is already `idle` (`bDur_init_done`).

`grow`/`Truncate` happen only in commits. `mmap` does not resize on Linux.

Other writers are ruled out:

- a second writer process or instance, by the exclusive `flock` (`db.go:257`);
- read-only `Open`, by `OptsM.ok` (`readOnly = false`);
- a custom `OpenFile`, also by `OptsM.ok`. Defrag's temp file, opened with its own `OpenFile`, is outside
  crash-mode `Open`. Its reopen after the rename is a complete database, not the `init` path.

### Attacks tried

1. **A crash between the first `writeAt` and the first `fdatasync`, over a file with `init`'s meta bytes.**
   The start is `InitRight`, so pages 2 and 3 were already durable, and the size stays 16384. Holds.
2. **A torn first write extending a short meta-zero file.** Meta candidates are zeros; past-size
   candidates are zero (`fileInitC`'s left disjunct, `initMeta_pc_init`). Holds.
3. **A crash during the meta write.** Pages 2 and 3 are durable from the first sync, and `lo = 16384`.
   Holds.
4. **A size lost after the first sync.** `fdatasync` commits the size (the stock-ext4 configuration, measured). `lo` never decreases
   at a write. Holds.
5. **A page size other than 4096** (`Options.PageSize`, or `Getpagesize` on 16K/64K-page kernels).
   Excluded by `OptsM.ok` and by the stock-ext4 configuration's `Getpagesize` axiom. Not this conjunct's concern.
6. **A failed `fdatasync` followed by the meta write.** `init` checks the error and returns first. Crash
   mode excludes failures anyway.
7. **A kill (no power loss) mid-`init`, then a re-`Open`.** The page cache's bytes are a crash candidate.
   Cases 1-3 cover it.
8. **The poison step writing a meta page while pages 2 and 3 are not durable.** It runs only after `init`
   (synced), or on a non-`init` path.

## Dependencies

- **The fork's ordered `init`.** In `8ca0aa7` and its ancestors on `goose-lean-init-torn`, pages 2 and 3
  are written and synced before the metas. A pin bump that drops it breaks `DB.init.wp_proofC`. It does
  not silently falsify the axioms.
- **The Fs extension's trusted decisions**: `meta_file_fsync.go`, `data_durable_zeros.go`,
  `data_crash_candidates.go`, `data_inflight_pwrite_size.go`.
- **Crash mode's `FsNoErr`.**
- **`OptsM.ok`**: page size 4096, read-write, default `OpenFile`.

Everything else is inside proved bbolt code.

Observations, no defects:

- `fileInitC`'s docstring says "opens it when both of its metas validate (then it is `init`'s database)".
  It could add "with possibly torn page headers", as `fileInit_openOK` says, since `Validate` does not
  cover the header bytes.

## The four `bootstrap` axioms whose posts carry the strengthened invariant (added at the #88 lead's request)

The branch was read at `aca1849cca`. The reach path, as read:

- The posts give `bootOk` (`InvBoot.lean:307`; restart: `bootOkR` in `bootstrapRestartContract`,
  `InvRestart.lean:1042`).
- That holds the backend's `isBackend`, whose commit invariant `inv cmtN` holds
  `dbCrashKeep γ.db i0 Dl Dc` (`InvBackend.lean:2006`).
- `dbCrashKeep` is `onFs (boltCrashRec …)` (`backend/CrashLaws.lean:65`).
- `boltCrashRec` holds `cRecDef`, whose `csInvIR … bCsOk (bR …)` (`ApiCrash.lean:55-70`) holds `BDur a s`
  for the current abstract state `a`.
- At `a.phase = .init`, `BDur` is `InitOk s` (`Crash/Dur.lean:187`), now with `InitOrd`.

### Common argument (all four)

1. **`InitOk` only constrains states in phase `init`.**
   - The phase is `init` only in `initA` (`Inv/BFileInit.lean:46`, the only `phase := .init` in the tree).
   - `initA` is allocated only by `Open`'s `init` branch (`open_alloc_initG`, with `bCsOk_initA_new` for a
     fresh file or `bCsOk_initA_dur` for a re-init).
   - The phase leaves `init` at `init`'s second `fdatasync` (`fdatasync.specID` posts `bMeta p initC …`;
     `bDur_init_done`, phase `idle`).
   - No step returns to `init`.
2. **Every crash-invariant state at or after a handout is past `init`.**
   - Each axiom hands out `isBackend` only after `backend.New` has returned, which is after bbolt's `Open`
     has returned, which is after `init` completed.
   - `bootstrapBackend` (`bootstrap.go:308`) also commits after `Open` (`CreateMetaBucket`, schema).
   - So the post's invariant holds at an idle, commit or poison state, where `BDur` does not mention
     `InitOk`.
   - The strengthened conjunct adds nothing the post asserts of any state from the handout on.
3. **Crashes after the handout leave settled databases, not torn inits.**
   - A crash at those states yields `fileHoldsMDurC` (`bDur_view_*` at `phase ≠ .init`), not `fileInitC`.
   - So the `fileInitC` ordering is also not something these posts' crash side hands out.
   - The `dist` crash law `CrashImageKLaw` refutes the `fileInitC` arm by the payload
     (`bkImgAny_not_fresh`, `aca1849cca`).
4. **Where `InitOrd` applies, it is true of the code** (§§1-5 above). The crash invariant sits in phase
   `init` only while `Open` runs `init` inside `bootstrap`. That holds whenever `Open` starts from a fresh file
   or a file satisfying `fileInitC`.

### `bootstrap.wp_proofOne` (`specOne`): survives

- **Pre**: `wal.bootRes cfg` (fresh areas: no `db`), so `Open` creates the file.
- **Allocation**: `initA` over `newMeta`, the left disjunct (`bCsOk_initA_new`).
- **Post**: handed out after `init` and the meta-bucket commit; the invariant is past `init`.
- **Torn-init file at boot**: none. The pre is fresh.

### `bootstrap.wp_proofUnserved` (`specUnserved`): survives

- **Pre**: `wal.bootRes cfg` (`bootstrapUnserved.lean:75`), as for `specOne`. No other member serves, which
  changes nothing about the backend.
- **Verdict**: same argument as `wp_proofOne`.

### `bootstrap.wp_proofRestart` (`specRestart`): survives

- **Pre**: the restart contract's `srvFilesRTA` (`InvRestart.lean:195`) gives `backend.fileHolds`
  (`nameHolds`, a whole database of `D`), not `fileInitC`.
- **Why a restart never meets a torn init**:
  - Go takes the restart branch only with a WAL holding records (`haveWAL`).
  - At a first start the WAL is created by `wal.Create` after `bootstrapBackend`, whose `Open` returned only
    after `init`'s second sync.
  - So a restart never finds an interrupted `init`'s `db`. The blank-WAL leftovers take the first-start
    branch (`removeBackendDurably`, then `Discard`) and belong to `specDist`.
- **`Open` at a restart** takes the `needsInit = false` branch: more than four pages, or a byte `init` does
  not write. The crash invariant is allocated idle (`open_alloc_idle`) and is never in phase `init`.
- **Post**: idle or later.
- **Torn-init file at boot**: none.

### `bootstrap.wp_proof_dist` (`specDist`): survives, with one premise-width note

- **Pre**: `wal.bootResLeftD` (`BootLeft.lean:270`). Before `wal.Create`, `member/snap/db` may be
  `dbLeft i false`'s first arm: durable bytes with `bbolt.initLeft bs` (`ApiInitLeft.lean:39`:
  `initPartial bs ∧` no meta valid over its pages).
- **Post**: as above, handed out after `init`, so idle or later. The post claims nothing more.
- **Verdict**: the axiom is not falsified.

**Can a torn-init file reach boot violating `InitOrd`?**

- **Of the code: no** (§3 above).
  - A crash in phase `init` leaves `fileInitC` with the ordering (`initImg_ord`).
  - A boot's re-init starts from that.
  - The fork never writes a meta byte before pages 2 and 3 are durable, so no reachable `db` has
    nonzero meta bytes without pages 2 and 3 whole at 16384 bytes.
- **Of the premise text: yes.** `initLeft` does not state the ordering.
  - Example: 16384 bytes, page 0 equal to `init`'s meta page but for one zeroed checksum byte (invalid),
    pages 1 to 3 zero.
  - It is `initPartial` and has no meta valid over its pages, so it is `initLeft`.
  - It violates `InitOrd`: a nonzero meta byte, and pages 2 and 3 not `init`'s.
  - The fork's `init` cannot produce it. Only an older, unordered `init` (etcd-io/bbolt#567) could.
- **This is no unsoundness.**
  - On such a file the real `bootstrap` still re-initializes (`needsInit`: no valid meta) and reaches the
    same idle post.
  - The axiom's claim widens only its pre (it assumes less), and its post is true of the code from such a
    file too.
- **It is a gap for retiring the axiom (#85).**
  - The proved crash-mode `Open` needs the partial file as `fileInitC`, which now carries the ordering.
  - So a proof of the first-start path over `bootResLeftD` cannot start from an `initLeft` file that lacks
    it.
- **Suggested fix (not applied)**: add the ordering to `dbLeft`'s torn arm and to `DbKeep.lean`'s
  `dbGoodI` (`initLeft bs ∧` meta bytes zero, or `bs.length = 16384` with pages 2 and 3 `init`'s).
  - This narrows the trusted pre, so the claim gets weaker. It needs the usual OK.
  - Its producers can supply the ordering from `fileInitC`.
  - `ApiInitLeft.lean`'s header already argues it ("a crash between the syncs keeps pages 2 and 3 whole").
- **Minor**: that header cites the older pins (`c7bf5a9`, `ea5656d`, `2c660ee`). The ordering is the same at
  `8ca0aa7`.

| axiom | verdict |
|---|---|
| `bootstrap.wp_proofOne` | **survives** |
| `bootstrap.wp_proofUnserved` | **survives** |
| `bootstrap.wp_proofRestart` | **survives** |
| `bootstrap.wp_proof_dist` | **survives** (pre's `initLeft` wider than reachable, no `InitOrd`: a gap for #85, not a false claim) |

## README row

| [review-initord](review-initord.md) | #88 B7's `InitOrd` conjunct of bbolt's crash invariant at phase `init` (`InitOk`, `Crash/Dur.lean`; mirrors `InitImg`, sealed `fileInitC`), reached through `isBackend` → `inv cmtN` → `backend.dbCrashKeep` → `boltCrashRec` by `bootstrap.wp_proofOne`, `wp_proofUnserved`, `wp_proofRestart`, `wp_proof_dist` (and the other ~23: `etcd_dist.*_dist`, `auth.NewAuthStore`, `EtcdServer.monitorStorageVersion`/`rangeStream`/`leaseTimeToLive`, ...) | **the conjunct is true; all four `bootstrap` axioms survive** (2026-12-05, non-author review, by reading the fork at `8ca0aa7` and the branch at `aca1849cca`; no Lean run). `DB.init` writes zero meta pages with pages 2 and 3, `fdatasync`s (making the size 16384 durable), and only then writes the metas (`db.go:751-776`). A re-init over a torn meta write starts in `InitRight`. The preservation is kernel-checked (`DB.init.wp_proofC`), and so are the entry states (`bCsOk_initA_new`/`_dur`, `initImg_ord`). The posts hand the invariant out after `Open`'s `init` completed: `initA` is the only phase-`init` state and nothing returns to it, so the posts claim nothing more of any state from the handout on. A restart never meets a torn init (the WAL is created after `init`'s sync). Note: `specDist`'s pre `dbLeft`/`initLeft` (`BootLeft.lean`, `ApiInitLeft.lean`) does not state the ordering, so it admits unordered torn files the fork cannot leave. That is harmless for soundness but a gap for #85's proof over the proved `Open` (`fileInitC`); proposed: add the ordering to `dbLeft`/`dbGoodI`. Rests on the Fs decisions `meta_file_fsync`/`data_durable_zeros`, `FsNoErr`, and `OptsM.ok`'s 4096-byte page. |
