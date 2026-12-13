# Review: `bootstrap.wp_proof_dist` with `dbLeft`'s new `bbolt.fileInitC` arm (hF0e, 2026-12-06)

Independent, adversarial, non-author review, by the method of `.claude/skills/axiom/SKILL.md`. Read only: no
Lean was run and no counterexample program was written, because no attack got far enough to need one. The model
is `notes/axiom-review/b4-bootstrap-dist-three-case.md` (B4 S17), the previous review of this axiom.

**Under review**, at worktree `hf0e-s3c` `976201dc40` (the ledger entry "dbLeft gains bbolt's init arm"; `lean`
merged):
- `axiom bootstrap.wp_proof_dist` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:149`);
- its statement `bootstrap.specDist` (`Spec/.../etcdserver/bootstrapDist.lean`). The precondition is
  `wal.bootResLeftD cfg`. The post is `err ≠ nil ∨ bootOk …` (fresh form);
- the proposed change to `dbLeft i blank` (`BootLeft.lean:70`): a third disjunct `bbolt.fileInitC i`
  (`Spec/go_etcd_io/bbolt/ApiCrash.lean:364`), at any `blank`. The two old arms are unchanged. It is reached
  through `memberAreasLeft` → `dataAreaLeftA` → `dataLeft` → `memberLeft` → `snapLeft` → `dbLeft`.

**Go at the pins of `etc/goose.py`** (the same on `lean`):
- **etcd** `a86c6b486` (`goose-lean-kvfixes/2026-12-05`, on `d60ae0595`). It was read from
  `/shared/etcd-grove-wt/kvfixes/.lake/goose/etcd`. Its `server/etcdserver/bootstrap.go` is byte-identical to
  `.lake/go-src/etcd.proph`'s. `.lake/go-src/etcd` lacks this commit.
- **bbolt `8ca0aa7`** (`goose-lean-init-torn`, #88 B7, 2026-12-05), **not `c7bf5a9`**. `c7bf5a9` is two commits
  older; the brief and the axiom's docstring cite it. It was read with `git show 8ca0aa7:…` in
  `/shared/etcd-grove/.lake/go-src/bbolt`, whose checkout is at `c7bf5a9`.
- Line numbers below are at these pins.

## Verdict: SOUND WITH CAVEATS

For every file `fileInitC` admits at `member/snap/db`, `bootstrap` meets the post in each of the three cases, without
a panic:
- **Pre-`Create` cases (A and C, `blank = false`):** the file is either removed unread, or bbolt `Open` at `8ca0aa7`
  turns it into the empty database (by re-initializing it or by opening `init`'s database). The old `D = ∅` arm
  already leads to that state.
- **Blank-WAL case (B, `blank = true`):** the file is removed unread (`removeBackendDurably`).

The lead's conclusion holds. Part of the lead's argument does not:
- **The `needsInit`-false shape it names is not the pin's behaviour.** The brief says "meta 0 valid beside a torn
  meta 1, txid 0" opens `init`'s database at txid 0. That is `c7bf5a9`'s behaviour. At `8ca0aa7`, `needsInit`
  **re-initializes** that file (`db.go:847-855`). The only files it keeps are `init`'s whole image and files with
  **two** valid metas (txid 1).
- **"Unsaved's error arm keeps the WAL and opens the backend"** is not a case the empty database satisfies.
  Caveat 1 below explains why.

## Polarity

The precondition widens: `dbLeft` gains a disjunct, and `dbLeft` occurs only positively, inside the precondition. So
the axiom claims more: the same post from more initial states. That is why this review is needed. The post, the
premises and the old arms are unchanged.

## What `fileInitC` admits (the shapes)

`fileInitC i` holds a durable file of `bs` (every byte `durB`, `m.size = bs.length`) with these properties:
- `bs.length ≤ 16384`;
- every byte is `0` or `initByte k`. Here `initByte k = initImg[k]` (`Proof/go_etcd_io/bbolt/Crash/Good.lean:66`).
  `initImg` (`Open/InitImage.lean:38`) is Go's `initImage()` (`db.go:780-812`) at page size 4096: two meta pages
  (txid 0 and 1, freelist 2, root 3, pgid 4), an empty freelist page 2 and an empty leaf page 3;
- the init ordering holds: **either** every byte of pages 0-1 is zero (crash candidates included), **or**
  `bs.length = 16384` and pages 2-3 are exactly `init`'s.

Go's `init` (`db.go:751-776`) writes pages 2-3 with zero metas and fdatasyncs, then writes the two meta pages and
fdatasyncs. The admitted shapes are:

| # | shape | arm |
|---|---|---|
| S0 | size 0 | metas zero |
| S1 | 0 < size ≤ 16384, pages 0-1 zero, pages 2-3 partly written | metas zero |
| S2 | 16384, pages 2-3 whole, meta pages any per-byte mix of zero and `init`'s, **neither** meta validates | ordering |
| S3 | as S2, **exactly one** meta validates (for example meta 0 whole and meta 1 torn: the txid-0 case) | ordering |
| S4 | as S2, **both** metas validate but the file is not the whole image | ordering |
| S5 | the whole image | ordering |

### Which per-byte mixes of a meta page validate

`Meta.Validate` (`internal/common/meta.go:25-34`) checks three things:
- the magic, exactly;
- the version, exactly;
- `checksum == FNV-64a(first 56 bytes)`.

It does **not** read the 16-byte page header (id, flags).

I enumerated every per-byte zero/`init` mix of the 64 meta-struct bytes (script
`/tmp/claude-0/-shared-etcd-grove/800548ee-54c9-4b64-8b61-7907df0fcf4c/scratchpad/scripts/metamix.py`). The magic and
version bytes are held exact. The remaining non-zero bytes are:
- the page size byte, root, freelist, pgid and txid;
- the 8 checksum bytes.

That gives 4096 mixes for meta 0 and 8192 for meta 1. **No mix other than the whole meta validates.** So a meta that
validates has exactly `init`'s field values (no FNV coincidence). S4 is therefore exactly this: both meta structs are
whole, and only page-header bytes are torn. Those bytes are page 0's flag byte `0x04` at offset 8, and page 1's id
byte `0x01` at 4096 and flag byte at 4104.

The enumeration also rules out a validating mixed meta with `pgid = 0` or `root = 0`. Either would make the first
commit's `Meta.Write` panic (`meta.go:47-52`).

## bbolt `Open` on each shape (pin `8ca0aa7`)

`etcd`'s backend opens writable: `NoSync = UnsafeNoFsync = false` by the premise, and the default page size is
4096. `Open` (`db.go:182`) calls `needsInit(size)` (`db.go:823-866`).

- **S0:** `size == 0` → true (`:824-826`) → `init`.
- **S1, S2:** the file is ≤ 4 pages and every byte is 0 or the image's (`:836-843`), but it is not whole. A meta
  page either is not wholly in the file, or fails `Validate`. So the loop at `:851-855` returns true → `init`.
- **S3:** the same loop returns true at the torn meta → **`init`**. Only at `c7bf5a9` did this file open at txid 0.
- **S4:** not whole, and both metas validate. `validMetaOverPages(data, 0)` (`:872-893`) checks:
  - freelist `2 < 4`, and page 2 is `init`'s (freelist flag, id 2);
  - root `3 < 4`, and a leaf.

  It returns true, so `needsInit` returns false. Then:
  - `getPageSize` reads meta 0 through `Validate` only (`:446-460`), giving 4096;
  - `poisonInvalidMeta` does nothing, because both metas are valid (`:376-391`);
  - `fdatasync`;
  - `mmapUnlocked` validates the two meta structs (`:639-650`);
  - `loadFreelist` reads page 2 (`:508-521`), and `freelist.Read`'s flag check passes on page 2
    (`internal/freelist/shared.go:258`);
  - `hasSyncedFreelist` is true, so no transaction runs.

  The in-memory state is the one Go reaches right after `init` on a fresh file. The meta pages' headers are never
  read on `Open`'s path or by a commit: `Meta.Write` rewrites the header, `meta.go:54-55`, and `Tx.WriteTo` writes
  fresh headers, `tx.go:440-450`.
- **S5:** whole, so `needsInit` returns false (`:844-846`), then the same path as S4. This is the state Go reaches
  right after `init` on a fresh file.

After `init`, the file is the whole image, and the rest of `Open` is S5's path. Every shape therefore yields
bbolt's empty database at txid 1, with no error beyond the file system's own. This is the proved side too: the
crash-mode `Open.spec` takes `fileHoldsMDurCI i ∅ = fileHoldsMDurC i ∅ ∨ fileInitC i` (`Spec/go_etcd_io/bbolt/Open.lean:66-77`).
That spec is proved in `Proof/go_etcd_io/bbolt/Open.lean` (`Open.wp_proofGC`), with no `sorry` or axiom in
`Proof/go_etcd_io/bbolt/Open*`. Its premise `FsNoErr` is the one the deployment's `FsNoErrAll` gives.

## `bootstrap` on each case (etcd pin)

### (A) Fresh WAL area, `dataAreaLeftA … false`

`wal.Exist` is false (`bootstrap.go:76`), so the run goes to `bootstrapBackend(cfg, false)` (`:102`, `:308`):
- `beExist` is true (the file exists, `:309`);
- `OpenBackend` (`:312`) leads to `bolt.Open`, which by the table above gives the empty database. Its error arm
  would be `Logger.Panic` (`server/storage/backend/backend.go:236-238`), but no error occurs without a file-system
  error. That is the same premise as for the old arms, whose absent file, empty file and `initLeft` file all run
  `init` too;
- `CreateMetaBucket` (`:319`) makes the meta bucket in the empty database;
- `beExist` makes `schema.Validate` run (`:345`). On an empty meta bucket there is no storage version and the term is
  0, so it warns and returns `nil` (`schema/schema.go:35-43,92-105`);
- the consistent index reads 0.

These are exactly the steps and the result of the old arm "`fileHoldsMDur i ∅`, the file present". So `bootOk`'s
fresh form holds as before.

### (C) Unnamed blank WAL, `dataAreaLeftA … false`

- If `Exist` is true, `Unsaved` returns `(true, nil)` under the area's `NoIoErr`. Then `removeBackendDurably`
  (`:93`, body `:288-306`) runs `os.Remove` on the file, unread, and `Discard` runs, so `haveWAL = false`. From
  there the run is (A)'s with `db` absent.
- If `Exist` is false, the run is (A)'s with the `fileInitC` file.

### (B) Blank WAL, `dataAreaLeftA … true`

This is where `fileInitC` is new at `blank = true`. `Exist` is true by `walNamed`, `Unsaved` returns `(true, nil)`,
and `removeBackendDurably` removes the file unread, before anything opens it. Only `bootstrapSnapshot` runs before
this point, and it removes only `tmp*`, `db.tmp*` and `*.snap`. So no content of `db` is observed. (B) already
admitted any `fileHoldsMDur i D`, including the empty database.

**The brief's question:** does an empty database at consistent index 0 meet the post when the WAL is kept? The
WAL is kept only on `Unsaved`'s error arm (`:90-91`), and **no `db` meets the post there**: see caveat 1. In
`bootstrap`'s non-error arm the WAL is discarded, and the post's backend is the one (A) opens fresh after the
removal.

## Attacks tried

1. **A mixed meta that validates with other field values** (pgid 0, root 0, freelist 0, page size 0), which would
   open a bogus database or make the first commit panic. Ruled out by exhaustive enumeration (above).
2. **S3 opened at txid 0** (the pages-reused bug, `issues/bbolt-init-torn-meta-reader-pages-reused.md`). Not at the
   pin: `8ca0aa7` re-initializes it. That would have been a bbolt-internal problem anyway, not an etcd post.
3. **S4's torn page headers seen later.** Two readers see them:
   - `Tx.check` reads `tx.page(0)` and `tx.page(1)` (`tx_check.go:60-61`), whose `FastCheck` panics on a zero
     flag or id (`internal/common/page.go:90-96`). `check` recovers it and reports an error (`tx_check.go:39-44`);
   - `Tx.Page` reports type `unknown<00>` (`tx.go:679`).

   Neither is a panic. Neither is on the server's path: `Check` is called only by `etcdutl snapshot status`
   (`etcdutl/snapshot/v3_snapshot.go:133`), and `EtcdVerifyOff` is in the precondition. Neither propagates:
   snapshots and defrag write fresh meta headers. The headers heal once txids 2 and 3 have written both meta pages.
   Possible `nonissues/` entry: see the caveats.
4. **The re-initialization writes fail, or the file is longer than 4 pages.** A write failure needs a file-system
   error, which the deployment's `FsNoErrAll`/`NoIoErr` premise excludes, as for the old arms. A longer file is
   excluded by `bs.length ≤ 16384`.
5. **`fileInitC` at `blank = true` reaching the restart path.** Only on `Unsaved`'s error arm, which is excluded by
   `NoIoErr` (caveat 1).
6. **Sizes not page-aligned (S1).** `needsInit`'s `(i+1)*pageSize > len(data)` (`:852`) returns true, and `init`
   writes 16384 bytes from offset 0.
7. **Page size.** `fileInitC` hard-codes 4096-byte pages (16384, 8192). Go's `needsInit` uses `db.pageSize`, which is
   `DefaultPageSize`, the OS page size: 4096 on the stock-ext4 configuration. etcd sets no `PageSize`. On a larger-page system the
   claim would be about other bytes. That is a configuration assumption shared with the bbolt proofs, not new here.

## Caveats

1. **`Unsaved`'s error arm is excluded, not satisfied.**
   - On an error, `bootstrap` warns, keeps the WAL (`bootstrap.go:90-91`) and takes the restart branch. That branch
     returns `(b, nil)` without `bootOk`'s fresh form. It does so **for every `db`**: the old arms and the new one
     alike, at either `blank`.
   - The axiom is true only because the WAL area carries `NoIoErr Sio` over its inodes. This is caveat 1 of the B4
     S17 review, unchanged by this edit.
   - The lead's sentence "Unsaved's error arm keeps the WAL and opens the backend" should not be part of the
     argument. If it stays, it should say the arm is unreachable under `NoIoErr`.
2. **The pin is `8ca0aa7`, not `c7bf5a9`.** Three texts are stale:
   - the axiom docstring cites "`needsInit`, bbolt `c7bf5a9`";
   - the ledger entry of 2026-12-07 says `needsInit` is false "when one [meta validates] … the empty database at
     txid 0";
   - the brief says the same.

   At `8ca0aa7`, `needsInit` is false only on the whole image or on two valid metas over their pages (txid 1). The
   conclusion (the empty database) is the same either way. At `c7bf5a9`, S3 would open at txid 0, which is
   `issues/bbolt-init-torn-meta-reader-pages-reused.md`'s bug. So the axiom's truth for S3 relies on the
   `8ca0aa7` fix: a pin bump back past it would need this review again.
3. **S4 opens a file whose meta page headers are torn.** bbolt's own `Tx.Check` reports such a file as corrupt
   (recovered `FastCheck` assertion) until txids 2 and 3 rewrite both meta pages. It is reachable only with a torn
   write inside one 512-byte sector, which `fileInitC` admits per byte and real disks do not normally produce. It
   is neither a panic nor wrong data, and it does not affect this axiom. A `nonissues/` candidate (bbolt,
   `needsInit` keeps a header-torn `init`, `blocks-proof: no`), for the lead to decide; this review writes no file
   there.
4. **Shared and not new:**
   - `bolt.Open`'s error arm is `Logger.Panic` (`backend.go:238`), excluded by the deployment's file-system
     no-error premise;
   - `Create`'s error arm is `Logger.Panic` (`bootstrap.go:873`).

   Both apply equally to the old arms.
5. **Not tried:**
   - a Go run of S4 (the enumeration and the code reading suffice for `Open`; `FastCheck` was read, not run);
   - the internal (untrusted) follow-ups: `memberBackendF0.law`, and the consumers of `dbLeft` that gain a case.

## Required text change

The statement needs none: the widened precondition is true of Go. The docstring of `bootstrap.wp_proof_dist`
(its "A first start's leftovers" paragraph) should be updated in the same change:
- **Name the new arm:** "and, at either `blank`, what a crash inside bbolt's `init` leaves (`bbolt.fileInitC`)".
- **Cite the pin and the shapes:** bbolt **`8ca0aa7`**'s `needsInit` (`db.go:823-866`), which re-initializes such a
  file unless it is `init`'s whole image or both metas validate over their pages; both cases are `init`'s empty
  database at txid 1. With a blank WAL, the file is removed unread (`bootstrap.go:93`, `:288-306`). Replace
  "`c7bf5a9`".
- **Correct the ledger entry's Evidence line the same way:** "false when both metas validate (txid 1)", not "when
  one is … txid 0".

No Go bug blocks the proof. Caveat 3 is a possible `nonissues/` entry.
