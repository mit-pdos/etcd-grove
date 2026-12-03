# The restart directories in `bootstrap`'s posts (`srvRestartDirs`, commit `c3b2f1b180`, 2026-12-03)

An independent review of the posts the interim `bootstrap` axioms gained in commit `c3b2f1b180`
(branch `ar10-dirs/2026-12-03`), done at coordinator-E's request (#50 7394149881). Read-only: no Go
counterexample was written, because no attack got as far as a Go program that panics (see Findings).

## Target

- `bootOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean`, the first start's post) and `bootOkR`
  (`InvRestart.lean`, the restart's post) gain `"HrDirs" ∷ srvRestartDirs cfg.DataDir'`. That is
  `bootFs.restartDir` of the data directory and of `DataDir/member`, now defined in `InvBoot.lean`, `section
  restartDirs`.
- The axioms whose posts now claim more:
  - `bootstrap.wp_proofOne` (`bootstrapOne.lean`), `bootstrap.wp_proof_dist` (`bootstrapDist.lean`) and
    `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean`). All three have `wal.bootRes cfg` as their pre and
    `bootOk` as their post.
  - `bootstrap.wp_proofRestart` (`bootstrapRestart.lean`). Through `bootstrapRestartContract`, both its pre and
    its post carry the row.
- The `?` law `bootFs.touchMember.law` (`BootParts.lean`). Its success post gains `bootFs.dataLeft cfg.DataDir'`.
- `bootstrapSnapshot.spec`'s fresh arm (`Spec/.../etcdserver/bootstrapSnapshot.lean`). Its pre gains `dataLeft`
  and its post gains `srvRestartDirs`. It is proved (`Proof/.../etcdserver/bootstrapSnapshot.lean`, re-proved
  in the commit).
- Go: `server/etcdserver/bootstrap.go` and `client/pkg/v3/fileutil/fileutil.go`, both at the pin
  `v3.0.0-20261130223701-d60ae05955c4`, read from the module cache.

## Method

1. Followed how each new claim reaches the axioms. The three first-start axioms are `bootstrap.spec` under
   extra premises:
   - `bootstrap.specOne_of_spec` (`BootOneDefs.lean:29`) is an `exact`.
   - `bootstrap.specDist_of_spec` (`examples/etcd/dist/BootDist.lean:76`).
   - `specUnserved` is `bootstrap.spec` with a frame of HTTP address rights that the file system never touches.

   `bootstrap.spec` is proved by `bootstrap.wp_proof` (`bootstrap.lean:73-94`) over its callees' specs and
   three laws. Only one of those laws, `touchMember`, is still a hypothesis. So the question "can a first start
   hand out what it claims?" becomes two questions: is every resource in `srvRestartDirs` taken from
   `wal.bootRes` through proved steps, and is `touchMember.law`'s new conjunct true of Go?
2. Read the commit's diffs of `BootParts.lean`, `bootstrap.lean`, `bootstrapSnapshot.lean` (spec and proof),
   `bootstrapRestartBranch.lean`, `BootRestartFs.lean`, `BootRestartCore.lean` and `BootRestartR.lean`.
3. Read the file extension's resource model: `callKey` (`GooseLang/Ext/Fs/Ghost.lean:1093`), `osCallPerm`,
   `osAboveInv` (`TreeSharedRes.lean:103-125`), `osPathS`/`osSpine` (`:155-165`), `osPathS_child`,
   `osCallPerm_child`/`_unchild` (`TreeShared.lean:168`, `TreeSharedRes.lean:227-245`) and `RootsOk`
   (`Tree.lean:125`). Then read which specs take the whole of a key: `os.Mkdir`, the directory form of
   `os.Rename` and `wal.Create` take it whole; the file form of `os.Rename`, `bbolt.Open` and
   `TouchDirAll.specExisting` take a fraction.
4. Read the Go first start: `bootstrap.go:52-135` (bootstrap), `:242-257` (bootstrapSnapshot), `:465-467`
   (`bootstrapClusterWithWAL`'s `IsDirWriteable(MemberDir())`), and `fileutil.go:34-90` (`IsDirWriteable`,
   `TouchDirAll`). Searched the server's `etcdserver`/`config` for every other use of `MemberDir()`,
   `DataDir`, `IsDirWriteable` and `TouchDirAll`.
5. Checked the chain for `sorry`. None is in `bootstrap.lean`, `bootstrapSnapshot.lean`, `BootParts.lean`,
   `BootOneDefs.lean`, `BootFsLaws.lean`, `BootRestartFs.lean`, `bootstrapRestartBranch.lean`,
   `BootRestartCore.lean` or `BootRestartR.lean`. The worktree's `.lake` is not built
   (`lake build --no-build` lists stale modules), so the review did not compile the commit: it rests on the
   source text.

## Findings

No finding refutes the axioms. There are four caveats.

### C1. The axioms' docstrings do not argue the new row

All four docstrings still end "No statement changes beyond what `bootOk` and `bootOkR` carry"
(`bootstrapOne.lean`, `bootstrapDist.lean`, `bootstrapUnserved.lean`, `bootstrapRestart.lean`). That sentence
was written for the consistent-index rows. None of them says why, after a successful first start, the caller
holds both directories as `bootFs.restartDir` states them. The argument exists only in
`BootParts.lean`/`bootstrapSnapshot.lean`, and in `bootOk`'s row comment, which names `touchMember.law` and
`bootstrapSnapshot`.

The restart axiom's pre also gains a row (a lend), and its docstring does not mention it.

Suggested fix: add one paragraph to each docstring (the "Checked and consistent" points 1-4 below, in brief).

### C2. `touchMember.law` is still a `?` law, and `dataLeft` inherits its known instance gap

`dataLeft` is stated at the program's file-extension instances (`backend.onFs`). `wal.bootRes`'s
`memberAreasFresh` is at the WAL area's existential instances (`a.ext`), so the law is true only when the two
are the same. This is the gap `BootParts.lean`'s header already records for `bootFs.dirFresh`. The new
conjunct adds no new gap.

On Go, the strengthened post is true. `TouchDirAll(DataDir/member)` (`fileutil.go:49-90`, the `!Exist` branch)
runs `MkdirAll`, then `syncDir(DataDir)` (`OpenDir` and `Fsync`, which change no name), then
`IsDirWriteable(DataDir/member)`, which writes and removes `member/.touch`. It never names
`DataDir/.touch`. `TouchDirAll(DataDir)`'s probe has already removed that file, and `touchData.law` gives
`wal.bootRes` back with every name of the data directory naming nothing.

### C3. The data-directory key is now split for good

The data directory, `member` and `member/snap` share one call key, the data directory's root: `callKey`
follows the root, and `memberAreasFresh` makes `DataDir` a root of its own. After the commit,
`bootstrapSnapshot`'s fresh arm divides the whole key that `TouchDirAll(snap)` gives back:

| Who | Share |
|---|---|
| The snapshot directory's carve (`snapDir_carve`: `backend.fileFree`, `snapFreeAll`, `snapDirOwn`) | 1/2 |
| The member directory's `restartDir` | 1/4 |
| The data directory's `restartDir` (through `osCallPerm_unchild`) | 1/4 |

Before the commit, the carve had all of it. The total is 1.

No Go step after the first start needs the whole key. The whole key is needed only by mkdir, rmdir and the
rename or unlink of a directory (`osAboveInv`'s docstring). What the server does afterwards:

- the snapshotter's and the backend's file creates, renames and removes in `member/snap`;
- `bbolt.Open`, which takes a fraction;
- the restart's `TouchDirAll` of existing directories (`specExisting`), which takes a fraction;
- the restart's `RemoveMatchFile`, which takes a fraction.

So this is no soundness issue. It is a completeness note: a future spec of a path that needs the whole key
(for example `MkdirAll` of a missing `member/snap` at a restart, or a removal of the member directory) would
have to collect the key from both `restartDir`s and the snapshot side.

### C4. An unused interim law's post now claims the row too

`bootstrapLeftContract.law` (`CrashInterim.lean`; no user outside its file) has the post `bootOk`, so it now
claims `srvRestartDirs` as well. That is true of Go for the same reasons: its pre has `dataAreaFresh`, the data
directory empty, and on a WAL left unsaved the Go path discards it before `bootstrapBackend`. This needs
nothing now; it should be noted when the law's T3 restatement is done.

## Checked and consistent

1. **The new claims come from the pre, not from nothing.**
   - `wal.bootRes` holds the data directory whole (`dataAreaFresh`'s body inside `memberAreasFresh`): its key's
     permission at 1 and its names `.except []` at 1, with every name naming nothing.
   - `touchMember.law` sends the key whole to `bootFs.dirFresh(member)`, at the same key, because `member` is
     under the root `DataDir`.
   - It sends the name `member` to `member`'s spine (`osPathS` of a root is pure, `osSpine j [] = ⌜j = j'⌝`),
     and `.touch` to `dataLeft`. The data directory's other names are dropped.
   - `bootstrapSnapshot`'s proof splits the member directory's names into `snap`, `.touch` and the rest
     (`osNames_split`, twice), and its spine 1/2 and 1/2.
   - After `Fs.wp_osSharedAgree` makes `dataLeft`'s roots `R'` equal to `R`, it hands the keys out as in C3.

   Every split is a proved lemma, so no claim is handed out twice. The only unproved producer on the way,
   `touchMember.law`, gives exactly what it takes (C2).
2. **The call permission per key never exceeds 1.**
   - The data-directory key: C3's table, all from `TouchDirAll(snap)`'s whole post.
   - The WAL area's key is a different key. Its root `walAreaOf dd` is under `/tmp/etcd-grove-wal`, not under
     the data base, `RootsOk` keeps roots out of each other's trees, and `memberAreasFresh` gives `d ≠ a.r`.
     So `wal.Create`'s whole `osCallPerm (callKey a.R a.r) 1` (`Spec/.../wal/Create.lean:110`) and the WAL's
     running half (`walAreaHeld`) are of a key that `srvRestartDirs` does not touch.
   - Key `[]` (above the roots) is only `osAboveInv`'s, which is persistent and copied.
3. **`.touch` is free after the start, in a state `restartDir` accepts.**
   - The data directory: `IsDirWriteable(DataDir)` removes `.touch` (`fileutil.go:37-44`), and nothing later in
     the first start writes it (Go, step 4 of Method).
   - The member directory: `IsDirWriteable(member)` removes it, and `bootstrapSnapshot` creates only `snap`.
     `dirFresh`'s `∀ b, h.cur !! b = none` survives the two `restrict`s (`restrictN_none`).
   - Both `restartDir`s take the left disjunct, `⌜hJ.cur !! .touch = none⌝`.
   - The running server writes no name in either directory. With a dedicated WAL directory, the member
     directory holds only `snap`, and `BackendPath` is `member/snap/db`. The only later `IsDirWriteable` on
     them is the restart's (`bootstrap.go:466`), which consumes the member's `restartDir` and gives it back
     (`bootstrapCluster`'s restart post, `Hmprobe`, then `bootFs.restartDir_of_probe`).
4. **Nothing between the lend and the return consumes it.**
   - `bootstrap.wp_proof` lends `dataLeft` only to `bootstrapSnapshot` (`wp_apply hSnapT $$ [Hdf Hdl]`).
   - It frames `HrDirs` through every later call: `NewRoundTripper`, `wal.Exist`, `bootstrapBackend`
     (`bbolt.Open` at the backend file's own fraction, from `fileFree`), `bootstrapCluster`,
     `bootstrapStorage`/`wal.Create` (another key), `Finalize` and `bootstrapRaft`.
   - It gives `HrDirs` to `bootOk_of_parts` (`iexact HrDirs`).
   - In Go, `haveWAL` is false at a first start, so the WAL's `IsDirWriteable` (`bootstrap.go:109`) and
     `removeBackendDurably` do not run.
5. **The dist and unserved variants take the same path.** Their pre is the same `wal.bootRes cfg` (fresh data
   directory, the dedicated WAL directory `srvWalDirOf`) and their post the same `bootOk`.
   - In Go they differ only in `isMemberBootstrapped`'s `GET /members` to the other members, which touches no
     file.
   - `specDist_of_spec` derives the dist statement from `bootstrap.spec`. The unserved statement is
     `bootstrap.spec` with an HTTP frame.
   - The error paths (for example the dist test's data directory that is a file) claim nothing (`err ≠ nil`).
6. **The restart axiom only passes the row through.** The pre and the post both carry `srvRestartDirs`. Both
   cores (`wp_proofRestartBranchAt`, `wp_proofRestartRecoverAt`) consume it through `restartDir_touch` and
   `TouchDirAll(member)`, and get it back from the probes (`restartDir_of_probe`). In Go these are the
   restart's two `TouchDirAll`s and `bootstrapClusterWithWAL`'s `IsDirWriteable(member)`, each of which leaves
   `.touch` naming nothing on success.

## Verdict

**Sound with caveats.** After a successful first start, the real `bootstrap` leaves both directories in
existence with `.touch` naming nothing, and the model's `srvRestartDirs` is carved, through proved lemmas only,
from the fresh data area's whole claim, splitting the data-directory key's permission to a total of exactly 1.
`touchMember.law`'s new conjunct is true of Go (with C2's pre-existing instance gap).

Caveats:
- C1: the docstrings should argue the row.
- C3: the key is now split permanently. Not a soundness issue, but a future whole-key step must gather it.
- C4: an unused law inherits the row.
- The commit was not compiled in this review.
