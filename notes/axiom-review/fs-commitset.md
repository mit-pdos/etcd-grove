# H58: non-author review of i88w-live's definition changes reaching axioms

Branch `i88w-live/2026-12-06`, head f76ecbbae6, worktree /shared/etcd-grove-wt/i88w-live. Diffs are
`git diff origin/lean...HEAD` (merge-base diff). A two-dot diff against origin/lean also shows
Falloc/FilteredSem/AdequacyS hunks, but those come from lean having moved on, not from this branch.
Axiom list: h57/nomention-lead.txt (38 lines, 37 axioms; defrag shows up three times).
Read-only review. No build was run: the line numbers below are from the worktree.

## Overall verdict: SURVIVES. No axiom becomes unsound.

- Group A (36 axioms reaching `Fs.commitRes` only): meaning **unchanged**. Their only route to
  `commitRes` is the file extension's state interpretation, which the framework owns. Each step
  preserves the new part, and no axiom can name it. They neither claim more nor claim less of the code.
- Group B (`bbolt_etcdapi.server.defrag.wp_proof`): `dbNameCrash` is **weaker**: old implies new
  (take X=[]), and new with X=[] is equivalent to old. It sits inside `srvCtx`'s invariant, so it is both
  assumed and re-established, and polarity does not settle the question in Lean. The axiom
  **stays true** of the real code: defrag only carries `dbNameCrash` from one phase to the next (with
  the same n and X), and builds the final one from `syncDir`'s commit with X=[], which is the old form.

## 1. The `commitRes` change itself

- New definition: GooseLang/Ext/Fs/Ghost.lean:1081-1084.
  `commitRes = ∃ c C, ⌜∀y<c, committed y⌝ ∗ ⌜∀ y∈C, committed y⌝ ∗ gCommit c ∗ gAuth γcs C ∗ [∗map] frags`.
  This is the old commitRes plus `Extra(st) := ∃C, ⌜dom C ⊆ committed st⌝ ∗ gAuth γcs C ∗ □frags`.
  New implies old by dropping Extra. Old implies new once γcs is allocated (C=∅).
- Allocation: `os_local_init` allocates a fresh γcs with C=∅ (Ghost.lean:1616, 1648-1657). Every
  generation, including each post-crash one, goes through it (CrashTok.lean:362, inside
  `os_local_crash`). **γcs and C are reallocated per generation.**
- Preservation by steps: `commitRes_grow` (Ghost.lean:1086-1092) carries C along any `CommitGrows`
  step (CommitMono.lean:17; `fsStep_commitGrows` at CommitMono.lean:225; unchanged on this branch, and
  the `committed`/`commitCreated` semantics is already on lean, Impl.lean:744,1053). Every existing step
  proof keeps calling it (TreeShared*.lean). Only `commitRes_commit` (TreeCommit.lean:105) grows C, and
  only with an x for which `st.fs.committed x` already holds.
- Crash: the old generation's commitRes is kept in `crashShared` (CrashTok.lean:170-175) **about the
  crashed state `st`**, which is frozen. It never refers to the new state `st'`, whose log restarts
  empty (`V' = (st'.fs.treeDur, [])`, CrashTok.lean:183-196). C is never renumbered against a new log:
  `dom C ⊆ committed st` and `committed y → S y` (crashShared's pure part) together give "every
  osCommitted x is kept by the crash". `crashRest_regionX'` (TreeSharedCrash.lean:129) uses exactly
  that, through `commitSet_lookups`. Old-generation `osCommitted` facts are about γcs of `gooseOsGS L`.
  The new generation's L' has a freshly allocated γcs, so a stale frag cannot be validated against the
  new authority.
- `RegionCrashedX` (NamesGhost.lean:125-132) and `regionCrashedX_of_cut` (CrashRegion.lean:101) are
  proved statements and add no trust.

## 2. Group A: 36 axioms reaching `Fs.commitRes` (all except defrag)

EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}, auth.NewAuthStore, backend.newBoltLoggerZap,
bootstrap.{wp_proofOne,wp_proofRestart,wp_proofUnserved,wp_proof_dist}, etcd_dist.* (18),
http.{ClientGet_ok,CloseIdleConnections_ok}, leasehttp.ClientDo, snap.Snapshotter.{DBFilePath,
ReleaseSnapDBs,SaveDBFrom}, transport.NewTimeoutTransport.

- **Where commitRes sits**: in none of their pre- or postconditions. They reach it only through the
  instance chain `fs_interp.localCtx = osLocalCtx` (Ghost.lean:1719-1724, 1693) → `osCtx` (1401) →
  `treeCtx` (1229) → `commitRes`. Their statements name `fs_interp` through the `HasExt fsExt`
  instance, either as a binder or inside `backend.FsCtx.has : @HasExt … fsExt S fs_interp`
  (Proof/go_etcd_io/etcd/server/v3/storage/backend/InvBbolt.lean:153-157), which `onFs` (:198) and
  `isPkgInit` reach. Examples: `snap.Snapshotter.DBFilePath.spec`
  (Spec/.../snap/Snapshotter__DBFilePath.lean:46, over `backend.onFs (nameAtFQH …)`),
  `backend.newBoltLoggerZap.spec` and `bootstrap.specDist`, which only reach it through `isPkgInit` and
  the like. None mentions `osCommitted`, `γcs` or `crashRest`/`crashShared`: h57's nomention, whose
  target set includes `Fs.osCommitted`, lists osCommitted only for defrag, and the only Spec file
  mentioning crashRest is Spec/go_etcd_io/bbolt/ApiCrash.lean, whose crashRest statements are theorems.
- **Direction**: unchanged. The new state interpretation is the old one plus Extra(σ):
  1. Extra is stable under every step: fs steps by `CommitGrows`, other steps because the fs state is
     unchanged.
  2. Extra can be allocated at each generation's start and is kept per generation at a crash, as in §1.
  3. Its authority lives only in the state interpretation, and its fragments are persistent and named
     by no group-A axiom.

  So any program whose triple holds over the old state interpretation also has it over the new one:
  frame Extra through each step of the WP unfolding, which is the standard argument for a
  state-interpretation extension that every step keeps and no one shares. The converse holds by
  dropping Extra. The axioms neither gain nor lose obligations. **Survives, unchanged.**
- Caveat: this argument is metatheoretic (the WP is generic in the state interpretation); no Lean
  theorem says "old WP implies new WP". It rests on `fsStep_commitGrows` covering every fs step, which
  it does by its statement. The Fsync-commits-create semantics (`commitCreated`, still pending the user's
  review of `examples/osfs/semantics/meta_file_fsync.go` according to FsyncCommit.lean's header) was
  already on lean and is not changed here.

## 3. Group B: `bbolt_etcdapi.server.defrag.wp_proof`

- Definition, Proof/.../examples/bbolt/etcdapi/SrvInv.lean:277-279:
  old `∃n, osCommitLb n ∗ ⌜∀K, (∀xe∈h.ents, xe.1<n → K xe.1) → P(valAfter K)⌝`;
  new `∃n X, osCommitLb n ∗ [∗list] x∈X, osCommitted x ∗ ⌜∀K, (∀xe, xe.1<n ∨ xe.1∈X → K xe.1) → P(..)⌝`.
- **X=[] is equivalent to old**: `xe.1<n ∨ xe.1∈[]` is the same as `xe.1<n`, so old implies new with X=[] (as
  Start.lean:250 and srvCrash_law_holds at SrvLaws.lean:~1669 do). **New does not imply old** for X≠[]:
  K's premise is stronger, so the pure promise is weaker. The new form is a weaker logical
  proposition. It is still sound as a crash promise only because `osCommitted x` makes every crash
  keep x (§1, `crashRest_regionX'`).
- **Where defrag meets it**: spec Spec/.../bbolt/etcdapi/server__defrag.lean:50-58. The pre has
  `srvMu s g sn`, which reaches `srvMuR` → `srvShare` → `srvGenCtx` → `srvCtx g sn` (SrvDefs.lean:168-
  193) = `inv srvN (srvInv g sn)` (SrvInv.lean:337). Inside it, `dbNameCrash` is in every phase
  (`srvRec` :284-290 for live/lent, `srvPhase` :304-316 for boot/opening/closed). The post
  (`levelTok 1 ∗ code`) does not mention it. It also reaches `Fs.commitRes` through the Fs instances,
  as group A does.
- **Polarity**: the change is inside an invariant, so defrag both reads it (when it opens srvCtx, it
  now learns less) and writes it (when it closes, it owes less). In Lean the new triple neither
  implies nor is implied by the old one.
- **Truth for the real code** (what W5 must prove): defrag (a) goes `live c → lent c` keeping
  `srvRec` as is; (b) goes to `closed evs h'` with I = {old, copy} after the rename, deriving
  `dbNameCrash j h' (∃i∈I …)` from the one it read with **the same n and X**. A K that keeps n and X
  on h'.ents keeps them on h.ents, then split on whether K keeps the rename entry. That is the
  `dbNameCrash_mono`/`_create` style (SrvLaws.lean:950-976), which is parametric in X; (c) after
  `syncDir` (DirSync: `commitRes_commitAll`, TreeCommit.lean:51, `osCommitLb` of the log's length),
  builds the new `live c'` promise with X=[], which is the old form. It never needs the old,
  X-free strength of what it read. Every crash in the middle is handled by `srvCrash.law`, which is
  proved (`srvCrash_law_holds`, SrvLaws.lean:1596; `dbName_crash` at :1333 now uses
  `crashRest_regionX'`). The new generation gets X=[] (no stale X crosses generations, since srvCtx is
  per g). **Survives**: the axiom moves toward an easier invariant to keep, and nothing it relies on
  is lost. R1-R7 are unaffected, and no new W5 obligation arises beyond carrying X unchanged in (b).
- Also on the branch and proved, with no axiom: `dbNameCrash_created` (SrvLaws.lean:980),
  `srvBoot_nameCrash` and `srvOpened_law_holds` (the new `srvOpened.law`, SrvInv.lean:~468).

## Per-group one-liners
- A (36 axioms, commitRes via fs_interp): unchanged meaning (state interpretation extended by a ghost
  that every step keeps and no axiom names); survives.
- B (defrag): dbNameCrash weaker (old ⇒ new, X=[] ⇔ old), inside srvCtx in pre and when restored;
  stays true for the real code; survives.
