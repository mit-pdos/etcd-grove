# Bootstrap restart S6: the torn arm, `bootstrapBackend.tornObl` (2026-12-03, #34)

Goal: discharge `bootstrapBackend.tornObl` (`Spec/.../etcdserver/bootstrapBackendRestartAt.lean`,
`bootstrapBackend.specRestartAt walFilesRT`), the one hypothesis (`h_tornObl`, server `Link.lean:3977`) of
`wp_bootstrapCrashContract`. Cut from S5's head `63f87cba34`.

## Handoff (2026-12-03, fourth session)

**Done (branch `s6-torn/2026-12-03`, built on the VM, exit 0):**
- **The fold of P1** (`68755121e8`): `bootstrapBackend.specRestartAt nt Fw Ph Tk`, parametrized as
  `recoverSnapshot.specAt` (premise `nt = false → D ≠ ∅ ∧ DedicatedWALDir = srvWalDirOf DataDir ∧ snapOpensOk`; pre
  `□ Ph DataDir` and the take wand `∀ j, ⌜m0.1 < j ∧ σ.base.index < j⌝ -∗ Tk j -∗ £ 1 -∗ |NC={⊤}=> ∃ Dj Rj,
  snapHeld (snapDBPath … j) Dj Rj ∗ ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = 0⌝ ∨ □ srvCIPair cl j …)`; post: a third
  disjunct, `⌜err = nil ∧ nt = false⌝ ∗ walAreaHeld ∗ walFilesTorn ∗ ∃ bk s, bkl ↦ bk ∗ ⌜σ.base.index < s.1⌝ ∗
  ownSnapCC … s`). One proof, `bootstrapBackend.wp_proofRestartAt` (`bootstrapBackend.lean`); `bootstrapBackend.spec`'s
  restart arm (text unchanged) and `specRestartAt_R` are its instance at `nt`, `walFilesR`, `Ph`/`Tk` trivial;
  `specRestartT` is an abbrev (the instance at `nt` false, `walFilesRT`, the handle, `snapSaved`), proved by
  `wp_proofRestartT`. `bootstrapBackendRestartT.lean` (spec and proof) deleted. `tornObl`'s text is now the instance at
  `nt`, `walFilesRT`, `Ph`/`Tk` trivial: the same meaning (take free, torn post refuted by `nt`). Link entries
  unchanged (the regenerated Link only drops the deleted import).
- **Case 1 preparation** (`aa7d8cc6af`): P5(b)/(d) in `bootstrapCrashContract.kept` (Packet (S6) below);
  `SnapTakeRestart.lean` (defs): `srvImageM_meta` (the image law) and `srvSnapTake` (the take wand from the handle and
  `monoNatAuthOwn γm 1 c`, `c ≤ i + 1`); P4: `bootstrapWALFromSnapshot.specTorn` and `wp_proofTorn` (over
  `openWALFromSnapshot.spec`, by `torn_false`; not linked yet). `kept_of_core` passes the handle on; `snapOpensOk` unused.

- **G9b** (`493e0d0ef2`, approved): `bootstrapWalDirWriteable.spec` over the WAL's pieces at one incarnation;
  `specAt_RT` (the old law) and `specAt_Torn` derived (Packet below; ledger entry).
- **P3 case 1** (`6a971e2a7f`): the core `bootstrap.specRestartBranchAt nt Fw {X} Ph Tk` (premise `nt = false →
  snapOpensOk`; pre `∃ x, □ Ph x DataDir ∗` the take at `Tk x`, for `j` above `i` and the base). The proof handles the
  torn outcome: step 14 by `specAt_Torn`, step 16 by `bootstrapWALFromSnapshot.specTorn` (no return).
  `specRestartBranch` is the instance at `nt`, `walFilesR`, `X = Unit`, trivial `Ph`/`Tk`; `specRestartBranchT` the
  instance at `nt` false, `walFilesRT`, `X` a handle (`Ph` the handle, `Tk` `snapSaved`). `kept_of_core` builds the
  take with `srvSnapTake` from P5(b)'s handle and counter.
- **Case 2 with F2, `tornObl` deleted** (this session's last commit): `bootstrapCrashContract.recover`'s handle carries
  `snapRowB2`'s second case whole (Packet below); `bootstrap.specRestartRecoverAt` generalized as the first case's (no
  new premise: case 2 has `D ≠ ∅` and `snapOpensOk`); the torn outcome to the end is one unhygienic tactic macro,
  `bootRestart_torn_tail`, shared by both cores (not copied); `recover_of_core` builds the take with `srvSnapTake` at
  `k = b = σ.base.index` (the counter `c ≤ σ.b + 1` in both of F2's disjuncts). `bootstrapBackend.tornObl` and the
  Link's `?h_tornObl` are gone: the crash contract (`wp_bootstrapCrashContract`) rests on `recoverSnapshot+T`
  (`tornLaw`), the earlier decided `?` laws, and one new pending entry, `etcdserver_bootstrapWALFromSnapshot+Torn`
  (P4's `specTorn`: proved over `openWALFromSnapshot.spec`, pending in the server Link for the same reason as
  `etcdserver_bootstrapWALFromSnapshot`: its WAL callees are linked in the WAL Link only).

**Next:** link `specTorn` with `bootstrapWALFromSnapshot` once that is linked (the WAL Link's `openWALFromSnapshot`);
nothing of S6's plan is left on this branch.

**Later cases** (images the crash contract does not cover; not started): AR-11's two, `i < bootLen ≤ σ.commit` (the
backend's prefix membership) and `σ.commit < bootLen` (Go's first-start branch after `wal.Discard`), and G12b's
`σ.b < bootLen` in the second case (a snapshot inside the bootstrap batch).

**G12c/G12b** (after the handoff above, same session): the crash contract carries `γ.cl.bootLen = γ.boot.length`
(G12c, provisional) and case 2 `γ.cl.bootLen ≤ σ.b`; `bootClusterImageR.spec` takes `boot.length ≤ uint.nat i`
(G12b). Packet below.

## Packet (S6)

- **P5(d)**, `bootstrapCrashContract.kept`'s premises. Before: `… storage.dbOpensOk ∧ N + 7 + bootWB ≤ …`. After:
  `… storage.dbOpensOk ∧ storage.snapOpensOk ∧ N + 7 + bootWB ≤ …`.
- **P5(b)** with F1, `kept`'s pre. Before: `(∃ γd img Rm, snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm)`.
  After: `(∃ γd γm c, ⌜γ.snapLoc id = some γd ∧ c ≤ uint.nat i + 1⌝ ∗ snapDirInvH (config.snapDirOf cfg.DataDir') γd
  (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗ monoNatAuthOwn γm 1 c)`.
- **G9b** (approved, coordinator-E 7385491003 on #50; its own commit `493e0d0ef2`; ledger entry),
  `bootstrapWalDirWriteable.spec` (the `?` law of step 14). Before: `∀ a id cid σ Hs qp, {{ isPkgInit fileutil ∗
  walFilesRT a id cid σ Hs ∗ walAreaHeld a qp }} IsDirWriteable a.dir {{ err, fmtErrorOkOrNil err ∗ walFilesRT a id
  cid σ Hs ∗ walAreaHeld a qp }}`. After: `∀ a i d qp, {{ isPkgInit fileutil ∗ (walDiskAtI a.dir i d ∗ walNamed a.dir i
  ∗ walUnlockedTok ∗ osCallPerm (callKey a.R a.dir) ½) ∗ walAreaHeld a qp }} IsDirWriteable a.dir {{ err,
  fmtErrorOkOrNil err ∗ (the same pieces) ∗ walAreaHeld a qp }}`: the WAL's pieces at one incarnation, given back.
  `walFilesOpens` did not fit (it requires `d.cut = 0`, which `walFilesTorn` lacks). Derived (proved, Spec file):
  `bootstrapWalDirWriteable.specAt Fw` (the old text at a form `Fw`), `specAt_RT : specAt walFilesRT` (the old law,
  same statement: what the core uses) and `specAt_Torn : specAt walFilesTorn` (incarnation and `walTornI` kept). Why
  true of Go: unchanged (the law's header); the pure facts and `cut = 0` the old text carried play no part in it.
- **F2** (approved, coordinator-E, #50 16:36), `bootstrapCrashContract.recover`'s pre. Before: `(∃ γd img Rm,
  snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm)`. After: `(∃ γd γm c, ⌜γ.snapLoc id = some γd⌝ ∗
  snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
  monoNatAuthOwn γm 1 c ∗ snapSaved γd j ∗ (⌜c ≤ σ.b⌝ ∨ ⌜c = σ.b + 1⌝ ∗ ∃ Ds', backend.fileAt (snapDBPath (snapDirOf
  cfg.DataDir') j) Ds' ∗ □ srvImageM γ.authOn γ j Ds'))`: `snapRowB2`'s second case whole.
- **The cores** (internal specs), `bootstrap.specRestartBranchAt Fw` / `specRestartRecoverAt Fw`. After:
  `… nt Fw {X} Ph Tk`, pre `… ∗ (∃ x : X, □ Ph x DataDir ∗ ∀ j', ⌜i < j' ∧ σ.base.index < j'⌝ -∗ Tk x j' -∗ £ 1 -∗
  |NC={⊤}=> ∃ Dj Rj, snapHeld (snapDBPath … j') Dj Rj ∗ ⌜metaIs Dj (j', metaTermOf Dj)⌝ ∗ (⌜j' = 0⌝ ∨ □ srvCIPair
  γ.cl j' …)) ∗ threadTok`, and (first case only) the premise `nt = false → snapOpensOk`.
- **`tornObl`** deleted (false of Go, unused).
- **G12c** (provisional, coordinator-E, asked on #50; its own commit), `bootstrapCrashContract`'s pure premise, both
  cases. Before (`.kept`): `… γ.cl.bootLen ≤ uint.nat i ∧ 0 < γ.cl.bootLen ∧ bootCfgOk cfg ∧ …`; (`.recover`): `…
  walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ …`. After (`.kept`): `… 0 <
  γ.cl.bootLen ∧ γ.cl.bootLen = γ.boot.length ∧ bootCfgOk cfg ∧ …`; (`.recover`): `… γ.cl.bootLen ≤ σ.commit ∧
  γ.cl.bootLen = γ.boot.length ∧ (σ.b = 0 → …) ∧ …`. The cores (`specRestartBranchAt`, after `0 < γ.cl.bootLen →`;
  `specRestartRecoverAt`, after `metaIs D (i, metaTermOf D) →`) take it as a premise, which `kept_of_core` and
  `recover_of_core` pass. Why: the contract's bootstrap-log bounds are over the cluster (`γ.cl.bootLen`, sealed), the
  image tie `bootClusterImageR` over the server's log (`γ.boot`), and nothing in the contract or the cores related
  them, so G12b's premise could not be passed. True of every reachable state: the crash image's producer has it from
  `srvClusterOk`'s J8b conjunct (`SrvRaftLog.lean:957`), as G13's `0 < bootLen`.
- **G12b** (approved, coordinator-E #50 17:25; found by etcd-grove-03, #50 7386432768; review
  `notes/axiom-review/g12b-clusterimage-bootlen.md`; ledger entry). The `?` law `bootClusterImageR.spec`. Before: `∀ c
  cfg id cid γk boot i L D P ps, γk.c0 = W64 0 → imageRestAt γk boot i L D → (∀ f, …) → srvBootLogOk ps boot → id ∈
  ps → clusterVerLogOk L → P.has … → clusterBuiltR c cfg id cid ⊢ clusterBuiltR c cfg id cid ∗ ⌜clusterImageOk …⌝`.
  After: the same with `boot.length ≤ uint.nat i →` after `imageRestAt γk boot i L D →` (false of Go at `i <
  boot.length`: the image's buckets hold only the first `i` entries' conf changes). `bootstrapCrashContract.recover`'s
  pure premise. Before: `… γ.cl.bootLen ≤ σ.commit ∧ γ.cl.bootLen = γ.boot.length ∧ (σ.b = 0 → …) ∧ …`. After: `…
  γ.cl.bootLen = γ.boot.length ∧ γ.cl.bootLen ≤ σ.b ∧ (σ.b = 0 → …) ∧ …` (and `specRestartRecoverAt`'s tuple, after
  `γ.cl.bootLen ≤ σ.commit`). The cores pass the law `bootLen ≤ i` (`.kept`, AR-11's) and `bootLen ≤ σ.b` (at `j =
  σ.base.index'`), each through G12c's equation.
- **The fold**, `bootstrapBackend.specRestartAt`. Before: `specRestartAt Fw`. After: `specRestartAt nt Fw Ph Tk` (above);
  `tornObl` before `specRestartAt walFilesRT`, after `specRestartAt true walFilesRT (fun _ => True) (fun _ => False)`.

## Handoff (2026-12-03, third session)

**Done (branch `s6-torn/2026-12-03`):**
- **P2**: `recoverSnapshot.specAt nt Fw Ph Tk` (`Spec/.../etcdserver/recoverSnapshot.lean`), one canonical spec:
  `recoverSnapshot.spec := specAt true walFilesR True False` (the Link's `etcdserver_recoverSnapshot` entry unchanged) and
  `recoverSnapshot.specT := ∀ γd img Rm, specAt false walFilesRT (snapDirInvH … γd img Rm) (snapSaved γd)`. Proved once,
  `recoverSnapshot.wp_proofAt` (over `wal.ValidSnapshotEntries.specFilesAt`), with the instances `wp_proof` (over
  `specFilesR`, via `specFilesAt_R`) and `wp_proofT` (over `tornLaw`, via `specFilesAt_T`). The revival wand
  (`∀ p md, ⌜md.Index' = p.1 ∧ m0.1 < p.1 ∧ σ.b < p.1⌝ -∗ Tk p.1 -∗ Rh -∗ £ 1 -∗ |NC={⊤}=> ∃ π1 D1 W1 γd1 R1 K1, …`)
  runs before `RecoverSnapshotBackend` (`wp_auto_lc 1`, `wp_ncfupd`); `Pn` is the caller's (not existential: the
  continuation's `Validate` needs the instance's key facts). Premise `nt = false → beExist ∧ a.dir = srvWalDirOf dd ∧
  snapOpensOk`. `bootstrapBackend.lean`'s call adapted (trivial revival, torn case refuted by `nt`).
- **P1**: `bootstrapBackend.specRestartT` (`Spec/.../bootstrapBackendRestartT.lean`, its own file so that the Link's
  `+RestartT` entry finds it) and its proof
  `bootstrapBackend.wp_proofRestartT` (`Proof/.../bootstrapBackendRestartT.lean`, the restart arm of `bootstrapBackend.lean`
  copied, over `recoverSnapshot.specT`). `tornObl` kept (case 2, pending F2), its docstring says it is false of Go.
  The image law (`img j Dj -∗ metaIs Dj (j, metaTermOf Dj) ∗ (j = 0 ∨ srvCIPair cl j …)`) is a pre conjunct (the core
  derives it from `srvImageM` at P3); the counter is not given back.

**Not done:** P3 (the core taking `specRestartT` for case 1, step 16's torn case by `torn_false`), P5(b)/(d) in
`bootstrapCrashContract.kept`, the re-link of `RestartBranchT` without `h_tornObl`. `etcdserver_bootstrapBackend+RestartT`
is linked (over `etcdserver_recoverSnapshot+T: ?`), used by no result yet.

**Next:** P3 for case 1 needs, beyond the core's proof: the core's pre to carry P5(b)'s handle at `snapRmM γm` with
the counter (`c ≤ i + 1`) and P5(d)'s `snapOpensOk` (contract edits, `bootstrapCrashContract.kept`), `D ≠ ∅` from
`i ≥ bootLen > 0` (the image's meta keys), and the image law from `srvImageM γ.authOn γ` (`dbImage`/`dbImageOn` to
`metaIs`, as `NewServerR.lean`'s second case does inline). The core's proof (`wp_proofRestartBranchAt`, generic in
`Fw` over `specRestartAt Fw`) then needs a variant over `specRestartT` whose step 16 refutes the torn post
(`bootstrapWALFromSnapshot.torn_false`). `bootstrapBackendRestartT.lean` copies `bootstrapBackend.lean`'s restart arm
(about 950 lines); a later cleanup can make the restart arm generic and prove both from it.

## Handoff (2026-12-03, second session)

**Done (branch `s6-torn/2026-12-03`):** this file committed; the corrected (W), the `?` law
`wal.ValidSnapshotEntries.tornLaw` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/ValidSnapshotEntriesTorn.lean`, below,
"(W) corrected"), with its review `notes/axiom-review/tornlaw-vse.md` (no refuting Go run; one model caveat, W1's byte 9);
P4 as the lemma `bootstrapWALFromSnapshot.torn_false` (`RestartSnaps.lean`, defs; from `walReopened_base`, over
`bootstrapWALFromSnapshot.spec`'s post, which the core already holds at step 16).

**Not done:** P5's contract edits, P1's statement, P2 (`recoverSnapshot.specAt`), P1's proof, P3, the Link. The plan for
them, revised for the corrected law, is "Plan after the correction" below; three findings there need a decision before
the statements are written (F1-F3).

## Handoff (2026-12-03, first session)

**Nothing committed. No Lean changed. No build.** This session could not write to the worktree
`.claude/worktrees/s6-torn`: the harness pinned it to another worktree (`bootrestart-s3`, S5's, which is in the land
queue), so this file was drafted outside the repository. Its analysis was read off `63f87cba34`, which is the
head of both worktrees.

**Main finding: `tornObl` as stated is false of Go** ("Inventory", T3), so it cannot be discharged as it stands.
Discharging it needs the statement changes in "Proposed changes" (the coordinator's decision), (W) from
etcd-grove-03, and then the (S) proofs.

**Next:** (0) the coordinator's decision on P1-P5, and (W) sent to etcd-grove-03. (1) `recoverSnapshot.specRT`
and its proof (P2). (2) `bootstrapBackend`'s torn arm over (W) as a hypothesis (P1). (3) The core's branch
(P3/P4). (4) The Link entry `?h_tornObl` replaced.

## Inventory: what `tornObl` needs beyond `bootstrapBackend.spec`'s restart arm

`specRestartAt Fw` is `bootstrapBackend.spec`'s `haveWAL` arm with `Fw` for `walFilesR`. Between `walFilesR` and
`walFilesRT` the only difference is `□ (walTornI a.dir i -∗ False)`, and only one callee uses it:
`recoverSnapshot` (`recoverSnapshot.spec` takes `walFilesR`), through `wal.ValidSnapshotEntries.specFilesR`
(`RestartSnaps.lean`), which refutes VSE's torn disjunct with it. Step by step through `bootstrapBackend`:

| Go step | at `walFilesR` | at `walFilesRT` |
|---|---|---|
| `Exist`, `NewConsistentIndex`, `OpenBackend`, `SetBackend`, `CreateMetaBucket`, defrag, log | no files used | the same |
| `recoverSnapshot` → `ValidSnapshotEntries` | `specFilesR`: the list's newest is `basePair σ` | `specFiles`: `walFilesVS`, whose torn disjunct says the list is **any list** (T1) |
| `newestSnapshotEntry`, build the snapshot | at `basePair σ` | at **any** pair `s` (T1), or none if the list is empty (T2) |
| `RecoverSnapshotBackend` | skip (`σ.b ≤ m0`) or recovery at `σ.b` with the caller's `snapHeld` at `σ.b`; `Panic` excluded by `snapOpensOk` | recovery at `s`: needs `<s>.snap.db` (T4) and `snapOpensOk` (T5); with none, `Panic` (not a safe run) |
| `kvindex < GetIndex()` check, `Size`, `schema.Validate` | as proved | the same at the backend recovered at `s` |
| return | post: snapshot at `σ.base`, `Dn ∈ {D, Ds}` | **Go returns success with the snapshot at `s ≠ σ.base` and `db` replaced by `<s>.snap.db`** (T3) |

- **T1 (W): what the list can be.** VSE has no `default` arm (`wal.go`, `validSnapshotEntries`' loop), so it
  reads on past a `Type`-0 record. Past the history's frames it may accept the torn `Save`'s other frames:
  entries and **its state record**, whose commit then filters the list. Today's spec gives `∃ L, walSnapsAt ps L`
  (the WAL invariant knows only `RestEnc`: each record past the head is of type 0 or some encoding of its type).
- **T2: empty list or none.** Excluded by (W): with nothing purged, `(0, 0)` is the first pair.
- **T3: the dangling revival (reachable).** etcd's raft loop runs `SaveSnap` (WAL `SaveSnapshot`, synced) for a
  received snapshot at index `j > commit`, and then `Save(hs)` with `hs.Commit ≥ j`. If a crash tears that `Save`
  (an entry frame's type byte reads back 0, its state frame intact), VSE reads the state record and keeps `j`. The
  newest pair is then `(j, t) ≠ basePair σ`, `j > (walLastHS Hs).Commit'`, and `RecoverSnapshotBackend` renames
  `<j>.snap.db` onto `db` and returns. `openWALFromSnapshot` then `Fatal`s: `ReadAll` meets the type-0 record, its
  `default` arm's error is not `ErrUnexpectedEOF`, so there is no `Repair`. That `Fatal` is the safe run, but
  `specRestartAt`'s post requires `ownSnapCC bk.snapshot' … some σ.base.index'` and `Dn = D ∨ Dn = Ds` (at
  `σ.b`). Both are false, so **`tornObl` is unprovable as stated**: its post needs a torn outcome (P1).
- **T4 (S): the `.snap.db` at `s`.** `walDanglingValid γ.cl (γ.snapLoc id) Hs` (in `srvCrashImageAt`, not in the
  crash contract) gives, for a snapshot record of `Hs` above the last saved commit, `snapshotValid` and
  `snapSaved γd j`. With the directory's handle at the server's image and removal fact
  (`srvImageM γ.authOn γ`, `monoNatLbOwn γm (·+1)`: `srvCrashImageAt`'s `snapDirKeep`) and the counter's
  authority, `snapDir_take` (`rafthttp/Net.lean:669`) gives `snapHeld (snapDBPath sd j) Dj R'` and
  `□ srvImageM … j Dj` (from which `metaIs`, `srvCIPair j (metaTermOf Dj)` follow, as `NewServerR.lean:380-420`
  uses them for case 2). The crash contract's handle is `∃ γd img Rm`, with nothing tying `γd` to
  `γ.snapLoc id`, no image and no counter, so the contract lacks the input (P5). **Case 2 conflict:** case 2's
  caller has already taken `<σ.b>.snap.db` with the counter sealed inside it (`R'`). A torn case 2 that revives
  `j > σ.b` needs the counter again, so it needs a put-back law of snap's API (P5c), or the take moved into
  `bootstrap`.
- **T5: `snapOpensOk` in case 1.** G5 made case 1's `snapOpensOk` conditional on `m0.1 < σ.base.index'`, which is
  false in case 1. The torn revival recovers in case 1 too, and without it the open's error is a `Panic`.
- **T6 (W) is needed even with P1's weak torn post.** If the list could truly be anything, the newest pair could
  name no saved `.snap.db`, and Go would `Panic` (not just `Fatal`). (W) restricts the newest pair to
  `basePair σ` or a dangling record of `Hs`.
- **Already met:** `openWALFromSnapshot.spec` takes `walFilesSnapT` (newest or torn) and is proved. On a
  return, `walReopened_base` gives `σ.base = s`, so after a torn revival (`s.1 > σ.base.index'`) it cannot
  return. Repair: `Repair.spec` commits `o` unchanged, so the incarnation, and `walTornI`, survive it. The S5
  "(W) item 3" (the post after `Repair`'s truncation) **needs nothing new**.
- **The non-revival torn case is fine as stated:** with (W) and no revived record, the newest pair is
  `basePair σ` and the restart arm's proof is unchanged (with `walFilesRT` given back). `IsDirWriteable` (G9 law)
  and the probes already take `walFilesRT`.

## (W) packet: the request to etcd-grove-03

**Statement.** `Spec/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean`, `wal.ValidSnapshotEntries.spec`,
the post's torn disjunct.

Before:
```
(walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
 WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L)
```
After:
```
(walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
 WalFs.walTornI dir ic ∗ ∃ c : w64,
   ⌜uint.nat (walLastHS (d.H.map WalOpG.toM)).Commit' ≤ uint.nat c⌝ ∗
   walSnapsAt ps (walValidSnapsAt (d.H.map WalOpG.toM) d.cut c))
```
with the new pure definition (`WalDisk.lean`, beside `walValidSnaps`) and its bridge lemma:
```
def walValidSnapsAt (I : WalHist) (k : Nat) (c : w64) : List (w64 × w64) :=
  (if k = 0 then [(W64 0, W64 0)] else []) ++
  (walLive (I.drop k)).filterMap (fun o => match o with
    | .snap m _ => if uint.nat m.Index' ≤ uint.nat c then some (m.Index', m.Term') else none
    | _ => none)
theorem walValidSnaps_eq_at (I : WalHist) (k : Nat) :
  walValidSnaps I k = walValidSnapsAt I k (walLastHS I).Commit' := rfl
```
In words: on a torn incarnation the pairs are the snapshot records **of the history** (`d.H`, live, from `cut`),
filtered by some commit at least the history's last saved one.

**Why Go meets it.**
- `validSnapshotEntries` (`wal.go`) keeps a `SnapshotType` record's pair, and filters at the end by the **last**
  `StateType` record's commit; type-0 records match no arm and are skipped.
- Past the history's frames, the only bytes written are the torn `Save`'s frames. `TailTorn`/`PendStopT` give the
  pending entry run, then the head. Below them the segment holds zeros: preallocated, or `ReadAll`'s `ZeroToEnd`
  plus the fork's `Fdatasync`.
- A crash leaves each byte old (0) or new, so each surviving frame past the head is one of that `Save`'s own
  records, with its own type or 0. `Save` writes entries and one state record and **no snapshot record**:
  `SaveSnapshot` syncs before returning, so its record is in `d.H` or absent.
- Hence every `SnapshotType` record the reader accepts is a record of `d.H`, and the last state record read is
  either the history's last (`c = walLastHS.Commit`) or the torn `Save`'s.
- The torn `Save`'s commit is at least the history's last: raft never lowers `HardState.Commit`. This is the
  WAL's `walCommitMono` extended over the pending `Save` (`rnDurK_save.law`'s premise), if the WAL invariant
  records it.

**What it may cost the WAL** (their call): `RestEnc` → "each record past the head is the pending `Save`'s, its
own type or 0". With W1's `Typ89At`, which allows byte 9 to be any writer type (1..6 but 4), not necessarily the
frame's own, this may need W1's trusted claim on bytes 8-9 sharpened to old-or-new. The evidence is the
zeroed tail above.

**Our uses.**
- `wal.ValidSnapshotEntries.specFiles` (`RestartSnaps.lean`): `walFilesVS`'s torn disjunct gains the same form.
- A new pure lemma (ours): `newest_of_validAt`. If `c ≥ (walLastHS I).Commit'`, `k = 0` and
  `walNewestPair (walValidSnapsAt I 0 c) = some s`, then `s = newest of walValidSnaps I 0`, or `s` is the pair of
  a live record `.snap m al ∈ I` with `(walLastHS I).Commit' < m.Index'`, i.e. a dangling record, which is
  `walDanglingValid`'s domain.
- `recoverSnapshot.specRT` (P2), then `bootstrapBackend`'s torn arm (P1).

## Proposed changes (before/after; none applied: the coordinator's decision)

- **P1, `tornObl`'s statement** (`bootstrapBackendRestartAt.lean`). Before:
  `abbrev bootstrapBackend.tornObl : Prop := bootstrapBackend.specRestartAt walFilesRT`. After: a spec of its own,
  `bootstrapBackend.specRestartT`, built as follows.
  - Its pre is `specRestartAt walFilesRT`'s pre plus P5's inputs (the dangling validity at `Hs`, the directory
    handle at a named `img`/`Rm` with the take's `R`, and `storage.snapOpensOk` when `Hs` has a dangling record).
  - Its success disjunct gains a third case:
    `walFilesTorn a id cid σ Hs ∗ walAreaHeld a qp ∗ ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗
    ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗ ∃ co, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1,
    some s.2, []⟩, []⟩`.
  - The new backend's resources may be dropped: everything after it `Fatal`s or returns an error, and the
    contract's error post is `threadTok` only.
  - `tornObl := bootstrapBackend.specRestartT`.
- **P2, `recoverSnapshot`** (a new spec `recoverSnapshot.specRT` beside `recoverSnapshot.spec`, which stays).
  - Files `walFilesRT` in and out.
  - The recovery wand is quantified over the pair. Before: `∀ md, ⌜md.Index' = σ.base.index'⌝ -∗ recSnapPre …
    π0 …`, with `π0` a fixed binder. After: `∀ md, ⌜md.Index' = σ.base.index' ∨ dangling md Hs⌝ -∗ |==> ∃ π0 Pn D
    W γd R' Kr, ⌜π0.m0.1 = md.Index'⌝ ∗ recSnapPre …`: the new backend's ghost names are allocated inside the
    wand, since the pair is known only after VSE.
  - The post is the current one plus P1's torn case (the recovery at a dangling `s`).
  - `bootstrapBackend.lean:500-640` allocates `πN` before `recoverSnapshot`; the torn arm moves that allocation
    into the wand.
- **P3, the core** (`Spec/.../bootstrapRestartBranch.lean`, `bootstrap.specRestartBranchAt Fw`, hypothesis
  `specRestartAt Fw`). It takes `specRestartT` at `Fw := walFilesRT` (or `specRestartAt` gains P1's disjunct for
  every `Fw`, where `walFilesR` refutes it). In the proof, step 16 branches: the torn case calls P4 and ends in
  `False`.
- **P4, `bootstrapWALFromSnapshot.specTorn`** (new, server-owned; proved, no `?`): pre `isPkgInit ∗ zapLoggerOk ∗
  snapOptCC sp dq so ∗ walFilesSnapT a id cid σ Hs (snapPairOf …) ∗ walAreaHeld a qp ∗ ⌜σ.base ≠ pair⌝` and the
  cfg facts; post `False`. Proof: `openWALFromSnapshot.spec`, then `walReopened_base` contradicts `σ.base ≠
  pair` (Go: `openWALFromSnapshot` is `bootstrapWALFromSnapshot`'s first statement).
- **P5, crash contract conjuncts** (`InvCrashImage.lean`, `bootstrapCrashContract.kept`/`.recover`), each its own
  conjunct; etcd-grove-03's crash image has all of them in `srvCrashImageAt`:
  - (a) `walDanglingValid γ.cl (γ.snapLoc id) Hs`, at the contract's `Hs`. The image has it beside `srvFilesCH`
    at its own `∃ Hs`, so the new `srvFilesRTA` row must share that `Hs`.
  - (b) The handle. Before: `∃ γd img Rm, snapDirInvH (config.snapDirOf dd) γd img Rm`. After: `∃ γd γm c,
    ⌜γ.snapLoc id = some γd⌝ ∗ snapDirInvH (config.snapDirOf dd) γd (srvImageM γ.authOn γ) (fun j =>
    monoNatLbOwn γm (uint.nat j + 1)) ∗ monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (walLastHS Hs).Commit' + 1⌝`. The
    last fact is that the removal counter never passes a dangling index; it is to be checked against
    `snapRowB2`.
  - (c) Case 2: the caller's `snapHeld … σ.b … R'` seals the counter. Either case 2 takes the handle and counter
    instead (the take moved into `bootstrap`), or snap's API gains a put-back-and-retake law, `snapHeld_retake :
    £ 1 -∗ snapDirInvH sd γd img Rm -∗ snapHeld (snapDBPath sd j) D R' -∗ snapSaved γd j' -∗ (R' -∗ Rm j' -∗ False)
    -∗ (R' ==∗ R'' ∗ □ Rm j') -∗ |NC={⊤}=> ∃ D', snapHeld (snapDBPath sd j') D' R'' ∗ □ img j' D'`. That law is
    proved in `rafthttp/Net.lean`, which seals `snapDirInvK`, and is an API change of snap's.
  - (d) Case 1: `storage.snapOpensOk` when `Hs` has a dangling record. This partly reverts G5.

## (W) corrected: the `?` law `wal.ValidSnapshotEntries.tornLaw` (second session, 2026-12-03)

The draft's (W) is false in the model and in Go (the WAL session, `notes/vse-torn-post.md` on `s6-wal/2026-12-03`): past
the synced history there can be several unsynced operations' frames (an unsynced commit-only `Save`, then a whole
`SaveSnapshot` record), so the torn read can return a pair of the pre-crash history that is no record of `d.H`. The
coordinator's correction: state the hypothesis in the server's terms, as what P1 needs.

Before (the draft's (W), a change to `wal.ValidSnapshotEntries.spec`'s torn disjunct):
```
WalFs.walTornI dir ic ∗ ∃ c : w64, ⌜uint.nat (walLastHS (d.H.map WalOpG.toM)).Commit' ≤ uint.nat c⌝ ∗
  walSnapsAt ps (walValidSnapsAt (d.H.map WalOpG.toM) d.cut c)
```
After (a `?` law of the server, at the files level, `ValidSnapshotEntriesTorn.lean`):
```
abbrev wal.ValidSnapshotEntries.tornLaw : Prop :=
  ∀ [go.BasicIntoValInj] lg a id cid σ Hs qp dd γA γB P bl be γd img Rm,
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit wal ∗ zapLoggerOk lg ∗ walFilesRT a id cid σ Hs ∗ walAreaHeld a qp ∗ bootMetaAt γA γB P bl be ∗
      snapDirInvH (config.snapDirOf dd) γd img Rm }}
    wal.ValidSnapshotEntries lg a.dir
  {{ sl err, RET; walAreaHeld a qp ∗
      ((⌜err ≠ nil⌝ ∗ walFilesRT a id cid σ Hs) ∨
       ∃ ps snaps, sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         ((⌜walNewestPair snaps = some (basePair σ)⌝ ∗ walFilesRT a id cid σ Hs) ∨
          ∃ s, ⌜walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            walFilesTorn a id cid σ Hs ∗ (snapSaved γd s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}
```
- **Why the backend alternative**: the apply thread's own snapshots (`server.go`, `(*EtcdServer).snapshot`) have no
  `.snap.db`; `KV().Commit()` puts the backend at their index first, so `recoverSnapshot` keeps the backend there (the
  counterexample's `(10, t)` is such a snapshot). Received snapshots (`raft.go`'s `SaveSnap`) have their `.snap.db`
  saved first (`SaveDBFrom`).
- **Its inputs**: the opened backend's meta reads (`bootMetaAt`, held by `recoverSnapshot` when `beExist`), and the
  snapshot directory's handle at the member's `γd` (P5(b)'s). **P5(a)'s `walDanglingValid … Hs` is not an input**: it
  covers only `Hs`'s records, and the law needs none of it (its `snapSaved` comes from the law itself). So P5(a) is
  dropped from the plan; the crash image need not give it to the contract.
- **What discharges it**: the WAL's torn post over the pre-crash history `H0`, W1's byte-9 claim sharpened to
  old-or-new, and the server's facts on `H0`'s snapshot records (`notes/axiom-review/tornlaw-vse.md`).
- **`walValidSnapsAt`, `newest_of_validAt`**: not written (the corrected law needs neither).

## Plan after the correction (second session)

- **P2, `recoverSnapshot.specAt Fw Ph Tk`** (`recoverSnapshot.spec := specAt walFilesR True (fun _ => False)`, the
  instance; its proof `wp_proofAt`, generic): files form `Fw` (`walFilesOpens`-like premise), a persistent input `Ph`
  for the VSE law (the handle; `True` at `walFilesR`) and the revival's token `Tk j` (`snapSaved γd j`; `False` at
  `walFilesR`), over a files-level VSE hypothesis `specFilesAt Fw Ph Tk` (at `walFilesR` from the proved spec, at
  `walFilesRT` from `tornLaw`). The revival's wand: `∀ s md, ⌜md.Index' = s.1 ∧ γA.m0.1 < s.1⌝ -∗ Tk s.1 -∗ £ 1 -∗
  |NC={⊤}=> ∃ π0 Pn D W γd R' Kr, ⌜π0.m0.1 = s.1⌝ ∗ (slot -∗ Rh -∗ recSnapPre … md … π0 …)`: the update (the take,
  `snapDir_take`, and the new names' allocation) runs before `RecoverSnapshotBackend`, in the proof's WP (with
  `wp_auto_lc 1`'s credit and `wp_ncfupd`), since `RecoverSnapshotBackend`'s wand is not an update. The post's torn
  case: `walFilesTorn`, `s` with `σ.base.index' < s.1`, and the skip/recovery at `s` with existential names.
  `recoverSnapshot` needs `beExist` on the torn path (the law's `bootMetaAt`): a premise `¬nt → beExist` (true of both
  contract cases: case 1 `i ≥ bootLen > 0`, case 2 G7's `D ≠ ∅`).
- **P1's proof**: `bootstrapBackend`'s restart arm generic in the same way; the revival's wand built from
  `snapDir_take` (handle, `snapSaved`, the counter's `snapRmM_take`), the new names allocated at the taken `Dj`'s meta
  keys (`srvImageM γ.authOn γ j Dj`: `metaIs`, `srvCIPair`, as `NewServerR.lean:380-420`).
- **F1 (P5(b)'s counter bound is too weak).** The draft's `c ≤ commit + 1` does not give the take at a revived `s`
  with `s.1 = commit` (the counterexample's case, `(10, t)` at commit 10), where `snapRmM_take` needs `c ≤ s.1`. What the
  take needs, at a recovery (`m0.1 < s.1`, `σ.b < s.1`), is `c ≤ max(i, σ.b) + 1`, which `snapRowB2` gives (case 1:
  `c ≤ i + 1`; case 2: `c ≤ σ.b + 1`). Proposed: P5(b)'s last conjunct `⌜c ≤ uint.nat i + 1⌝` in case 1 and `⌜c ≤ σ.b
  + 1⌝` in case 2.
- **F2 (P5(c) and `snapRowB2`'s second subcase).** Case 2's `snapRowB2` has two subcases: `c ≤ σ.b` (the `.snap.db` in
  the directory: the take) and `c = σ.b + 1` with the file outside the directory (`fileAt … ∗ □ srvImageM`, sealed by
  `snapHeld_intro`: `NewServerR.lean:380-420`). Moving the take into `bootstrap` (P5(c)) moves both: case 2's contract
  would take `snapRowB2`'s disjunction (with the handle and the counter), not only "the handle and the counter". In the
  second subcase a torn revival at `s > σ.b` takes `<s>.snap.db` with the counter at `σ.b + 1 ≤ s.1`: fine.
- **F3 (P1's torn case at `σ.base.index' < s.1`)** stands with the law (the law gives it); P4's lemma needs only `s ≠
  basePair σ`.
