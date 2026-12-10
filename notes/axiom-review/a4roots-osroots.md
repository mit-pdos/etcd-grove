# Non-author review: `robust-a4roots/2026-12-10` @ `94d1508b46` (OsGS.roots, `osSharedInv`'s `roots = R`)

Reviewer: fresh non-author agent, 2026-12-10. Read-only: no build, no Lean run and no Go run. The view below was
formed before I read the author's `E-post.md`. A comparison with it is at the end.

**Verdict: all 37 SURVIVE. No axiom is FALSE and none is DOUBT.** None of the 37 can hand a client an
`osSharedInv R` with `roots = R` false of the real run. Four (`bootstrap.*`) literally claim more and one
(`snap.Snapshotter.DBFilePath`) literally claims more by framing. All the others claim the same or less.

## The change (diff l2 `5898e06371`..`94d1508b46`, 12 files)

- `GooseLang/Ext/Fs/Ghost.lean`: `OsGS` gains `roots : Roots`. `os_local_init` sets it to `st.fs.roots`.
  `osSwitchKitG hL R V`'s pure conjunct becomes `(RootsOk R ∧ hL.roots = R) ∧ NamesCoh …`, and `os_local_init`
  proves it by `rfl`.
- `TreeSharedRes.lean`: `osSharedInv R`'s body gets the same conjunct at `gooseOsGS`. `osSwitchKit_open`'s
  `inv_alloc` body matches it, and so does `osSharedBody_timeless` in `TreeSharedSwitch.lean`. New: `osRoots R :=
  ⌜gooseOsGS.roots = R⌝` (persistent, timeless) and `osRoots_agree`.
- `TreeSharedRoots.lean`: `osSharedInv_roots` (opens the invariant) and `osRoots_treeCtx`. `PathAgree.lean`:
  `osPathS_agree_roots`.
- Fallout: `hcoh.1` becomes `hcoh.1.1`; two hand-built dummy `OsGS` values get `[]`
  (`Hraft/.../StartCrash.lean` `anyLocalFs`, `examples/k8s/dist/LocalDummy.lean`).
- `robust/LendRoots.lean`: new defs-tier lemmas (theorems only).
- Not touched: `Impl.lean`, `treeCtx`/`osCtx`/`osLocalCtx` (the state interpretation), `crashRest`/`treeLeft`,
  `os_local_crash`.
- No `axiom` and no `sorry` added. No axiom's text mentions `osSharedInv`, `osSwitchKitG`, `osRoots` or `.roots`
  directly; grep over `Spec/`/`Proof/` and the parts. Every reach goes through definitions.

## 1. Listing the 37 (method)

- There is no `.lake/tcb.json` for the branch on tundra: the author's run is on the VM. The newest local one,
  `land-queue`, Dec 7, predates l2 and has no `dh`/`mentions` data.
- So the list is the author's `moved.txt`: the `tcb-report --check` CHANGED rows, i.e. the axioms whose deep
  fingerprint (`dfp`) moved. I accepted that list as the candidate set and checked it independently three ways:
  1. **Completeness.** The `dfp` is a hash over every local constant an axiom's meaning reaches, so an axiom whose
     statement reaches `osSharedInv`, `osSwitchKitG` or `OsGS` must move. An axiom that did not move cannot reach
     the change. So the 37 are a superset of the affected axioms.
  2. **Text closure.** A grep closure over the branch's sources (decl-level, names resolved by suffix; my scripts
     `clos3.py`/`clos4.py` in the session scratchpad) puts all 37 in the closure of `osSharedInv`/`osSwitchKitG`.
     This closure over-approximates heavily (record type names such as `KVNames`, `AEnv` and `Names` chain into
     everything), so it settles membership, not the precise path.
  3. **Reading.** For each axiom I read its statement (spec file) and the predicates that carry the reach.
- What my reading finds (it refines the author's "all 37 reach `gooseOsGS` and `osSharedInv`"): the 37 fall in
  three groups.
  - **(E) Env only:** they reach `OsGS` only through `.env`. The chain is `httpProtoAt` → `proxyOk` →
    `noProxyEnv` → `Fs.EnvAll` → `fsEnv` = `gooseOsGS.env`, or `theFs`/`FsCtx`/`fs_interp`, or a package
    initializer. The new field is read by nothing they name.
  - **(P) Premise only:** `osSharedInv` occurs, inside invariants or persistent handles, only in their premises.
  - **(M) Post too:** `osSharedInv` also occurs in their posts.

## 2./4. Classification and verdicts

| # | axiom | reach (how) | claims | verdict |
|---|---|---|---|---|
| 1 | `http.NewRequest_ok` | (E) HTTP boundary vocabulary (`Proto`/`HttpNet`); no `osSharedInv` in text | same | SURVIVES |
| 2 | `http.ClientGet_ok` | (E) `httpProtoAt … ∗ proxyOk` → `EnvAll` → `OsGS.env` | same | SURVIVES |
| 3 | `http.CloseIdleConnections_ok` | (E) `HttpNet`/`roundTripperOk` → `proxyOk` → `env` | same | SURVIVES |
| 4 | `transport.NewTimeoutTransport.wp_proof` | (E) post `□ ∀ H, roundTripperOk H tr` → `env` | same | SURVIVES |
| 5 | `leasehttp.ClientDo.wp_proof` | (E) `roundTripperOk`, `httpProtoAt` (pre) → `env` | same | SURVIVES |
| 6 | `types.NewURLs.wp_proof` | (E/P) only through `isPkgInit` (pre); the post is slices and pure facts | same | SURVIVES |
| 7 | `backend.newBoltLoggerZap.wp_proof` | (E) post `boltLogger l` → `theFs`/`FsCtx`/`fs_interp` (the `OsGS` type), not `osSharedInv` | same | SURVIVES |
| 8 | `snap.Snapshotter.SaveDBFrom.wp_proof` | (P) `snapDirInvH` (pre, persistent invariant: `snapDirInvK` → `snapDirOwnAt` → `osSharedInv`); post `Src`, `snapSaved` (a ghost-map element) | less | SURVIVES |
| 9 | `snap.Snapshotter.ReleaseSnapDBs.wp_proof` | (P) `snapDirInvH` (pre only) | less | SURVIVES |
| 10 | `snap.Snapshotter.DBFilePath.wp_proof` | (M) `backend.onFs (nameAtFQH …)` in pre and post, the **same term** (`∃ R, osSharedInv R ∗ …` inside) | literally more; framed | SURVIVES |
| 11 | `auth.NewAuthStore.wp_proof` | (P) `isBackend` (pre, persistent); `bOpen`/`plHook` in pre and post at the same arguments | same | SURVIVES |
| 12 | `EtcdServer.leaseTimeToLive.wp_proof` | (P) `isServerReqM`/`isServerReadM`/`srvLessorRd` (pre, persistent); post: lease facts | less/same | SURVIVES |
| 13 | `EtcdServer.monitorStorageVersion.wp_proof` | (P) server handles in pre; post `ownToks r 1 ∗ levelTok 1` | less | SURVIVES |
| 14 | `EtcdServer.rangeStream.wp_proof` | (P) server handles in pre; post `mvccReaders`, `srvLgReader` (given back) | same | SURVIVES |
| 15 | `bootstrap.wp_proofOne` | (M) pre `wal.bootRes` → `memberAreasFresh` (`∃ R, osSharedInv R …`); post `bootOk` (`∃ h : WalH, walAreaHeld h.toWalA …`, the backend's and snapshots' file claims, each `∃ R, osSharedInv R ∗ …`) | more | SURVIVES |
| 16 | `bootstrap.wp_proofUnserved` | (M) as #15 (`wal.bootRes` → `bootOk`) | more | SURVIVES |
| 17 | `bootstrap.wp_proof_dist` | (M) pre `wal.bootResLeftD` → `memberAreasLeft` → `dataAreaLeftA`; post `bootOk` | more | SURVIVES |
| 18 | `bootstrap.wp_proofRestart` | (M) `bootstrapRestartContract`: pre `srvFilesRTA … a`, `walAreaHeld a qp` (`a.R`); post `bootOkR …`, `snapDirInvH` | more | SURVIVES |
| 19-37 | `etcd_dist.{NewPeerHandler,RequestProgress,Serve,Watch}_dist`, `etcd_dist.authd.{Auth_AuthEnable,Auth_RoleAdd,Auth_RoleGrantPermission,Auth_UserAdd,Auth_UserGrantRole,KV_DeleteOn,KV_GetOn,KV_PutOn,Lease_GrantOn,Lease_LeasesOn,Lease_RevokeOn,Lease_TimeToLiveOn,New_user,Txn_CommitOn,WatchOn}_dist` (19) | (P) the cluster view `Γ`/`WEnv`/`AEnv` and the client and server handles in pre (persistent; through members' backend and WAL invariants, e.g. `memW` → `memCore` → `bkKeep` → `bPath` → `nameAtF`); posts are protocol witnesses over `Γ` (`adminRepliedD`, `writeCheckedD`, `readCheckedD`, `watchCheckedD`, `servedBy`, `leaseCheckD`, `isSpsc …`), which refer to the premise's invariants by name and allocate no shared invariant. `NewPeerHandler_dist`'s `handlerOk … srvLgReader` and `Serve_dist`'s `True` likewise | same (premise stronger: less) | SURVIVES |

`osSwitchKitG` is reached by none of the 37 statements. Its only users are `treeStart` (`osStart`/`osLocalStart`,
the extension's start resources) and `crashRest`'s `treeLeft`, all inside the extension's proved ghost theory.

## 3. Attacking the "more" rows (#10, #15-#18)

The question: can a Go program that calls one of these functions get, from the post, an `osSharedInv R` with
`gooseOsGS.roots = R` false of the real run? I checked each of the following and found no counterexample.

- **Where an `osSharedInv` can come from.** The body needs the whole `γs` element `(R, Vs)` at fraction 1. Only the
  start kit `osSwitchKitG` has it, and `osSwitchKit_open` is the only allocation of an `osShN` invariant (grep).
  The kit's `roots = R` is proved by `rfl` in `os_local_init`. So every `osSharedInv` the logic can produce
  satisfies the new conjunct.
  - A faithful proof of a "more" axiom therefore reuses a premise's invariant at the same `R`: `memberAreasFresh`,
    `memberAreasLeft`, `srvFilesRTA`/`walAreaHeld a`, `nameAtFQH`. In every post, the `R` inside is
    existentially bound (`bootOkK`: `∃ h : WalH, … walAreaHeld h.toWalA`; `nameAtF`/`fileFreeF`/`nameAtFQH`:
    `∃ (R : Roots) …`) or the premise's own (`a.R`, with `a` universally quantified and `walAreaHeld a` in the
    pre).
  - No axiom quantifies `R` freely and returns `osSharedInv R` without a premise at that `R`. I grepped every
    `osSharedInv <arg>` in definitions: the arguments are bound variables or record fields (`a.R`, `c.R`, `h.R`,
    `g.R`, `fl.fR`, …), always of a record that a premise or an existential supplies.
- **Roots other than the generation's start roots.** No step writes `FsState.roots`: every `Impl.lean` update is
  `{ st.fs with … }` without `roots`; only the initial states in `Start.lean`/`Tests.lean` set it. Before this
  change, too, `osSharedInv R ∗ treeCtx st` gave `R = st.fs.roots` at any step (`treeCtx_roots`, by `γs`
  agreement), and two shared invariants agree on `R` (`wp_osSharedAgree`).
  - So a post that handed back `osSharedInv R'` with `R'` other than the real roots was already refutable
    before the change. The new conjunct makes no new such post false.
- **After a crash.** `MachineCrash` keeps `st'.fs.roots = st.fs.roots`. `os_local_crash` allocates the new
  generation by `os_local_init hPre st'`, so `hL'.roots = st'.fs.roots = st.fs.roots = hL.roots`.
  - An old generation's `osSharedInv (L := L_old) R` stays true, with the same roots. A new one's is at the same
    `R` (`crashRest`'s `treeLeft hL' st.fs.roots`).
  - `bootstrap.wp_proofRestart`'s files (`srvFilesRTA`, `walAreaHeld a`) come from the crash contract at the new
    generation and are handed back at the same `a`.
- **chroot, mounts, a restart with a different data directory.** The extension has no chroot or mount operation
  (`Impl.lean`'s `FsStep`), and a Go program that calls `syscall.Chroot` has no model step.
  - The environment hypothesis (`Impl.lean` header) already requires fixed roots, "no root's ancestor resolves
    (through a symlink or a mount) into another root's tree", and "the roots and their ancestors are existing
    directories throughout".
  - `MachineCrash` fixes roots across restarts. So a deployment that remounts a root, or restarts etcd on
    another `--data-dir` as the same root, violates the same pre-existing adequacy assumptions it violated before.
    The change adds no new assumption: `OsGS.roots` is ghost, a copy of `st.fs.roots`.
- **Two registrations of `fsExt`.** `walAreaHeld`/`dataAreaLeftA` evaluate `osSharedInv` under `a.ext`/`a.has`,
  the WAL area's own `HasExt`, and `gooseOsGS = extLocalGS fsExt` depends on it.
  - Each registration's `OsGS` comes from its own `os_local_init`, at its own state, so its `roots` is its own
    state's.
  - A single predicate never mixes registrations: the `γs` agreement and the `roots` conjunct are at the same
    `gooseOsGS`.
- **The dummy `OsGS` values (`roots := []`).** `localDummy` (k8s) instantiates the global-only start lemmas, and
  `anyLocalFs` (hraft) converts shares to each machine's heap by `with_unfolding_all exact .rfl`, which would fail
  if a share mentioned the local `OsGS`.
  - None of the 37 axioms' "more" posts can fire at a dummy: their premises (`memberAreasFresh`, file claims,
    `walAreaHeld`) are themselves only obtainable from a real generation's start kit.
  - The conversions are `rfl`-checked theorems, not axioms.
  - Cosmetic: a future axiom instantiated at a dummy that minted `osSharedInv` would now be refutable there. That
    is the right direction, since such an axiom would be unfounded anyway.

## Comparison with the author's write-up (read after the above)

I agree with the conclusion and the core argument. The argument: the only allocation is from the kit, the kit
carries `rfl`; `treeCtx_roots` and `wp_osSharedAgree` already pinned `R` to `st.fs.roots`; and roots are fixed
across steps and crashes. Two small corrections:

1. The polarity table names `SaveDBFrom` and `ReleaseSnapDBs` as returning `nameAtFQH`/`fileFreeDurF` in their
   posts. Their posts carry no such claim: `osSharedInv` reaches them only through the persistent `snapDirInvH`
   in the pre (claims less). The post-position axioms are `DBFilePath` (framed) and the four `bootstrap.*`.
2. "All 37 reach `gooseOsGS` and `osSharedInv`" is the `dh`-graph fact. At the level of what the statements say,
   at least 7 (#1-#7) see `OsGS` only through `.env` (`EnvAll`/`fsEnv`, `fs_interp`) or a package initializer.
   They are trivially "same", whatever the graph's node-level reach says.

Neither changes a verdict.

## Draft row for `notes/axiom-review/README.md` (not committed)

```
| [a4roots-osroots](../../../tmp/etcd-grove-d4/a4roots/REVIEW-nonauthor.md) | definitions reaching axioms on `robust-a4roots/2026-12-10` (`94d1508b46`; #92 item 1, M′ step A4): `OsGS` gains `roots` (ghost, `os_local_init`'s `st.fs.roots`), `osSharedInv R` and the start kit `osSwitchKitG` gain `gooseOsGS.roots = R`, new `osRoots`; `Impl`, the state interpretation and the crash definitions unchanged; reached by the 37 re-fingerprinted axioms (`bootstrap.*` (4), `snap.Snapshotter.{DBFilePath,SaveDBFrom,ReleaseSnapDBs}`, `auth.NewAuthStore`, `EtcdServer.{leaseTimeToLive,monitorStorageVersion,rangeStream}`, `etcd_dist.*` (19), `http.{NewRequest,ClientGet,CloseIdleConnections}_ok`, `leasehttp.ClientDo`, `transport.NewTimeoutTransport`, `types.NewURLs`, `backend.newBoltLoggerZap`) | **all 37 survive** (2026-12-10, fresh non-author review; reading only, no build): 7 see `OsGS` only through `.env` (same); 25 hold `osSharedInv` only in premises (same or less); `DBFilePath` (framed) and the four `bootstrap.*` claim more and it is true: the only `osShN` allocation is `osSwitchKit_open` from the kit, whose `roots = R` is `rfl` at `os_local_init` (first start and `os_local_crash`); no step writes `FsState.roots`, `MachineCrash` keeps it, and `treeCtx_roots`/`wp_osSharedAgree` already tied every `osSharedInv R` to `st.fs.roots`; every post's `R` is existential or a premise's (`a.R`); chroot/mount/data-dir moves are excluded by the pre-existing environment hypotheses; minor: the author's table puts `SaveDBFrom`/`ReleaseSnapDBs` in post position (they are premise-only) |
```
