# Raft's boot-pending follower state (raft-bootpend, 2026-12-04)

Branch `raft-bootpend/2026-12-04` (session 94365971, for etcd-grove-03's crash line; #50 7410792981,
7410821361, 7410861127, 7411072702). Plan and probe: `notes/etcd-crash-pm.md` §1, §5 and
`notes/etcd-crash-pm-r0.md` on `etcd-crash-pm/2026-12-04`. The ledger entry (2026-12-04, "raft's restart
and `node.ApplyConfChange` cannot express a restart part-way through the bootstrap log") has the texts.

## START HERE

- **Stage 1 (texts): done and approved** (coordinator-E, #50 7411072702). The three specs are generalized
  in place, with no variants. The new API vocabulary: `Cluster.bootVoters` (sealed, `InvNode.lean`), and
  `bootPfx`, `bootPend`, `confView` (`InvNodeRule.lean`).
  - `RestartNode.spec` and `NewRawNode.restartSpec` take `confView γ a m` in place of `confAt γ a m`.
  - `node.ApplyConfChange.spec` takes `(confAt γ k v.membership ∗ ⌜applyChange o' v.membership = some m'⌝) ∨
    (⌜v.applied = k ∧ bootPend γ k v.membership ∧ m' = bootPfx γ (k+1)⌝ ∗ (⌜k+1 < γ.bootLen⌝ ∨ confAt γ (k+1) m'))`.
  - `nodeConfig`'s tie is `confView`. `nodeConfig_confAt` takes `γ.bootLen ≤ v.applied`. The general law
    is `nodeConfig_confView`.
- **Open: item 4 is etcd-grove-03's call.** Either the view is the tracker (what the branch states), or
  the view stays the cluster's and the tracker is carried in a separate token. Until they answer, the four
  etcd sites of `nodeConfig_confAt` are not moved: `NodeBridge.lean:390/516/626` and
  `EtcdServer__applyConfChange.lean:153`. When they are moved, `γ.bootLen ≤ v.applied` must come from a
  proved server fact at each site.
- **Proved so far:** `StepCF.follower_fwd` and `StepCF.recfg` (`StepLemmasR.lean`). A follower's `StepCF`
  derivation stays at followers and holds at any configuration.
- **Not yet proved:** `bootVoters_bootLog` (`InvNodeRule.lean`, a `sorry`). The branch does not build past
  the API modules: every importer of the changed specs and of `nodeConfig` is unmoved.

## What stage 2 needs (findings)

1. **`RNState.cfg` is both the tracker and the ghost configuration.** `ownRawNode` passes
   `⟨rs.capplied, rs.cfg, fp, ds⟩` as the ghost part, and `ghostRestM` ties `g.cfg.cfg` to the struct's
   `cf`. With `rawNodeRestarted … m a` (`cfg := stOf m`) at `m = bootPfx γ a`, the ghost part would hold
   the prefix, which `RInv.cfg` (the fold at `cidx`) refutes.
   - Fix (view = tracker): `rs.cfg` is the tracker. `ownRawNode` quantifies the ghost configuration `gc`,
     with `⌜gc = rs.cfg ∨ BootPendR …⌝`, and `ghostRestM`'s dyn case becomes `g.cfg.cfg = c ∨ BootPend γ g c s`.
   - Every `ownRawNode` opener (about 25 `unfold`s, 61 files mention it) meets the new existential.
2. **`StepCD`/`StepCDS`** quantify over `g.cfg.cfg = c ∨ BootPend …`. `StepCD.frame`, `StepCD.trans_frame`
   and `StepCDS.frame` take the new case through `StepCF.recfg`. The other producers (29 sites, listed in
   the probe's §2) need a case split.
3. **`MsgStorageApplyResp` / `Advance`:** `DynHyp`'s `CfgKeep` lets `applied` pass a conf entry whose
   decision keeps the ghost configuration. A boot entry re-adding a ghost voter keeps it, so `Advance`
   could pass boot entry `k+1` with the tracker still at the prefix, and the gate would be lost.
   - `BootPend` must keep `applied ≤ k`.
   - The `RawNode`/`node` `Advance` premises must then refuse passing `capplied` in boot-pending: a
     fourth spec touched (`node.Advance.spec`), or derived from the view's `skippedIn`. This has to be
     checked before it is proved.
4. **hup and `MsgTimeoutNow`:** refuted by `hasUnappliedConfChanges`. `BootPend` must carry a conf entry
   in `(applied, committed]`: boot entry `k+1`. Taken from `γ.reBoot <+: fp ++ log` (`StepGhost.lean`'s
   `Hboot`), with `bootLen ≤ committed`.
5. **`MsgSnap`/`applySnap`:** a restore installs the snapshot's configuration, which ends `BootPend`
   (`c' = g'.cfg.cfg`).
6. **`k = 0` (no voter):** the tracker side allows it. `ownTrackerC` needs only `CfgInv`, and `CCGood` of
   an empty simple configuration holds. `newRaft`'s `confchange.Restore` and
   `assertConfStatesEquivalent` at an empty `ConfState` are still to be checked against
   `Spec/…/newRaft.lean` and `confchange` `Restore`'s spec. `Membership.Restorable` (`ConfchangeApi.lean`)
   is the place to look.
7. **`bootVoters_bootLog`'s route:** the committed log's lower bound (`ApiImpl.isCommittedLogLb`) is a
   prefix of `apiInvBody`'s `strip L`. What remains to find is how `L` relates to `γ.raft.reBoot`: a
   committed log as long as the boot log starts with it (`logRecs_boot_prefix`, `isEntryR_boot`). If that
   is too long a route, `cluster_alloc*`'s implementation already knows `γ.raft.reBoot = toEntries boot 0`
   (`InvApiBoot.lean:154`), so a persistent boot token could carry it.
8. Copies to regenerate after the proofs: `RaftTla` (`etc/gen-raft-tla.py`), `RaftNoAx`/`KvRaft`
   (`etc/copy-part.py`), the `Link`s, and `gen-init`.

## Progress (2026-12-04, later)

- etcd-grove-03's review (#50 7411332634) was applied, with view = tracker:
  - (A) `NewRawNode.restartSpec` takes `bootPend γ a m → γ.bootLen ≤ σ.rcommit`.
  - (B) In `node.ApplyConfChange.spec`, `applyChange o v.membership = some m'` moves into the `confAt`
    disjunct. The boot disjunct gives `o`'s shape: `.v1 cm`, `AddNode`, `γ.bootVoters[k]? = some cm.nodeId`,
    `cm.nodeId ≠ 0`.
  - (C) `node.Advance.spec` takes `bootPend γ v.applied v.membership → st.delivered.length ≤ v.applied`, and
    its `none` arm takes `confView`.
  - (D) New law `bootPend_ne_full` (proved).
- `bootVoters_bootLog` is proved, as a fancy update over `ApiImpl.api_committed_cert`.
- `StepCD`/`StepCDS` quantify over `g.cfg.cfg = c ∨ BootFol s`. `BootFol s` means a physical follower with
  an unapplied conf entry. `StepCDS`'s output is now `g.cfg.cfg = c → g'.cfg.cfg = c'`. The producers are
  moved:
  - the frame ones through `StepCF.recfg`;
  - hup refuted by `hasUnappliedConfChanges`;
  - leader, candidate and pre-candidate sites through `BootFol.cfg_of`;
  - `trans_frame` takes `BootFol s → BootFol s1`.

  `ghost_stepCDM` and the `MsgSnap` consumer still pass only the `confAt` side (`.inl hc`).
- **Next:**
  - `ghostRestM`'s disjunct `g.cfg.cfg = c ∨ BootPend γ g c s`, with `BootPend` implying `BootFol s`, plus
    its preservation by a step. The step must keep a physical follower and the gate. The gate's
    `applied ≤ k` comes from `Advance`'s new premise, through `DynHyp`.
  - `ownRawNode` separating the ghost configuration from `rs.cfg`.
  - the three specs' proofs re-proved, and their raft-internal importers moved.
  - `etc/copy-part.py` (for `RaftNoAx`/`KvRaft`) was not run: it needs Perennial's checkout, absent in
    this worktree.
- **The four etcd sites (D) cannot refute `bootPend` with today's facts.** Each derives `v.membership =
  simple cfg` from `confAt_agree`, which needs `confAt γ v.applied v.membership`: the very disjunct a
  `bootPend` view lacks. They need etcd-grove-03's planned row carrying the view's membership (`simple cfg`
  outside the prefix arm). With that row and `bootPend_ne_full`, they would refute it.
