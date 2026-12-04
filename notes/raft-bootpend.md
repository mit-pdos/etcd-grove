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

## Item 1 blocked: a step cannot re-prove `BootPend` inside `ghost_stepCDM` (2026-12-04, session c)

`lean` merged (the `json` pin bump; clean, no generated file in conflict). No proof moved in this session. The
planned route (the tie `g.cfg.cfg = c ∨ BootPend γ g c s` in `ghostRestM`, kept by every step) fails where the
step updates `ghostRestM`: `ghost_stepCDM` (`StepGhostMode.lean`). To give `BootPend` (hence `BootFol s'`, a
**physical** follower with an unapplied conf entry) at the new state, it has only:
- the `StepR` witness on `rOf s g → rOf s' g'`;
- `RInv` at both ends;
- `DynHyp`, which is `∀ s'` at every branch (`Hdh : ∀ s', DynHypFor md m s s'`), so it holds no fact of the actual `s'`;
- `ownRaftGhost` of `s'`. Its `ownLogGhost_boot` gives `γ.reBoot <+: fp ++ s'.log`, but no fact says the boot
  entries are conf entries: `BootPend` would have to carry `IsConfEnt γ.reBoot[k]` itself.

What it lacks:
- **The role.** The physical pre-candidate is invisible in `toPState`, and `PreGuard` holds only of `s`. A
  protocol candidate is refuted by `RInv.cand` (`NoConfIn` against the boot entry at `cidx ≥ base`). A leader is
  not: `ConfI3` allows a conf entry below `pci`, and the campaign guard sits at an intermediate `StepR` state.
- **The log.** By induction on `StepR`, "the entry at `cidx < commit` stays" needs `appAccept`'s
  batch well-formedness (`AppKnow`, `RInv_appAccept`). That is a global fact, not a `StepR` premise, and adding a
  `StepR` lemma that uses it would change `Protocol/`.

The facts that do give `BootFol s → BootFol s'` are all in **`raft.Step.spec`'s post** (`Spec/.../raft__Step.lean`):
- `PreCandStep`'s `RoleUp`: a physical follower leaves the role only by `hup`, with `¬ ConfUnapplied`;
- `AppTrunc`/`LogG`/`SnapStep`: the log;
- `StepC.commit_mono`.

But the post is assembled per branch, after `ghost_stepCDM` has already produced `ghostRestM` at `s'`. Threading
a per-site hypothesis into `ghost_step_md*` would touch about 55 call sites (`raft__Step.lean` 26, `Base.lean` 25,
`VoteWin.lean` 3, the traced branches).

**Proposed route (A): move the tie from `ghostRestM` to `ownRawNode`, as a premise of `raft.Step`.**
- `ghostRestM`'s dyn case drops `g.cfg.cfg = c`.
- `GMode.Pre`, `DynHyp` and `DynHypFor` take the struct's configuration `c` and carry `g.cfg.cfg = c ∨ BootFol s`.
  `StepCD`'s second part already takes exactly this. The edit is mechanical:
  - `DynHypFor md m` becomes `DynHypFor md c m` (about 15 signatures);
  - `md.Pre m ents s` becomes `md.Pre c m ents s`;
  - `ghost_stepCDM` reads the tie from `Hdh` instead of `ghostRestM`.
- `raft.Step.spec`'s pre states it, through `GMode.Pre`. This is an internal spec, not one of the four posted
  texts, but its statement changes, so it needs a ledger entry and the coordinator's OK first.
- `ownRawNode` (item 2, which separates the ghost configuration `gc` from `rs.cfg` anyway) carries
  `gc.cfg = rs.cfg ∨ BootPend γ …`, with `BootPend` physical. It holds:
  - a follower;
  - `applied ≤ capplied < bootLen ≤ committed`;
  - `snap = none`;
  - the conf entry at `capplied` in `unappliedEnts`, so that `BootFol s` follows.

  After each `raft.Step` call, `RawNode.Step` and `RawNode.Advance` re-derive it from the post (`RoleUp`, the log
  facts, `commit_mono`) and, for `MsgStorageApplyResp`, from `Advance`'s new premise
  (`delivered.length ≤ v.applied`).
- The other readers of `ghostRestM`'s tie take it from `ownRawNode` instead: `InvRawnode` (5),
  `RawNodeAtScope` (7), `AdvanceAbsStep` (2), `TracedRawNodeAdvance` (6), `TracedWinGhost` (4),
  `TracedRaftStepProp` (2), `RawNode__Bootstrap` (1). So does the snapshot update
  (`StepGhostMode.lean` ~1773, item 4).

Route (B), keeping the tie in `ghostRestM` with a weak form at `s'` (`g'.cfg.cfg = c ∨ BootFol s`, the old state),
upgraded at `raft.Step`'s top from the post, changes `ownStepGhost` in `stepPost`/`stepPostT`/`snapPost`, which
every branch passes through. It is no smaller than (A).

**Left to do (supersedes "Next" above):**
0. Get coordinator-E's decision on route (A): `raft.Step.spec`'s pre gains the tie through `GMode.Pre`. Write the
   ledger entry first.
1. Under (A): the `c` parameter of `GMode.Pre`/`DynHyp`/`DynHypFor`; `ghostRestM` without the tie;
   `ghost_stepCDM` and the snapshot update reading it from `Hdh`.
   **(2026-12-04, transitional step: in progress, branch `raft-bootpend-wip/2026-12-04`.)** Done:
   `GMode.Tie md c s` (`StepGhostMode.lean`, with `.of_eq`/`.mono`/`.nonfol`, `GMode.Pre.tie`); `GMode.Pre md c`
   (dyn case starts with `g.cfg.cfg = c ∨ BootFol s`); `DynHypFor md c` returns `(tie ∨ BootFol s) ∧ DynHyp`;
   `ghostRestM`/`ownStepGhost_dyn` without the tie; `ghost_stepCDM`/`ghost_stepCD` take the pair, `ghost_stepCDSM`
   a `md.Tie c s`. `ownRawNode`, `ownRawNodeAt`, `ownRawNodeReadyS`, `ownRawNodeIdle` carry
   `"%Hcftie" ∷ ⌜rs.mode.isDyn = true → rs.cfg.cfg = cf⌝`; their intro lemmas take it as an autoparam
   (`cftie_tac`, `InvRawnode.lean`); `RNMode.toG_tie`/`RNMode.toG_cfgEq` turn it into `GMode.Tie`.
   Sites that needed more than `.inl`: the tick specs (`raft.tickElection.spec` gains `md.Tie c s →`,
   `raft.tickHeartbeat.spec` gains `∀ dec c0 h0 g, md = .dyn … → g.cfg.cfg = c`: its steps run at states past
   `s`), and their untraced/traced/`End` restatements; the traced bundles (`stepBundle_traced.onMT`/`onT`/`onGT`/
   `onCT`, the tie after the path; `stepBundle_traced.statement` takes `md.Tie c s` first; the won vote and
   `LeadAcc` paths over them, `ghost_stepWin_reg`/`_entry`, `ghostRest_dynEnv_vote`, `ghost_stepAppCommit` take
   it); `wp_applyConf_dyn`(`_g`) and `wp_step_snapack`/`wp_step_pending*` take it; `RawNode__Bootstrap`'s dynamic
   close proves it by hand. **Left:** `TracedRawNodeAdvance.lean:2201` (and the same in `RawNode__AdvanceAbs`):
   after a snapshot acknowledgement the `ownRawNode` close needs `(rs.mode.foldCfg l.decs l.dlv rs.cfg).cfg = cf1`;
   the `Advance` loop invariant must carry the tie of `md1` at `cf1`, and `wp_step_snapack`'s post must give it
   at `snapCfg` (provable inside its dynamic branch from `Hdf`/`DynCfg.ofFold`: the fold's `cs'`); then whatever
   the modules behind it show. Errors that are not this step's (the boot-pending texts, item 3):
   `TracedAdvanceSpec.lean:63` (`node.Advance.spec`'s new premise and `confView`), `node__ApplyConfChange.lean:348`,
   `RestartNode.lean:401`, `TracedStartNode.lean:776` (`confAt`/`confAtU` no longer unfold).
2. `ownRawNode` with `gc` and the `BootPend` tie. Re-derive it after `raft.Step` in `RawNode.Step`/`Advance`
   (`RoleUp`, log facts, the `Advance` gate). Mind "Large contexts" at the ~25 unfold sites.
3. The proofs of `RestartNode`, `RawNodeStart` (empty membership: `confchange.Restore.spec_empty`), `node.ApplyConfChange`
   and `node.Advance` at the new texts.
4. The `MsgSnap`/`applySnap` boot case. A restore ends `BootPend`: `c' = g'.cfg.cfg`.
5. An empty tracker kept away from quorum use: `BootPend`'s follower clause.
6. Raft-internal callers, `Link`/`Linked`; the etcd importers that need only `Or.inl`.
7. The four etcd sites: after `apply-viewrow/2026-12-04` lands on `lean` (etcd-grove-03's row carrying the view's
   `simple cfg`), move them onto it plus `bootPend_ne_full` (coordinator-E, #50 7411655765).
8. Regenerate `RaftNoAx`/`KvRaft`, `RaftTla`, the `Link`s and gen-init; then the gates.
