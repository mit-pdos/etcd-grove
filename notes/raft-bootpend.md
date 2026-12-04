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

**Left to do (session bp3, 2026-12-04; supersedes the lists above).** Branch `raft-bootpend-wip/2026-12-04`.

Done in bp3:
- Item 1 (route (A)'s transitional step): `TracedRawNodeAdvance`/`RawNode__AdvanceAbs` build. `wp_step_snapack`'s
  post gives, dynamically, the fold at the snapshot's configuration; the `Advance` loop invariant's `Hmd1` carries the
  tie at `cf1` after the acknowledgement (`snapack_tie`); `wp_step_pending_g` takes `RNMode.toG_tie Hcftie`.
- `node.Advance.spec` (revised text, owner's approval, #50 7412876242): the `none` arm's pre is
  `confAt γ (max …) m ∨ ⌜st.delivered.length ≤ v.applied⌝`; `tracedSpec` likewise, with the boot-pending premise;
  `NodeAdvanceTraced` proves it (no `sorry`).
- `node.ApplyConfChange.spec` gains `(bootPend γ v.applied v.membership → v.applied = k)` (owner's approval); its
  `confAt` disjunct is proved.
- `RestartNode`, `NewRawNode.restartSpec`'s wrapper (`NewRawNode_restart_impl`), the empty start and `TracedStartNode`
  are at `confView`; their `confAt` paths are proved.
- Ledger: the tick specs' premises; `node.Advance.spec`'s and `node.ApplyConfChange.spec`'s revisions.
- The raft `Link`, `Linked` and `TracedLinked` build. `RaftTla` is regenerated, `RaftNoAx`/`KvRaft` are re-copied,
  every `gen-link` mode matches, `gen-init --check` is clean, `copy-part --check` is clean. RaftNoAx's own
  `RawNode__ProposeConfChange` takes the tie.

**Three `sorry -- BOOTPEND item 2` marks (WIP branch only, never `raft-bootpend`):**
- `RestartNode.lean`: the restart at a boot-pending view.
- `RawNodeStart.lean`, `NewRawNode_restart_impl`: the restart at a boot-pending view.
- `node__ApplyConfChange.lean`: the boot disjunct.

**Still failing (KvRaft's own example files; not the four etcd sites):**
- `examples/raft/kvraft/RunLemmas.lean:125`, `kvraft/ApplyLemmas.lean:217` (and its `wp_ACC` call, below),
  `kvreconf/ApplyConfLemmas.lean:126`: `nodeConfig_confAt` now takes `bootLen ≤ v.applied`.
  - kvraft has `HbootL : γ.r.cluster.bootLen = 0` in `Replica__run` (`Defs.lean:519`, the replica's predicate), and
    kvreconf has `Hbl0` (`DefsCluster.lean:300`). Add `(hb : … .bootLen = 0)` to `appNode_open` and to both
    `wp_conf_apply`s, passed from `Replica__run.lean:1091,1101` and `Replica__applyConf.lean:112`. The kvreconf
    `wp_conf_apply` has no caller.
  - The `wp_ACC` calls move to the new `ApplyConfChange` text:
    - drop the two `applyChange` arguments, which are now inside the pre's `confAt` disjunct (`ileft`, with the pair);
    - add `Hbk := fun h => absurd h.1 (by omega)` from `bootLen = 0`.
- The etcd server's importers (the four sites, and `NodeBridge.lean:543,635`'s `wp_Advance` with the new premise and
  arm) wait for `apply-viewrow` on `lean`.

**Session bp4 (2026-12-04; supersedes the bp3 plan below where they differ).** Branch `raft-bootpend-wip/2026-12-04`.

Done in bp4:
- `lean` merged (pin `4dcb86039`): clean; raft's `Link`/`Linked`/`TracedLinked` build.
- KvRaft's example files at the new texts (no `sorry`): `appNode_open` and both `wp_conf_apply`s take `bootLen = 0`
  (`HbootL`, from `isReplica`); the `wp_ACC` calls pass the `confAt` disjunct (an `ihave #Hpre`) and the premise
  `bootPend → v.applied = k` by absurdity; the two `wp_Advance` calls in `Replica__run` take the boot-pending premise
  likewise and the `none` arm's `confAt` disjunct (`ileft`).
- **The gap the bp3 plan missed, and its fix.** Raft's ghost part at the restart needs `RInv.cfg`, the fold of the
  node's decisions up to `cidx = capplied = a`. That fold is undefined at an undecided conf entry (`decStep`), and the
  decision map is the client's (`ownConfDecisions`: `cluster_alloc_boot` records no boot decisions; the policy may
  decide anything there). The pure `⌜bootPend γ a m⌝` disjunct gave neither the decisions nor their value. Fix (owner's
  approval; etcd-grove-03 confirmed the server supplies it, #50 7413554658, `srv_confAt_simple`; coordinator-E's OK
  pending; ledger entry): `confView γ a m := confAt γ a m ∨ (⌜bootPend γ a m⌝ ∗ ∃ M, confAt γ a M)`. The API texts are
  unchanged. `node.ApplyConfChange.spec` needs nothing: its `confDecided γ k (.apply o')` carries `confAt γ k M0`, so
  `confAt_decided` gives the ghost's step to `k+1`. With the ghost at `cidx = capplied`, `Advance` in boot-pending
  (`applied ≤ capplied`) needs no new decision.
- Consumers moved (`nodeConfig_confAt`, `NodeAdvanceTraced`); the two restart `sorry` branches now hold
  `Hbp : bootPend γ a m`, `M`, `#HcM : confAt γ a M`. Copies regenerated (`gen-raft-tla`; `copy-part` with the old
  Perennial clone `ce844c5f4` symlinked: its git cannot be moved from this sandbox, and the diff was only the expected
  four files per part); `gen-link --raft/--raft-tla/--raft-noax/--tracecheck` unchanged; `gen-init --check` clean.

**Why the bp3 plan's `RNState.gcfg` field does not work as planned.** `NewRawNode.restartSpec`'s final post is
`ownRawNode … (rawNodeRestarted γ l st sn hs S m a)`, so every `RNState` field is a function of those arguments. In
boot-pending the ghost configuration is `stOf M` for the `M` of `confAt γ a M`, which is no function of them (unique
only up to `confAt_agree`). So the ghost configuration must be **an existential of `ownRawNode`** (and of
`ownRawNodeAt`/`ownRawNodeReadyS`/`ownRawNodeIdle`), beside `s cf fp ds`:
- `∃ … (gc : CCState) …`, `"Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s`.
- `"%Hcftie" ∷ ⌜rs.mode.isDyn = true → rs.cfg.cfg = cf ∧ (gc = rs.cfg ∨ BootPendR γ rs s)⌝`. `rs.cfg` stays the
  tracker (the API's reading: `RawNode.ApplyConfChange`'s returned `ConfState` is `cs'`). `BootPendR γ rs s` (pure,
  over `RaftNames`: `bootLen = γ.reBoot.length`): `s.role = .follower`, `applied ≤ capplied < reBoot.length ≤
  committed`, `s.logst.snap = none`, `rs.cfg = stOf (bootPfx' γ rs.capplied)`, and `BootFol s` (the boot entry at
  `capplied` is a conf entry in `unappliedEnts`: carry `IsConfEnt` of `γ.reBoot[capplied]` and `γ.reBoot <+: fp ++ log`
  from `ownLogGhost_boot`).
- Openers use `iNamed`, which introduces the new binder as `gc` with no edit. The 58 sites naming the ghost part
  `⟨rs.capplied, rs.cfg, fp, ds⟩` (list: `grep -rn 'rs\.capplied, rs\.cfg' Proof/go_etcd_io/raft/v3`; 16 in
  `TracedRawNodeAdvance`) become `⟨rs.capplied, gc, fp, ds⟩`; the closers (`ownRawNode_intro*`, `ownRawNodeAt_intro`)
  take `gc`, and `cftie_tac` proves `rs.cfg.cfg = cf ∧ (gc = rs.cfg ∨ _)` (add `⟨_, .inl rfl⟩` cases).
- `toRState rs fp s` (`cfg := rs.cfg`) must take the ghost configuration (`toRState rs gc fp s`) or `ownRawNodeAt`'s
  `r` is wrong in boot-pending; `restartR … cs fp` already takes it as an argument (the restart passes `stOf M`).
  The antithesis harness reads `r.cfg` (`Sim/LdCtx.lean`'s `hconf`); check its callers stay in the `gc = rs.cfg` case.
- The API specs that read `rs.cfg` as the ghost configuration exclude boot-pending, or read it from the visible state:
  `RawNode.ApplyConfChange.spec`'s `DynCCPre dec rs …` and `RawNode.Advance.spec`'s `cfgKeepIn … rs.cfg`. Either add a
  visible flag (`RNState.bpend : Bool`, set by `rawNodeRestarted` from `decide (bootPend γ a m)`, classical, cleared by
  the boot arm's last step), the tie `bpend = false → gc = rs.cfg` and the regular arms taking `rs.bpend = false`, or
  keep the disjunction and give the regular arms a premise excluding `BootPendR` (can their clients refute it from their `confAt`? Not obviously: for a generic policy the cluster's membership at `capplied < bootLen` may equal the prefix; check). The flag is simpler to state; decide before the edit. `node.ApplyConfChange.specRaw` gets the boot arm (tracker steps
  by `o` to `bootPfx (k+1)`, ghost from `confAt γ k M0` to `confAt γ (k+1) M0'` via `confDecided`; at `k+1 = bootLen`
  the tail's `confAt γ (k+1) m'` gives `M0' = m'` by `confAt_agree`, ending boot-pending).
- After every `raft.Step` the `RawNode` callers re-derive `BootPendR` (bp3 plan, step 2 below, unchanged), and a
  `MsgSnap` restore ends it (step 4).
- The restart's boot branch (`RawNodeStart.lean`, `NewRawNode_restartAt_impl`): generalize it by the ghost membership
  `M` (`confAt γ a M`, `HfoldA` from it) apart from the tracker `m` (`confStateIs csm m`, `restore_of_confStateIs`), with
  `m = M ∨ bootPend γ a m`; `k = 0` needs `confchange.Restore.spec_empty` (`newRaft.lean:84`).

**Item 2, the refactor the three `sorry`s need (plan):**
1. **The ghost configuration apart from the tracker.** Add `gcfg : CCState` to `RNState`, so as not to existentially
   quantify inside `ownRawNode` (every opener would meet a new binder).
   - `ownRawNode`/`ownRawNodeAt`/`ownRawNodeReadyS`/`ownRawNodeIdle` pass `⟨rs.capplied, rs.gcfg, fp, ds⟩` as the
     ghost part.
   - `Hcftie` becomes `rs.mode.isDyn = true → (rs.gcfg = rs.cfg ∧ rs.cfg.cfg = cf) ∨ BootPendR γ rs s`, where
     `BootPendR` is a follower with `s.logst.applied ≤ rs.capplied < bootLen ≤ committed`, `snap = none`, and the
     tracker `rs.cfg = stOf (bootPfx γ rs.capplied)`. `BootPendR → BootFol s` gives `GMode.Tie` (`RNMode.toG_tie`
     takes it).
   - `cftie_tac` gets a case for `gcfg = cfg`.
   - The record literals that set `cfg :=` must set `gcfg` too:
     - `advRS`'s snapshot arm (`foldCfg`), the `L = none` arm (`loanCfg`);
     - `ApplyConfChange`'s new configuration;
     - `rawNodeRestarted` (`gcfg :=` the fold at `a`, from `confAtU`'s `cfgFold`, or `bootPfx`'s cluster
       configuration);
     - `restartR` (`RawNodeStartApi.lean:40`, `cfg := cs`: in boot-pending the ghost fold, not `stOf m`).
   - `grep -rn 'cfg := ' Proof/go_etcd_io/raft/v3 | grep -v 'cfg := g\.' ` lists them.
2. **Re-derive `BootPendR` after each `raft.Step`.** The callers that hold an `ownRawNode` (`RawNode__StepAbs`,
   `__TickAbs`, `__Campaign`, `__ProposeAbs`/`ProposeConfChange`, `__ReadIndex(Abs)`, `__TransferLeader(Abs)`,
   `__ForgetLeader`, `__ReportUnreachable`, `__ReportSnapshot`, `TracedRawNodeAdvance`'s three loops,
   `AdvanceAbsStep`, `InvNodeRun`/`InvNodeRunHup`) re-derive it from the post:
   - the role: `PreCandStep`/`RoleUp` (a follower leaves only by `hup`, which `hasUnappliedConfChanges` refutes,
     `BootFol`);
   - the log: `LogG`/`AppTrunc` (the entry at `capplied < committed` stays);
   - `commit_mono`; `applied`: `Advance`'s `delivered ≤ v.applied` through `DynHyp`.
   - The leader-only sites (`Propose`, `TransferLeader`, the tick's heartbeat) get it from `GMode.Tie.nonfol`.
3. **The raw specs at a boot-pending view:**
   - `NewRawNode.restartAtSpec` (`RawNodeStart.lean:75`): take `confView γ a m` with `bootPend γ a m →
     γ.bootLen ≤ σ.rcommit`. Its post is `ownRawNodeAt … (restartR … (gcfg-fold) fp)` with `{rawNodeRestarted … with
     gcfg := …}`.
   - `node.ApplyConfChange.specRaw` (`node__ApplyConfChange.lean:86`): a second arm, the node boot-pending at
     `ca = k`, `o` the bootstrap `AddNode` of `bootVoters[k]`. The tracker steps by `o` (to `bootPfx (k+1)`), the
     ghost stays (the entry is the cluster's re-add, `CfgKeep`), and `BootPendR` ends once `k+1 = bootLen` (then
     `rs.cfg = rs.gcfg` by `bootPfx_full` and `confAt γ (k+1) m'`).
   - `confchange.Restore.spec_empty` (`newRaft.lean:84`) for `k = 0`: `memValid` is false at `simple ∅`, so the
     restart's `restore_of_confStateIs` needs a boot-pending variant.
4. **`MsgSnap`/`applySnap`.** A restore installs the snapshot's configuration and ends `BootPendR`
   (`StepGhostMode.lean` ~1773; `rs.cfg = rs.gcfg = snapCfg`).
5. **An empty tracker kept away from quorum use.** `BootPendR`'s follower clause, kept by item 2.2's role argument.
6. **Then:** the three `sorry`s go; regenerate the copies (`etc/gen-raft-tla.py`; `etc/copy-part.py` with Perennial at
   the pin, `ce844c5f4`, linked as `.lake/packages/perennial`); `gen-link`; `gen-init`; the gates; push to
   `raft-bootpend/2026-12-04`.

**Session bp5 (2026-12-04; supersedes bp4's item-2 plan where they differ).** Branch `raft-bootpend-wip/2026-12-04`
(`lean` merged, `a3aa26c027`: clean). The three `sorry`s are still there; raft's `Link` does not build yet (list below).

Done in bp5 (all building):
- `RNState.bpend : Bool := false` (`ApiVocab.lean`; the owner's decision: the visible flag). `advRS`'s loan arm clears it
  (the snapshot's acknowledgement installs the snapshot's configuration: that, not the `MsgSnap`, is where the tracker
  and the ghost meet again, since the restore leaves the tracker alone, fork fix 3).
- `ownRawNode`, `ownRawNodeAt`, `ownRawNodeReadyS`, `ownRawNodeIdle` quantify the ghost configuration `gc`; the ghost
  part is `⟨rs.capplied, gc, fp, ds⟩` (all 58 sites edited); `Hcftie` is `RNTie γ rs gc cf s` (`InvRawnode.lean`):
  `isDyn → rs.cfg.cfg = cf ∧ (bpend = false → gc = rs.cfg) ∧ (bpend = true → BootPendR γ rs s)`.
- `BootPendR γ rs s` (pure): `applied ≤ capplied < reBoot.length ≤ committed`, every boot entry a conf entry, `BootFol s`.
- **`BootFol` generalized**: `follower ∧ (conf entry in unappliedEnts ∨ snap ≠ none)`. A `MsgSnap` restore at a
  boot-pending node leaves the tracker at the prefix and the ghost at `M` until the acknowledgement, with the log the
  snapshot alone: the pending snapshot is what keeps the node from campaigning then (`HupFact`'s `snap = none`; raft
  v3.7's `hup` refuses with a pending snapshot). Only `stepCD_hup` (`StepLemmasR.lean`) needed a line.
- `toRState rs fp s (gc := rs.cfg)`: an optional fourth argument (fewer edits than bp4's `toRState rs gc fp s`);
  `ownRawNodeAt`'s `Hps` is `toRState rs fp s gc = r`; the `@[simp]` projections take `gc`.
- `RNMode.toG_tie` takes `RNTie` (the old form is `RNMode.toG_tie_eq`); `RNTie.toG_cfgEq` (needs `s.role ≠ .follower`);
  `RNTie.mono`, `RNTie.of_eq`, `RNTie.cfg`, `RNTie.gc_eq`; `cftie_tac` (no `simp_all`: it timed out).
- **The re-derivation after a step (bp4 step 2), proved once**: `ownRawNode_bootFol` (struct + ghost at `s`: a follower
  with `applied ≤ ca < bootLen ≤ committed` and conf boot entries is `BootFol`, by `noConfIn_of_unapplied` against
  `ownStepGhost_bootFull`'s `reBoot <+: fp ++ log`, `ownRaftLog_committed`'s `snap = none → prev ≤ applied`),
  `ownRawNode_bootPendR` (adds `applied ≤ capplied` from `ownStepGhost_applied_capplied`), and `BootPendR.pre_step`
  (pure: `RoleUp` + the old `BootFol` keep the follower, `commit_mono` the commit index).
- Sites moved with the pattern (build): `RawNode.Campaign`, `ForgetLeader`, `ReportSnapshot`, `ReportUnreachable`,
  `TransferLeader`, `ReadIndex`, `InvNodeRunHup`. The pattern, after the step and before the closer:
  ```
  icases ownRawNode_bootPendR γ rs gc fp ds cf rnv.raft' id s'
      (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
    with ⟨%Hbp', Hphys, Hghost⟩
  … ownRawNode_intro … steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbp' hd hb) …
  ```
  (`Hpcs : PreCandStep m s s'` from `TermStep`'s last conjunct; `Hc := Href.commit_mono`.) A local message keeps the role
  (`LocalFrame`): give `RoleUp` from `s'.role = s.role` (a one-line lemma `RoleUp.of_role`, not written yet).

**Left to do (bp5's plan, in order).** Failing modules at `96ad090eba`+ (from `lake build …raft.v3.Link Linked TracedLinked`):
1. The same pattern at the other step callers: `RawNode__ProposeConfChange` (local: `RoleUp.of_role`), `RawNode__StepAbs`
   (several branches; the `MsgSnap` branch's `BootPendR.pre_step` goes through `SnapStep`'s `PreCandStep`, and the
   pending snapshot gives `BootFol` by itself), `__TickAbs` (the heartbeat: `RNTie.toG_cfgEq` with the leader's role in
   place of `RNMode.toG_cfgEq Hcftie`), `__CampaignAbs`, `__ProposeAbs`, `__ReadIndexAbs` (357/381), `__TransferLeaderAbs`,
   `__ReportUnreachableAbs`, `InvNodeRun` (647/834/870/1067/1198/2864; 1481-1531 is a lemma whose statement names `gc`:
   add `{gc}` and take `RNTie` for `Hcftie` at 1478), `TracedNodeRun` (798 likewise), `TracedRawNode`, `TracedRawNodeRep`.
   Where a proof needs `gc = rs.cfg` (`DynCCPreOp … rs.cfg`, `cfgKeepIn … rs.cfg`, `ownStepGhost_applied_capplied … rs.cfg`
   at `TracedNodeRun:823`), take `rs.bpend = false` and rewrite with `RNTie.gc_eq`.
2. `RawNode.Advance` (`RawNode__AdvanceAbs`, `TracedRawNodeAdvance` 1492-2724, `AdvanceAbsStep`): the premise (ledger
   entry first, then tell the owner) `rs.bpend = true → rs.slent = none → rs.delivered.length ≤ rs.capplied`, so `ca =
   capplied` and `HA1` holds by `cfgKeepIn_le` at any configuration; the acknowledgement's loan arm (`advRS`, `bpend :=
   false`) re-closes with `gc = rs'.cfg` from `snapack_tie`. `node.Advance`'s proof passes its boot premise
   (`st.delivered.length ≤ v.applied`) through `nodeConfig`.
3. `RawNode.ApplyConfChange.spec`'s regular arm takes `rs.bpend = false` (ledger, tell the owner); `node.ApplyConfChange.specRaw`
   gets the boot arm (bp4's text): the tracker steps by `o`, `gc` from `confAt γ k M0` to `confAt γ (k+1) M0'`
   (`confDecided`/`confAt_decided`), and at `k+1 = bootLen` `confAt_agree` gives `gc = rs'.cfg`, `bpend := false`.
4. The restart (`RawNodeStart.lean`'s `NewRawNode_restartAt_impl`, `restartR`): `rawNodeRestarted` sets `bpend :=
   decide (bootPend γ a m)` (classical); the boot branch closes with `gc = stOf M`, `BootPendR` from the restart premise
   `bootLen ≤ σ.rcommit`, the boot entries' conf-ness (from the cluster's `BootLog`), and `ownRawNode_bootFol`;
   `k = 0` through `confchange.Restore.spec_empty` (`newRaft.lean:84`).
5. `RawNode__Bootstrap:899`, `RawNode__acceptReady:1433`, `RawNode__readyWithoutAccept:831` (the `toRState … gc`/`iexists`
   plumbing), and the specs `RawNode__readyWithoutAccept`/`__acceptReady` reading `toRState` (`r.cfg` / an `∃ gc`).
6. Then the three `sorry`s, the regenerations (bp4's step 6) and the gates.

**Session bp6 (2026-12-04; supersedes bp5's plan where they differ).** Branch `raft-bootpend-wip/2026-12-04`.

Done in bp6 (build status at the end of this section):
- `RoleUp.of_role`, `BootPendR.local_step` (a step keeping the role: `LocalFrame`), `RNTie.bpend_of_nonfol`,
  `RNTie.gc_eq_nonfol`, `RNTie.of_nb` (the tie at a node not boot-pending), `RNState.with_bpend_false`.
- **`wp_applyConf_dyn` (and `wp_applyConf_dyn_g`, `TracedNodeRun.lean`) take both arms** (`Hpre`, a disjunction):
  the regular one (`rs.bpend = false ∧ DynCCPreOp … rs.cfg …`) and the boot one (`rs.bpend = true ∧ rs.capplied = k ∧
  CCGood rs.cfg ∧ ccStepB op rs.cfg = some cs' ∧ k < D.length ∧ D[k]? = some e ∧ IsConfEnt e ∧ ∃ op' G',
  effDec dec ds (D.take k) e = some (.apply op') ∧ cfgFold (effDec dec ds) c0 (D.take (k+1)) = some G' ∧
  (k+1 < bootLen ∨ G' = cs')`). `applyConf_arms` reads them at the ghost part: the ghost configuration `gc` (the
  decided fold at `capplied`, `RInv.cfg`) steps by the decision to `gc'`, the tracker by the change to `cs'`;
  `applyConf_arms_mono` adds decisions (the wrappers' `ownStepGhost_absorbM`). The post is
  `{ rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && decide (k + 1 < bootLen) }`, re-sealed with
  `ownRawNode_bootPendR` (a follower stays one, `applyCCOkC_frame`). `applyCCOkC_stepR`'s `hc` is needed only at a
  leader (`s.role = .leader → g.cfg.cfg = c'`). The wrappers `wp_rn_raft_applyConfChange_dyn(_g)` take both arms.
- `RawNode.ApplyConfChange.spec`'s regular arm takes `rs.bpend = false` (pre-approved; ledger).
- **The harness scope excludes boot-pending**: `RnCfgIn … ∧ rs.mode.isDyn = true ∧ rs.bpend = false` (ledger entry;
  new internal premise, reported). In the scoped (`sc = some md`) parts of the `…Abs` proofs `gc = rs.cfg`
  (`Hgcs`), so the lifted facts (`RecvEndR`, `TransferEndR`, …) stay at the tracker; the reading handed out is
  `toRState rs' fp s' gc` (`ownRawNodeAt`'s `Hps`). `RnCfgIn.keep`'s `hcf` (and the `rnScopeAt_keep*` lemmas') carries
  `rs.bpend = false → rs'.bpend = false` (default `⟨rfl, rfl, id⟩`).
- Moved: `ProposeConfChange`, `InvNodeRun` (net, snapshot and propose branches), `TransferLeaderAbs` (its
  `transferEndR_of`/`transferRecvEndR_of_*` take `gc`, `hc` at a leader only), `ReadIndexAbs`, `ReportUnreachableAbs`,
  `CampaignAbs`, `ProposeAbs`, `StepAbs` (the `MsgSnap` branch at `fp' ds'`), `TickAbs`, `TracedRawNode`,
  `TracedRawNodeRep`, `TracedNodeRun`'s two step lemmas, `acceptReady`, `readyWithoutAccept`, `Bootstrap`
  (`RNTie.of_eq`), `RestartNode`'s close (`RNTie.of_eq`, valid while `rawNodeRestarted` leaves `bpend` false).
- **The tick.** `raft.tickHeartbeat.spec` takes `md.Tie c s` (weaker; ledger): its `MsgBeat` step is at a leader,
  where the tie gives the configuration (the join carries `s2.role ≠ .follower → s.role ≠ .follower` from the
  check-quorum step's `RoleUp`). After a tick, `ownRawNode_bootPendR_hup` (from `ownRawNode_bootUnap`, the
  role-free half of `ownRawNode_bootFol`) and `BootPendR.tick_step`: `TickStep`'s role clause is `∃ s0, HupFact s0 s'`
  (some `s0`, not the start state), refuted at the end state itself.
- **The `Ready` specs** (ledger): `readyWithoutAccept`'s post at `toRState rs r.fp s r.cfg` with `r.cfg = rs.cfg` in
  the scope; `acceptReady`'s post `∃ fp gc, …{ toRState rs fp s gc with … } ∗ ⌜∀ md, sc = some md → gc = rs.cfg⌝`.
- `wp_step_snapack`'s post also gives the fold some (`∃ cs, cfgFold (effDec dec Ml) c0 D = some cs`, `Hmdf`), for
  the acknowledgement's tie below. `advRS_some` sets `bpend := false`.
- Mind `id`: in these proofs `id` is the node's id (`w64`), so `fun h => h`, never `id`, in defaults and tuples.

**Left (bp6's plan, in order).** Failing at the end of bp6 (`lake build …raft.v3.Link Linked TracedLinked`): only
`TracedRawNodeAdvance` (1817-2727, item 1) and `node__run_gated.lean:670` (item 2: `wp_rn_raft_applyConfChange_dyn_g`
now takes the arms disjunction; the run loop's regular arm `Hp'` needs `rs.bpend = false`, or the boot arm when
`rs.bpend = true`), and the modules importing them; every other module of the cone builds.
1. **`RawNode.Advance`** (`TracedRawNodeAdvance.lean`, 1492-2724; then `RawNode__AdvanceAbs`, `AdvanceAbsStep`):
   - Ledger entry first (pre-approved): `RawNode.Advance.spec` and `RawNode.Advance.form` (`RawNodeAbsSpecs.lean`)
     take `(rs.bpend = true → rs.slent = none → rs.delivered.length ≤ rs.capplied)` after `rs.unst = false`;
     `spec_of_abs` (`RawNodeSpecOfAbs.lean:90`) passes it; `node__run_gated.lean:1232` (`wp_apply hAdv …`) gets it from
     the run loop: add `rs.bpend = true → rs.capplied = ca` to `runCfg` (item 2) and `runCfgR_a1`'s `HA`
     (`rs.delivered.length ≤ ca_d`) with `ca_d ≤ ca`... or carry `node.Advance`'s boot premise
     (`TracedAdvanceSpec.lean:39`, `bootPend γ v.applied v.membership → st.delivered.length ≤ v.applied`) through
     the advance channel; decide when there.
   - The snapshot loop (invariant at ~1700): `Hmd1`'s post-ack mode at `rs.mode.foldCfg l.decs l.dlv gc` (was
     `rs.cfg`; `snapack_mode` with `cfg := gc`), its tie `(foldCfg … gc).cfg = cf1` (`snapack_tie`), and a new
     `isDyn → foldCfg l.decs l.dlv gc = foldCfg l.decs l.dlv rs.cfg` from `Hmdf` (both the fold, `getD` unused);
     pre-ack, `isDyn → bpend → BootPendR γ rs s1` (re-derived per step by `ownRawNode_bootPendR` +
     `BootPendR.pre_step` with the step's `Hpcs.2.2`), which gives `RNTie γ rs gc cf s1` for `RNMode.toG_tie` at
     1816/1920/2071/2591 (`RNTie.mono Hcftie rfl rfl rfl rfl (fun hd hb _ => inv hd hb)`).
   - 2224 (the loan arm's close, `advRS_some`): `gc' := foldCfg … gc`, `Hcftie := fun hd => ⟨Htie1 hd, fun _ =>
     (the equation above), fun h => by cases h⟩` (`bpend := false`).
   - The apply-response loop (2444-2724) and the no-loan close (2724): in boot-pending `ca = capplied` (the premise
     and `Hcm`), so the ghost index does not move and `HA1`'s `cfgKeepIn … rs.cfg` is not needed (`cfgKeepIn_le`);
     outside it `gc = rs.cfg` (`RNTie.gc_eq`) and the proof is the old one. Close with `RNTie.mono` (capplied
     unchanged in boot-pending: `BootPendR` at the end state by the loop's invariant).
2. **`node.ApplyConfChange`'s boot arm** (the `sorry` in `node__ApplyConfChange.lean`). The raft level is ready
   (`wp_rn_raft_applyConfChange_dyn_g` takes both arms). Left: `specRaw`'s dynamic premise and `confcP` become the
   two arms over `(ds, ca, cfg)` (the boot one with the fold `cfgFold … (ds.take (k+1)) = some G'`, from
   `confAt γ (k+1) _` by `confAt_decided` and `cfgFold_decs`); `runCfg` gains `rs.bpend = true → rs.capplied = ca`
   (kept: `runCfg_confc` sets both to `k+1`; `Advance` moves neither in boot-pending by the new premise; the restart
   starts them equal), which `runCfg_confc`'s boot arm needs for `rs.capplied = k`. **A boot-pending node may take the
   node API's regular arm** (when the cluster's membership at `k` is the prefix, `confAt γ k (bootPfx k)`: the common
   case), so `rs.bpend = true` does not exclude it: route it through the raft boot arm, whose `G' = cs'` disjunct it
   meets (`confAt γ (k+1) m'`, `cs' = stOf m'`); `runCfg_confc` then passes the boot arm whenever `rs.bpend = true`.
3. **The restart** (bp5's item 4): `rawNodeRestarted` sets `bpend := decide (bootPend …)`; then
   `NewRawNode_restartAt_impl`'s scoped `HcinR` (`RawNodeStart.lean`, now `rfl` for `bpend = false`) needs
   `sc = some md → ¬ bootPend …` (a premise of `restartAtSpec`'s scope, ledger) or the harness's own facts;
   `RestartNode.lean`'s close (`RNTie.of_eq … rfl`) then takes `BootPendR` in the boot branch.
4. Then the three `sorry`s, the regenerations (`gen-raft-tla`, `copy-part` RaftNoAx/KvRaft, `gen-link` all modes,
   `gen-init`) and the gates.

**Session bp7 (2026-12-04; supersedes bp6's plan where they differ).** Branch `raft-bootpend-wip/2026-12-04` @
`aa900a30b7` (on `origin/lean` merged at `3927b204a4`). Raft's `Link`, `Linked`, `TracedLinked` build; one `sorry
-- BOOTPEND` site left in each restart (`RawNodeStart.lean`'s `NewRawNode_restart_impl`, `RestartNode.lean`'s
`RestartNode.wp_proof`). Ledger entries of 2026-12-04 (session bp7): three.

- **Item 1 done (`RawNode.Advance`).** The spec's boot premise (pre-approved; `form` scope-guarded, `(∀ md, ¬ S md) →`).
  `TracedRawNodeAdvance`: the snapshot loop carries `RNTie γ rs gc cf s1` before the acknowledgement (re-derived per
  step: `ownRawNode_bootPendR` + `BootPendR.local_step`, a follower kept: `wp_step_pending(_g)`'s new post
  `s.role = .follower → s'.role = .follower`, `RoleUp.fol_keep`); the acknowledgement's mode at `rs.cfg` by
  `snapack_fold` (`wp_step_snapack`'s fold-is-some); the no-loan branch: in boot-pending `cj = capplied` (the premise),
  so the ghost index stays, otherwise `gc = rs.cfg`; the apply-response loop re-derives the tie per step
  (`ownRawNode_bootPendR_g`: `applied ≤ applying = delivered ≤ capplied`). `node.run` supplies the premise:
  `advanceP` carries `node.Advance`'s boot premise (`L = none → bootPendV γ.raft ca cfg → n ≤ ca`), and `runCfg`
  gains `rs.bpend = true → rs.mode.isDyn ∧ rs.capplied = ca ∧ bootPendV γ.raft ca rs.cfg` (`runCfgR_bpend`).
  `bootPendV` (`InvNodeChan`) is `bootPend` at raft's names (`bootPend_V`, `bootPend_of_V`, private in
  `InvNodeRule`, used through `import all`).
- **Item 2 done (`node.ApplyConfChange`).** A node not boot-pending in raft can hold a boot-pending view (the
  regular case lands on a prefix when the decisions in the bootstrap range remove voters). So the boot case takes
  `applyChange o' v.membership = some m'` (owner's approval, posted on #50; the `o` half derived:
  `memApply_addNew`, `listToSet_take_succ`). Raft's boot arm takes a flag `b'` (stays boot-pending: `b' = true →
  k+1 < bootLen`, `b' = false → G' = cs'`; post `bpend := rs.bpend && b'`); `confcP`'s payload adds `DynCCBoot`
  (at a boot-pending view: `ca = k`, the decided fold through the entry, the flag); `runCfg_confc` returns the arm
  (`bpend = false`: the regular one; `bpend = true`: the boot one, `capplied = ca = k` from `runCfg`);
  `headRest_cfg`'s wand is over any `bpend`. The node API proof: both cases give the decisions to `k`, the two
  effects, a membership `m''` at `k+1` (`confAt_fold_impl` gives the fold) and the view after; the regular case at a
  boot-pending view has `v.applied = k` (its premise) and `G' = stOf m'`, `b' = false`.
- **Left: item 3, the restart** (both `sorry`s: same work twice, `RestartNode.wp_proof` repeats
  `NewRawNode_restartAt_impl`'s construction). Plan:
  1. `rawNodeRestarted` (`RawNodeStartSpec.lean`) gets `bpend := decide (bootPend γ a m)` (or a parameter `b` the
     callers set). `restartAtSpec`'s pre `confAt γ a m` becomes `confAt γ a M ∗ ⌜M = m ∨ bootPend γ a m⌝`
     (ghost configuration `stOf M`, tracker `stOf m`, from `confStateIs csm m`); the scoped callers
     (`sc = some md`) pass `M = m` and need `¬ bootPend γ a m` for `bpend = false` (`RestartScopeOk` gives the
     simple configuration over the names' voters: the whole bootstrap set, so `bootPend_ne_full`), or the scope
     takes the premise (ledger).
  2. In `NewRawNode_restartAt_impl`: `g := ⟨a, stOf M, fp, MA⟩` with `MA`/`HfoldA` from `confAt γ a M`; the record's
     `cfg := stOf m`; `ownRawNodeAt_intro`'s `Hcftie`: `M = m` and not boot-pending, `RNTie.of_eq`; boot-pending,
     `BootPendR` (follower; `applied = max b Applied ≤ a`; `a < bootLen ≤ σ.last ≤ commit`? check `Hboot`
     `γ.bootLen ≤ σ.last` against the restart commit `σ.rcommit`, which `BootPendR` needs (`bootLen ≤ committed`);
     the bootstrap entries conf entries; an unapplied conf entry at `bootLen - 1 ≥ a`): `ownRawNode_bootPendR`.
  3. The tracker's validity (`Hval`, `Hres`, `restore_of_confStateIs`) came from `confAt γ a m`; at `m = bootPfx γ a`
     take it from the simple membership (`memValid_simple`, `a > 0`), and for `a = 0` (the empty conf state:
     `bootPfx γ 0 = simple ∅`, not `memValid`) the empty restore (`confchange.Restore.spec_empty`, `newRaft.lean:84`,
     `ConfStateOk`'s other disjunct): check that `NewRawNode.spec`'s raw triple admits it, else a ledger entry.
  4. The post's `restartR … (stOf m)` reads the protocol state at the ghost configuration: `stOf M` (as bp6's `Ready`
     specs, `toRState rs fp s gc`); `NewRawNode_restart_impl` then wraps both cases, and `RestartNode` the same.
  Then the regenerations (`gen-raft-tla`, `copy-part` RaftNoAx/KvRaft, `gen-link` all modes, `gen-init`), the full VM
  build and the gates. `apply-viewrow` was not on `lean` at bp7: the etcd sites wait.

**Session bp8 (2026-12-04; the restart).** Branch `raft-bootpend-wip/2026-12-04` (on `origin/lean` merged at
`5eea8817e0`). Both `sorry -- BOOTPEND` removed: `grep -rn BOOTPEND Proof Spec` is empty, no `sorry` added.

- **`bootPend` strengthened** (owner's option (1), ledger entry of 2026-12-04, session bp8): `γ.bootConf` (new, sealed:
  every bootstrap entry a conf entry) and `W64 0 ∉ γ.bootVoters`. Without the first, `BootPendR` (a conf entry past
  `a` committed and unapplied) has no source at the restart, and `cluster_alloc_run`'s normal bootstrap entry made
  `confView`'s second case a view no proof could close; without the second, the tracker's restore (`Restore` skips id
  `0`) is not `stOf m`. `bootPendV` the same at raft's names. The node-API texts and `confView` are unchanged.
- **The restart.** `NewRawNode.restartAtSpec` (internal) takes the cluster's membership `M` apart from the tracker's
  `m` (pre `confAt γ a M`; premises `M = m ∨ bootPend γ a m`, `bootPend γ a m → γ.bootLen ≤ σ.rcommit`; the scope's
  `¬ bootPend γ a m`; post `restartR … (stOf M)`). The ghost part is at `⟨a, stOf M, fp, MA⟩`, the tracker `stOf m`;
  `rawNodeRestarted`'s `bpend := decide (bootPend γ a m)` (classical); the tie: `bpend = false` gives `M = m`,
  `bpend = true` gives `BootPendR` by `ownRawNode_bootPendR` (follower, `a < bootLen ≤ σ.rcommit`, the conf entries).
  The tracker's premises of `NewRawNode.spec` (`restoreM … = some (stOf m)`, the size bound, `ConfStateOk`) come from
  `RestartTracker.lean` (new defs module, shared by `RawNodeStart` and `RestartNode`): `m = M` valid by `confAt`, or the
  prefix (`memValid_simple` for `a > 0`, the size from `readyFits`; the empty restore at `a = 0`, `ConfStateOk`'s
  second disjunct). `RestartNode.wp_proof` repeats it, and gives `runCfg`'s boot fact (`bootPend_V`).
  `NewRawNode.restartAtApiSpec` (antithesis) takes `¬ bootPend γ a m` (scope change, approved; the harness's
  `node__start` refutes it from its nonempty voters).
- **Parts.** `RaftNoAx`'s own `ApiVocab.lean` lacked bp5's `bpend` field and its own `RawNode__ProposeConfChange.lean`
  bp6's tie: both brought up to the main tree's; KvRaft re-copied. Copies regenerated with Perennial at the pin
  (`PERENNIAL_DIR` on a worktree of the pin: a symlinked `.lake/packages/perennial` breaks `vmlake`'s rsync).
- **Not building (all predating bp8, from bp3/bp4's texts):** the etcd server's sites (`NodeBridge.lean:391/517/627`,
  `EtcdServer__applyConfChange.lean:801/825`: `nodeConfig_confAt`'s `bootLen ≤ v.applied`, which the server cannot
  supply: `srv_confAt_simple` holds the cluster's membership at every index, but a boot-pending view's is the prefix,
  so they need `apply-viewrow`'s row), and raft's trace check in `RaftTla/` (`tracecheck/Cluster__app.lean:223`,
  `Cluster__handleReady.lean:347`: `nodeConfig_confAt`; `ProbeALinked.lean:81`: `node.Advance`'s boot premise), which
  need the harness to carry `bootLen ≤ v.applied` for its views (its nodes start past the bootstrap log).

**Session bp9 (2026-12-04).** Branch `raft-bootpend-wip/2026-12-04`, `origin/lean` (`9dc03461a6`) and
`apply-viewrow/2026-12-04` (`dd93e07c6b`) merged; lands after `apply-viewrow`.

- **Raft laws** (`InvNodeRule.lean`, proved): `nodeConfig_confAt_notPend` (a view not boot-pending is `confAt`:
  `nodeConfig_confView`'s second case refuted), `bootPend_not_full` (the whole bootstrap log's simple membership,
  voters distinct, is not boot-pending; from `bootPend_ne_full`), `BootIds`/`bootVoters_ids` (the bootstrap voters
  from a committed log adding the peers, no contexts: the server's `srvBootLogOk` has none; `bootVoters_bootLog`
  now its corollary).
- **The trace check** (`RaftTla/.../tracecheck/`): `tcWorld`'s pure part gains `W.cl.bootLen = W.boot.length`
  (from `probeA_alloc`); `tcWorld_notBootPend` refutes every boot-pending view at `tcMem`; `Cluster.app` and
  `Cluster.handleReady` use it for `nodeConfig_confAt_notPend`, `node.Advance`'s and `node.ApplyConfChange`'s boot
  premises, and their disjunctive preconditions; `probeA_round`'s work hands back `¬ bootPend` with its view.
- **The etcd server** (on apply-viewrow's row `v.membership = simple cfg`): `srv_notBootPend` (`SrvRaftLog.lean`,
  from `srvRaftLogInv`: the boot log committed, of the bootstrap log's length); `NodeBridge`'s
  `raftApplyCC_of_isNode` (the boot premise, the `confAt` disjunct), both `Advance` sites (the boot premise; the
  no-snapshot one's view-index `confAt` by `nodeConfig_confAt_notPend`); `bootstrappedRaft__newRaftNode`'s
  `RestartNode` call (`confView`'s `confAt` side from the boot's `confAt`). `EtcdServer__applyConfChange` needed
  nothing past apply-viewrow.
