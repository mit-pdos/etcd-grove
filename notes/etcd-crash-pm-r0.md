# R0: does raft's refinement let a gated follower's tracker be a boot prefix?

Agent PM-R0 of etcd-grove-03, 2026-12-04. Read-only probe for stage R0 of `notes/etcd-crash-pm.md` (§2.4, §5).
Tree: this branch (`etcd-crash-pm/2026-12-04`), main tree `Proof/go_etcd_io/raft/v3/` (paths below are relative to it).
No Lean was run.

## START HERE

- **Answer: half yes.** The protocol layer already ignores a follower's configuration. The code-to-protocol
  bridge does not: it ties the physical tracker to the ghost configuration with an unconditional equality, for
  every role. So "boot-pending" is more than a spec variant, but it changes no `Protocol/` file.
- **Protocol layer (no change needed):** `StepC c` reads `c` only in candidate and leader rules: `campaign`,
  `win`, `lose`, `commit`, `sendApps`, `readSingle`, `readReleaseSingle` and `readAck`. `StepR` reads `r.cfg` in
  the same rules, plus `advance` and `applyConf`, which read the *ghost* configuration. `RInv` holds only the
  ghost configuration (`RInv.cfg` is the fold at `cidx`). It already has the campaign gate (`RInv.cand`: no conf
  entry in `(applied, commit]`). `CfgOverlap` is pure, over the ghost folds. `RefinementDyn` reads only `r.cfg`
  (ghost). Granting votes, `MsgApp`, heartbeats, `ReadIndex` forwarding, `MsgSnap` and PreVote responses all go
  through rules that do not depend on the configuration.
- **Bridge (needs changing):** `ghostRestM`'s dynamic case requires `g.cfg.cfg = c`, where `c` is the struct's
  tracker configuration (`StepGhostMode.lean:721-728`). `ownRawNode` passes the same `cf` to `Hphys` and `Hghost`
  (`InvRawnode.lean:3851-3852`). Every branch of `raft.Step` delivers `StepCD c`/`StepCDS c`, whose `StepR` half
  is stated only for ghost parts with `g.cfg.cfg = c` (`StepLemmasR.lean:579-585`, `:650-657`). The tie has 29
  uses in about 17 files (list in §2).
- **Smallest change (R1'):** make the tie a disjunction, `g.cfg.cfg = c ∨ BootPend γ g c s`. `BootPend` says: a
  follower, `c = simple (boot voters take k) ∅` with `k < bootLen`, and boot entry `k+1` committed and unapplied
  (the gate). Add `StepCF.recfg`: a `StepCF` derivation from a follower is a derivation at any configuration,
  since `StepCF` has no `campaign`/`win`, so no rule that reads `c` can fire. Fix `StepCD.frame`/`StepCDS.frame`
  with it, and handle the few branch producers that do not go through `frame`. Then add the new restart variant
  and the `ApplyConfChange` variant (§3). hup is already gated in Lean (`raft__hup.lean:81,87`: `promotable`,
  then `hasUnappliedConfChanges`), so a gated node's campaign branch is a contradiction.
- **Estimate: 3-5 sessions** for R1, against the plan's 4-6. That is 1 for the tie, `BootPend` and `StepCF.recfg`;
  1-2 for the `StepCD`/`StepCDS` producers, MsgStorageApplyResp, MsgSnap/applySnap and hup/TimeoutNow; 1 for the
  restart variant (newRaft with a prefix `ConfState`, `k = 0` included); 0.5-1 for `ApplyConfChange.specBoot`
  down to `raft.applyConfChange`. **The risk** is producers that build `StepR` from `hc` directly rather than
  through `frame`. 52 files mention `StepCD`, but most only pass it on.
- **Touches:** raft's API (`RNState` gets `bpend`, or a sealed predicate: `ApiVocab.lean:269`); `etc/api/raft.txt`
  is unchanged unless a new module is added; Link entries for the new variants
  (`etc/link-lean-first*.txt`, `gen-link.py`). Copies are regenerated, never edited: `RaftTla/` (15 files hit,
  `etc/gen-raft-tla.py`), `RaftNoAx/` and `KvRaft/` (15 each, `etc/copy-part.py`, then `--part KvRaft`).
  Collections: `raft`, `raft-noax`, `tracecheck`, `kvraft`, `kvraft-udp`, `server-raft` and the `etcd-*` ones get
  new roots. No axiom changes, so baselines should not move. RaftWitness has its own raft proof and is not touched.

## 1. Evidence: the protocol layer is configuration-blind for a non-campaigning follower

| Where | What reads the configuration |
|---|---|
| `Protocol/StepC.lean:410-414` | `campaign`: `id ∈ c.voters`, peers = `c.voters \ {id}` |
| `Protocol/StepC.lean:441,447` | `win`: `JQuorum c`; snapshot destinations in `c.ids` (leader) |
| `StepLemmasR.lean:89` (StepCF `lose`) | `JLost c`: candidate only |
| `Protocol/StepC.lean:527,533` | `commit`, `sendApps`: leader |
| `Protocol/StepC.lean:606-617` | `readSingle`, `readReleaseSingle` (`CfgSingle c id`), `readAck` (`JQuorumAcked c`): leader |
| `Protocol/StepR.lean:167-215,290-298,391-404` | the same rules at `r.cfg.cfg` |
| `Protocol/StepR.lean:432-466` | `advance`/`applyConf`: `CfgKeep … r.cfg`, `ccStepB op r.cfg`, i.e. the **ghost** configuration (stays full in boot-pending; a boot `AddNode` of an existing voter is a no-op, `srv_confAt_simple`) |
| `Protocol/StepRInv.lean:346-358` | `RInv.cfg`: ghost fold at `cidx`. `RInv.cand`: a candidate has no conf entry in `(applied, commit]` (the gate) |
| `Protocol/RefinementDyn.lean:200-229` | `dynEnv γ id r.cfg.cfg`: ghost only |

Every other rule (`higherTerm`, `grantVote`/`rejectVote`, `appAccept`/`appStale`/`appReject`, `heartbeat`,
`propForward`, `snap*`, `readFwd`, `readPend`, ...) is independent of the configuration. The code side matches:
a follower's `r.trk` uses are `promotable()` (in `tickElection`, `hup` and `MsgTimeoutNow` through `hup`),
`reset()`'s `Visit`/`ResetVotes`, and `switchToConfig`/`restore`. `reset()` is generic over `ownTrackerC c`.
`ownTrackerC` requires only `CfgInv` (`InvTrackerC.lean:219-229`), so an empty tracker (`k = 0`) is allowed.
`Hvoter` (`InvRaftPhys.lean:1537`) constrains only candidates and pre-candidates. The prefix tracker shape
already exists: `RawNode__Bootstrap.lean:467` (the `ps.take k` loop invariant).

Raft's `hasUnappliedConfChanges` spec (`Spec/…/raft__hasUnappliedConfChanges.lean`, the fab00c0 rule) holds
in boot-pending. raft restarts with `applied = σ.b = 0`, because etcd sets no `Config.Applied`. The boot entries
`k+1..bootLen` are conf entries in `(applied, committed]`, because `bootLen ≤ σ.rcommit`. The gate also stays
true while pending: raft's `applied` only reaches what the app applied before `Advance`, and the app's
`ApplyConfChange` of entry `bootLen` is what ends `bpend`.

## 2. Evidence: the bridge ties tracker and ghost for every role

- `StepGhostMode.lean:725`: `γ.dyn = some … ∧ g.cfg.cfg = c ∧ RInv …` (`ghostRestM`, dyn case).
- `InvRawnode.lean:3851-3852`: `ownRaftPhysCV cf cf.voters` and `ownStepGhost … cf` share `cf`.
- `StepLemmasR.lean:347` (`StepCF.toR` needs `r.cfg.cfg = c`), `:583` (`StepCD`), `:654-656` (`StepCDS`).
- The other uses of the tie: `RawNodeAtScope.lean:271,281,373-380` (`ownStepGhost_cfgScope`, exported:
  dynamic means `rs.cfg.cfg = c`); `StepEndRole.lean:490-593` (modes without conf changes, not the server's);
  `StepEndIp.lean:619` (hup end); `StepEndNetK.lean:267` (`MsgTimeoutNow`); `RawNode__TransferLeaderAbs.lean:171,202`
  (leader only); `InvNodeRun.lean:1241` (`applyCCOkC_stepR`); `raft__Step/{AppRespMid:49, VoteWin:47, MsgProp:217,234,
  MsgVoteResp:487, prevote_lemmas:152}`; `TracedWinGhost.lean:87,155`; `StepGhostMode.lean:1435`;
  `InvRawnodeReady.lean:3003`. Leader and candidate sites stay as they are, since `BootPend` implies follower.

## 3. The smallest raft change (R1')

1. `BootPend γ g c s` (defs module): `s.role = .follower`; `c = CfgM.simple (listToSet (γ.bootVoters.take k)) ∅`
   with `k < bootLen`; boot entry `k+1` (a conf entry, from `γ.reBoot`) at an index in `(applied, commit]`.
   `ghostRestM` dyn becomes `(g.cfg.cfg = c ∨ BootPend γ g c s)`.
2. `StepCF.recfg`: a derivation from a follower start stays at followers, so it is a `StepCF c'` derivation.
   `StepCD`/`StepCDS` quantify over the disjunction. `StepCD.frame`/`StepCDS.frame` take the new case through
   `recfg`. The branch producers not built by `frame` each need checking: `MsgStorageApplyResp` (follower `advance`,
   which keeps `BootPend` because `applied` does not pass `k+1`), `MsgSnap` (restore keeps the tracker under the
   fab00c0 fork; `applySnap` installs the snapshot's configuration, ending `BootPend` with `c' = g'.cfg.cfg`), and
   hup/`MsgTimeoutNow`, which `hasUnappliedConfChanges = true` refutes.
3. `ownStepGhost_cfgScope` gets the disjunction. Its callers outside raft are linking modules, so check them with
   `etc/importers.py --uses ownStepGhost_cfgScope`.
4. API: `RNState.bpend : Option Nat` (default `none`), and `rawNodeRestarted` with `bpend := some k`.
   `NewRawNode.restartSpecPfx` and `RestartNode.specPfx` take `confStateIs csm (bootPfx γ k)`, `σ.b = 0`,
   `k < bootLen ≤ σ.rcommit` and `confAt γ a m` (full `m`). The existing `restartSpec` is the corollary at `bpend = none`.
   `node.ApplyConfChange.specBoot` (and `RawNode`'s, and `raft.applyConfChange`'s `ApplyCCOkC` at `c ≠ g.cfg.cfg`)
   handles two cases. A boot entry `j ≤ k` is a tracker no-op. Entry `k+1` gives `pfx (k+1)`, returns
   `confStateIs cs (bootPfx γ (k+1))`, and leaves the view's membership full.
5. Risks: `confchange.Restore`/`newRaft`'s spec at an empty or prefix `ConfState` (`k = 0`: no voter; newRaft's
   `assertConfStatesEquivalent`). And a producer that uses `hc` beyond `toR` (step 2), which would add one site
   per such branch.

Rejected alternative: make the ghost follow the tracker, by changing the server cluster's `c0` from the full
boot configuration to a prefix. `CfgOk c0` needs an incoming voter, so `k = 0` (CS-26's reachable case) cannot be
expressed that way. It would also rewrite `srv_confAt_simple` and every server use of `confAt … (simple cfg)`.
