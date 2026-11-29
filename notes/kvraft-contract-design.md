# kvraft over raft's documented storage contract: design (#64, 2026-11-29)

Design only: nothing here is built or proved. It builds on #63 (the stale-config campaign fix on both
raft forks, `raft37-goose-lean-a2-stalecc` @`fab00c062c52` and `raft37-goose-lean-noax-wire-core-stalecc`
@`8f8a8e6f3b82`, and the branch `raft-stalecc/2026-11-29`, whose `hasUnappliedConfChanges` spec answers
`UnappliedConf` while the model's `StepR.campaign` guard is still the old `NoConfIn`). Line numbers are
`origin/lean` at `2a0f34df41`.

**Final shape (2026-11-29, the project lead's decision before landing; supersedes §4's second entry
point and §5's second theorem).** There is one driver and one theorem. `RunNode` (`Replica.run`'s write,
`examples/raft/kvraft/split.go`) takes the split for every Ready with no snapshot whose term and vote
are unchanged: the two durable writes in README order (the entries with the previous HardState, then
the new HardState), every time, with no random choice (per Ready the split's crash states, {before,
after, entries with the old HardState}, contain the atomic image's, {before, after}, so the coin flip
added nothing). Only a term/vote change or a snapshot is written atomically. A commit-only change is
still written one time in two, and the first write is skipped when the Ready has no entries.
`RunNodeContract`, `runContract`, `cmd/kvraft_contract`, `kvraft_contract_robust` and
`etc/tcb-collections/kvraft-contract.txt` are gone; `kvraft_robust`, its statement text unchanged, now
verifies the split-write program, and the always-atomic program is no longer separately verified.
Not covered: a torn entry prefix, a term/vote change torn from its entries, a snapshot apart from its
HardState.

## 0. Summary and the decision to review

* **Tier 1 (proposed for #64).** Drop `S.wcommit ≤ σ.commit` from `StorageHolds`. A restart may then
  present any commit index from the base up, including one below a Ready whose entries survived. Raft's
  proof stops needing a durable reconfiguration fact: I1 (of two conf entries, the first is below the
  commit) is read only at a candidate or a leader, and the fix's guard establishes it at the campaign.
  `durI1` and `RaftState.wcommit` go.
  The new driver writes a Ready as two durable writes, the log (entries) first and then the HardState,
  when the Ready leaves the term and vote alone and has no snapshot. It writes the atomic image
  otherwise (until the final shape above, also when a random choice picked the image). A commit-only
  change stays unsynced one time in two, as today.
* **Tier 2 (not proposed for #64; estimated separately).** Under the README, a Ready that raises the
  term *and* carries entries may also be torn: the entries survive and the term and vote do not. A
  restart then sees log terms above its term. That breaks raft's `TermsLe` (`ownRaftGhost_terms_le`,
  `durPers`'s term bound). It also breaks the batch-atomic *enter*: the batch's vote promises would be
  durable in ghost and lost on disk. Fixing it means splitting `readyEnter`, adding a new crash law, and
  a new election lemma ("a candidate whose log holds an entry of a higher term cannot win"). §6 has the
  sketch.
* **Tier 3 (not proposed).** A prefix of one Ready's entries (a WAL with per-entry records and torn-tail
  truncation). On the raft side this needs an *enter a prefix of a batch* law. On the file side, the
  per-byte crash rule (`examples/osfs/semantics/data_crash_candidates.go`) lets an unsynced appended
  record survive as any byte mix, so a decoder rejects a torn record only under a no-collision premise
  (the WAL proof's `NoCollisionFrom`, SpecPlan's `ServerStorage.diskOk`). Tier 1's driver needs neither:
  it uses `durable.Write` twice, which is already proved over `fsExt`.

The coordinator's call: Tier 1 only, with the driver restricted as above, the remaining README
behaviours stated as such in the packet; or Tier 1 + 2 together.

## 1. The new `StorageHolds`

**Where it lives.** Edit the main tree's `Proof/go_etcd_io/raft/v3/NodeApiVocab.lean:126-146`. The issue
cites `RaftNoAx/.../NodeApiVocab.lean`, but that file is a generated copy (`etc/copy-part.py`), as are
`KvRaft/Proof/go_etcd_io/raft/v3/NodeApiVocab.lean` and `RaftTla/...` (`etc/gen-raft-tla.py`). Rerun both
scripts after the edit. The same holds for `RestartNode.lean` (spec `Spec/go_etcd_io/raft/v3/RestartNode.lean:39-41,122`,
proof `Proof/go_etcd_io/raft/v3/RestartNode.lean`). The spec plan has an independent analogue,
`SpecPlan/Spec/go_etcd_io/raft/v3/Model.lean:247-283` (`Durable.wcommit`, `StorageHolds`), and its WAL
crash law `SpecPlan/Spec/go_etcd_io/etcd/server/v3/storage/wal/Api.lean:66-80` bounds the commit below
by `wcommit`. Change both through a ledger entry (`notes/specs-only/ledger.md`) first.

**Text (Tier 1)**:

```lean
/-- **At a restart, the storage holds `S`** (candidate 12 §2, with the user's amendment of review
1's R1): its log starts at a point `σ.base` at or above `S.base`, within `S`'s log (the term at
it `S`'s), with `S`'s entries above it; its hard state is `S`'s term and vote with a commit index
anywhere from the base up to `S`'s; its snapshot, if any, at an index in `[σ.base, σ.commit]`, and
present if the base passed `S`'s.

The commit may lag `S`'s arbitrarily. Raft's README (step 1) has the client write a `Ready`'s entries
before its hard state, atomically only "if persistent storage supports atomic writes", so a crash
between the two keeps the entries without the commit index that covered them; and `MustSync` lets a
commit-only change go unsynced. The term and vote are `S`'s: a `Ready` that changes them is entered
only once its hard state is durable (raft's `MustSync`, README step 2: no message before it).
(2026-11-02 to #64: a lower bound `S.wcommit`, the commit of the last batch that wrote the log, which
the restart needed for I1 at its commit; since the campaign guard of the stale-config fix
(`UnappliedConf`: no two conf entries past `applied`) a restart needs no reconfiguration fact,
`notes/decisions.md`, "A restart at any commit: the campaign guard instead of `wcommit`".) -/
def StorageHolds (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
  σ.b ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ σ.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)
```

The only change is the conjunct `uint.nat S.wcommit ≤ σ.commit`, which goes. Positional destructuring
in clients drops one name. `RestartNode.spec`'s text stays the same: it names `StorageHolds S σ` inside
the AU's precondition (`RestartNode.lean:122`). Its docstring loses nothing. Drop the premise
`uint.nat S.wcommit ≤ uint.nat S.commit` from `StorageHolds_durContents.law`
(`RawNodeStartApi.lean:126-128`).

**Why this is what the README guarantees** (README at the pin, "Usage"):

* *Entries before HardState* (step 1, "Entries first, then HardState and Snapshot"): the durable
  log may be that of a batch whose hard state is not durable. With the Tier 1 driver, the client
  enters such a batch once its entries are durable (§4). The durable state `S` then has the batch's
  log and commit, while the storage still has the previous hard state, whose commit is lower. The
  relaxed bound `σ.commit ≤ S.commit` allows that. Today's `wcommit ≤ σ.commit` forbids it.
* *HardState possibly from an earlier Ready*: Tier 1 allows the earlier Ready's commit but not its
  term or vote, so the term and vote match `S`'s (`σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote`). A
  Ready that changes either is written atomically by this driver. The README allows more (Tier 2).
* *Commit-only changes unsynced when `MustSync` is false*: already allowed today. A commit-only batch
  is entered without a write (`RaftState.next` keeps the log), and `σ.commit ≤ S.commit` lets the
  storage lag.
* *Term and vote synced before messages* (step 2): the conjuncts on term and vote. A batch is
  entered at the latest at the write that makes its term and vote durable, and its messages go out
  after that (`readyEnterLive`), except a leader's (`readyLeaderMsgs`), which carry no promise.
* *Snapshot*: the README orders it after the HardState, but etcd writes it first. This driver always
  writes a Ready with a snapshot atomically, so the snapshot conjuncts are unchanged.

## 2. The durable invariant

**Today.** `RInv.i1` (`Protocol/StepRInv.lean:273`) is I1 of the full log at the commit, at every role.
A restart builds `RInv` at its stored commit `c`, so it needs I1 at `c`. That I1 comes from the durable
half: `durI1 γ S S.wcommit` in `ownDurGhost` (`Protocol/GhostState.lean:3289-3300,3416`) and in every
queued batch's `batchOk` (`:3319`). `durI1_rebase` moves it to `c ≥ wcommit` (`Protocol/Enter.lean:550-585`,
`raft_restart` `:1530-1553`). That requirement is why `StorageHolds` has `wcommit ≤ σ.commit`
(decision "The restart's lowest commit: `wcommit`", `notes/decisions.md:27321`).

**New (two sentences).** Nothing durable replaces `durI1`: it, `RaftState.wcommit` and every
`wcommit` hypothesis go, and `RInv` loses `i1`. I1 is needed only at a candidate and at a leader. A
leader has it from I3 (`ConfI1_of_drop_le`, as `RInv_propose` already uses). A candidate has it from
a new conjunct of `RInv.cand`: at most one conf entry past `applied`
(`confCount (r.full.drop (uint.nat r.applied)) ≤ 1`), which is the fix's campaign guard.

```lean
structure RInv (dec : CCDec) (c0 : CCState) (r : RState) : Prop where
  ...                                   -- full … cfg unchanged; `i1` removed
  i3 : r.p.role = .leader → ConfI3 r.full (uint.nat r.pci) (uint.nat r.applied)
  cand : r.p.role = .candidate →
    r.snap = false ∧ NoConfIn r.full (uint.nat r.applied) (uint.nat r.p.commit) ∧
    confCount (r.full.drop (uint.nat r.applied)) ≤ 1
```

`StepR.campaign` (`Protocol/StepR.lean:155-167`) gains the premise
`confCount (r.full.drop (uint.nat r.applied)) ≤ 1`. `PreGuard` (`StepLemmasR.lean:544-548`) gains the same
conjunct over `fp ++ sents ++ uents`. `dynEnv`'s I1 conjunct (`GhostState.lean:161`) becomes
`s.role ≠ .follower → ConfI1 …`.

**Safety argument.**

1. A node's commit index is a lower bound on the cluster's committed log: `commitIn` and
   `isCommitted` are per prefix, so any index from the base up to the durable commit is a sound
   commit index after a restart. The restart already lowers the commit, from `S.commit` to `c`. The
   only reason `c` was bounded below by `wcommit` was I1.
2. Every leader keeps I3: every conf entry is below `pci`, and at most one is past `applied`.
   `propose` re-establishes it through `stepLeader`'s loop (`pendingConfIndex`). So of two conf
   entries in a leader's log, the first is applied by that leader and therefore committed. The fix's
   comment relies on this fact; the proof never needs it at a follower.
3. Election safety in the dynamic mode (I2) reads a candidate's campaign record `campDyn`
   (`GhostState.lean:140-143`). It needs three things: `CfgAt (F.take k) c` (the candidate's
   configuration is the fold of its committed prefix up to its commit `k`), `commitIn F k`, and
   `ConfI1 F k` (at most one conf entry past `k`). `LeaderCompleteness`'s `far_newer`/`far_older` then
   put any committed configuration within one change of the candidate's. Losing the commit index
   breaks only the third: in #63's scenario the restarted log holds two conf entries past the stored
   commit, and the old guard (no conf entry in `(applied, commit]`) let the node campaign. **This is
   where the fix's guard is used:** `UnappliedConf`'s second disjunct (two conf entries past
   `applied`) refuses that campaign. Every campaign therefore has
   `confCount (F.drop applied) ≤ 1`, hence `ConfI1 F applied`, hence `ConfI1 F k` because
   `applied ≤ k` (`ConfI1.mono`). The first disjunct (no conf entry in `(applied, commit]`) still
   gives the `CfgAt` fact, as today. A single conf entry above a lost commit index is allowed, as
   before: one change apart, the majorities of the two configurations still overlap, which is the
   existing I2 argument.
4. Concretely, the guard enters in `stepCD_hup` (`StepLemmasR.lean:844`). After #63 it discards
   `UnappliedConf`'s second disjunct (`fun h => Hno (.inl h)`). The new bridge lemma
   `confCount_of_unappliedLogEnts` turns `¬ 2 ≤ countP (unappliedLogEnts …)` into the new premise,
   using `base ≤ applied` (no pending snapshot). `PreGuard` carries it across a pre-vote, because Go's
   `stepCandidate` campaigns without re-checking. A pre-candidate's log and commit do not change
   (any `MsgApp`, heartbeat or snapshot at its term makes it a follower), and `applied` only grows
   (`confCount_drop_le`). `RInv_campaign` stores it in `cand`. It is consumed in three places:
   `RInv_win` (the new leader's I3 second half, `StepRInv.lean:613`, today
   `H.i1.confCount_drop hg`); `RInv.cand_cfg` (`:1111`); and `ownRaftGhostR_env`'s candidate branch
   (`RefinementDyn.lean:209-214`), which gives `dynEnv`'s I1 at the win (`Refinement.lean:967`).
5. With `DisableConfChangeValidation` the fork's guard scans only `(applied, committed]`. That case
   is not in scope: `RestartNode` takes `cv.DisableConfChangeValidation' = false`, and #63 discharges
   the branch through `HnoCCV`.

So the restart needs no I1, `durI1_rebase` and the `ConfI1` output of `raft_restart` go, and
`StorageHolds` loses its lower bound. A restart at a lower commit with two conf entries above it is
reachable. It is safe because such a node never campaigns until it learns the commit index and
applies the first entry.

**Fallback, if a follower turns out to read `dynEnv`'s I1** (I found none: the readers are the win,
`Refinement.lean:967`, and a leader's sends, `:1701`, `StepGhost.lean:1227`). Keep `i1` at a ghost index
`kc` with a commit witness instead of at `p.commit`: `kc` is the highest commit the node's durable log
was written at, which is `wcommit` under another name. That keeps `durI1` but changes nothing in
`StorageHolds`. It costs about 2 more days.

## 3. What breaks

From reading, and from `etc/importers.py --uses {ConfI1,durI1,wcommit,StorageHolds,PreGuard,PreGuardF,
ownStepGhost_i1,dynEnv}` over `Protocol/StepC.lean`: 64 modules mention one of these, plus the three
copies. `--count`: an edit to `Protocol/RaftState.lean` or `GhostState.lean` rebuilds 6,241 modules, one to
`StepRInv.lean` 3,619, one to `NodeApiVocab.lean` 2,931 (VM builds only).

Top five:

1. **`RInv` loses `i1` and gains `cand`'s third conjunct** (`StepRInv.lean:264-275`). Every anonymous
   constructor of the 11-field structure breaks: `RInv.frame`, `commitUp`, `RInv_keep`,
   `RInv_campaign` (`:563`), `RInv_win` (`:572-613`), `RInv_propose` (`:615-690`), `RInv_appAccept`
   (`:1097`, plus `AppKnow`'s I1, now unused), `RInv_snapRestore` (`:855`), `:789`, `:870-879`, `:899`,
   `:914`, `RInv_init`, `RInv.cand_cfg`, `RInv_stepR`. `⟨-, Hn⟩ := HI.cand` breaks in `InvNodeRun.lean:1503`
   and `TracedNodeRun.lean:835`. The restarted and started `RInv` drop their `ConfI1` goal
   (`RestartNode.lean:813`, `RawNodeStart.lean:873`).
2. **`StepR.campaign` and `PreGuard`.** The new premise is added at `StepR.lean:155` and its `apply`
   sites (`:485`, `:542`). The extended `PreGuard` and `PreGuardF.step` break their users
   (`AdvanceAbsStep.lean:299-542`, `TracedRawNodeAdvance.lean:628-1763`, `RawNode__ProposeAbs.lean:175`,
   `TracedRawNode.lean:603`, `TracedUntracedRaftStep.lean:179`, `StepGhostMode.lean:64,456-461`) and
   `stepCD_hup` (`StepLemmasR.lean:844`). **Spec text changes:** `PreGuard` appears in
   `Spec/go_etcd_io/raft/v3/raft__Step.lean` and `raft__tickElection.lean`, so their interfaces move.
3. **`dynEnv`'s I1 becomes role-guarded** (`GhostState.lean:153-166`). Its producer is
   `ownRaftGhostR_env` (`RefinementDyn.lean:197-221`: leader from I3, candidate from `cand`, follower
   vacuous). Its readers are `Refinement.lean:967-972,1509` (win) and `:1701-1706` (leader).
   `StepGhostMode.lean:865-900` (`ownStepGhost_i1`, the cut's I1) goes.
4. **`durI1` and `wcommit` go.** In `GhostState.lean`: `durI1`, `durI1_init`, `batchOk`'s and
   `ownDurGhost`'s conjunct (`:3289-3319,3416`), and the `Countable` encoding (`:3023`). In
   `Protocol/RaftState.lean:41-81`: the field, `RaftState.next`'s `wc`, and `next_wcommit`. In
   `Protocol/Enter.lean`: `durI1_rebase` (`:550`), `raft_restart`'s premise and output (`:1530-1553`),
   and the `HwS` hypotheses (`:1021,1100,1136,2376,2451`). Also `InvApi.lean:3839-3841,4136,4266`,
   `RawNode__ReadyAbs.lean:317`, `TracedRawNodeReady.lean:135`, `InvRawnodeReady.lean` (the cut's
   `batchOk`) and `ClusterAllocRun.lean` (`durI1_init`). Removing the field changes `RaftState`'s
   anonymous constructor (`RaftState.init`). Keep the field unused in M2 and remove it in M6 if that
   eases the build.
5. **`StorageHolds` loses a conjunct.** Clients that destructure or build it positionally:
   KvRaft `RunImage.lean:70-285` (`img_ready_ok` and its snapshot variant, the `wcommit` cases at
   `:131,204,284`), `ImageLemmas`, `RunDmu`, `PersistLemmas`, `StartLemmas`, `TopBoot`, `start`, `Defs`;
   Antithesis `DrainB2Holds.lean:6,73-80` (and the `DrainB2*`, `HarnessDur`, `HarnessStart`, `StartB2`,
   `StepB2`, `node__start` that pass it); server `InvWal.lean:44-153` (`walFresh_holds`,
   `walSave_holds`, `walSaveSnap_holds`) and its users (`WalApi`, `InvRaftNode`, `InvRestart`,
   `NodeStart`, ...); and `RawNodeStartApi.lean:126-128` (the law's premise). The edits are deletions.

Also: regenerate the copies (`etc/copy-part.py` for `RaftNoAx/` and `KvRaft/`, `etc/gen-raft-tla.py`) and
the interfaces of `etc/api/raft.txt`'s modules (`NodeApiVocab`, `Protocol.RaftState`,
`Protocol.GhostState`, `RawNodeStartApi`, `StepLemmasR`, `Protocol.StepRInv`, the two specs). Supersede
the decision at `notes/decisions.md:27321`. Update `issues/raft-commit-lost-with-entries-kept.md`'s
"Proof" section, which says "assumes the entries and HardState of a Ready persist atomically". Add the
SpecPlan ledger entry (Model.lean's `Durable.wcommit` and the WAL crash law's `wcommit` bound).

**Weakening only, checked.** `StorageHolds` sits in the precondition of `RestartNode`'s AU, which the
client proves, so a weaker one is easier to prove. Elsewhere it is a client-side invariant that the
client both assumes and re-establishes (KvRaft `fileHolds`/`kdPhaseInv`, Antithesis
`HarnessDur`/`DrainB2*`, the server's `raftNode.stop` post and `InvWal`), or the conclusion of a raft
law (`StorageHolds_durContents.law`) that only feeds `RestartNode` again. Outside raft, `wcommit` is
mentioned only where the dropped conjunct itself is re-proved (KvRaft `RunImage.lean:131-285`,
`DrainB2Holds.lean:76`). No client reads it for anything else. No top-level statement (`kvraft_robust`,
kvraft-udp, the etcd and Antithesis results) names `StorageHolds`, `RaftState.wcommit` or `RInv`. `RInv`
has no importer outside `Proof/go_etcd_io/raft/` (the bbolt `RInv` is another name). So
`kvraft_robust`, etcd and Antithesis see a weakened precondition plus mechanical deletions; their
statements and trust bases do not change.

## 4. The driver

**Where.** Put it in the same package, `examples/raft/kvraft` (this repository; no fork commit), as a
second entry point: `RunNodeContract` beside `RunNode`, both calling one `runNode(..., contract bool)`. The
replica and its proofs are shared, and `kvraft_robust`'s program keeps its behaviour (`contract = false`,
always the image). Workload, cluster configuration, kvcheck and porcupine are unchanged. Retranslate
project `kvraft` (`etc/goose.py --project kvraft`).

**Superseded in implementation (2026-11-29, M4/M5; accepted by coordinator-E): one file, two writes.**
Precisely (with the final shape, at the top: the split is taken for every Ready with no snapshot
whose term and vote are unchanged, in `RunNode` itself): per Ready, either one atomic image, or two
durable writes in README order (first the entries with the previous HardState, then the new
HardState), each written as a whole image; a crash between them keeps the entries and loses the
HardState. This storage cannot produce a torn entry
prefix or a term/vote lag; both are specs-only (`notes/specs-only/ledger.md`, 2026-11-29, #64). A
driver with a WAL-like log file would be a follow-up on the same proof. The two-file scheme below
(an image plus a sequence-stamped `.hs` file, combined at recovery) is replaced by writing **the same
image file twice**, each with `durable.Write`. The first write holds the entries with the previous
commit (`hsE`: the current term and vote, the commit `max(prevCommit, the image's snapshot index, its
prev)`). The second write holds the current hard state, which is the existing `persist`. A crash between
them keeps the entries without the `Ready`'s commit, which is the case the README allows and Tier 1
covers. Recovery, the snapshotter and the file invariant's shape are then the existing ones:
no new decoder, no `seq`, no combine. The proof is two consecutive persists of the one file, the first
entering the batch at a lagging commit (Tier 1's `StorageHolds`), the second moving no durable state.
The two-file draft also had a bug: an image written with the last durable hard state could carry a
snapshot or compaction point above that hard state's commit, which `openStorage` refuses. `hsE`'s
`max` excludes it.

**Files** (per replica, in `dir`, both written with `durable.Write`, which is atomic and durable on
return, proved over `fsExt`):

* `replica-<id>`: the image, as today (`Storage.encode`: hard state, snapshot, log start, entries),
  plus a sequence number `seq` for its hard state;
* `replica-<id>.hs`: a hard state with its `seq`, written only in contract mode.

Recovery (`openStorage2`): decode the image `I` and, if the file exists, the hard state `H`. Take the
log and snapshot from `I`, and the hard state from `H` if `H.seq ≥ I.seq`, else from `I`. Apply
today's checks to the result. A replica starts `seq` at the maximum read plus one.

**The per-Ready choice** (in `run`, replacing `write`/`persist`, `replica.go:157-196`). `dhs` and
`dseq` are the hard state the driver last made durable and its sequence number.

```go
tv := !changed || (rd.HardState.GetTerm() == dhs.GetTerm() && rd.HardState.GetVote() == dhs.GetVote())
switch {
case !write:                              // nothing, or a commit-only Ready left unsynced (MustSync false)
case !contract || snap || !tv || oneIn(2): // the atomic image: entries, HardState, snapshot together
	r.persistImage(hs, newSeq())
default:                                   // term and vote unchanged, no snapshot: separate writes
	if len(rd.Entries) != 0 {
		r.persistImage(dhs, dseq)          // 1. the entries: the log with the last durable HardState
	}
	r.persistHardState(hs, newSeq())       // 2. then the HardState, a separate durable write
}
send(rd.Messages)                          // after both (the leader may still send first, as today)
```

`write` stays as today: required for snapshots, entries and term or vote changes (`MustSync`), one time
in two for commit-only changes (`oneIn`). A commit-only Ready in contract mode therefore goes to the
hard-state file or the image, or is skipped. The snapshotter's `persist` writes the image with the
current hard state and a new `seq`.

**The first-stage driver cannot reach the tier-2 term-0 PreVote panic** (found by the discipline
test, `notes/kvraft-contract-gotest/discipline_test.go` on the design branch,
`TestDisciplineTier2TermZeroPanic`: a first `Ready` raising the term from 0 to 1 with entry 1@1, torn
so the entry survives and the term stays 0; a later rejected `MsgPreVote` panics with "term should
be set when sending MsgPreVoteResp", on the fixed raft too). `RunNodeContract` splits a `Ready` only
when its term and vote are the last durable hard state's and it has no snapshot; every other `Ready`
takes the atomic image, the one marked fallback branch. A torn `Ready` therefore never carries a term
bump. `contract_test.go` runs the scenario as a regression check that the fallback takes it.

**README step 2.** Messages are sent after both writes return. The leader's send-first optimization
stays as it is (`readyLeaderMsgs`). So no message leaves before this Ready's HardState and all earlier
Readys' entries are durable.

**The proof.** `kdFileState`/`fileHolds` (`KvRaft/.../kvraft/Defs.lean:336-372`) cover a pair of files,
two `DurFs.DurSt`s, and say that the decoded and combined pair holds `S`. The existing batch record
(`kdBatchRec`, entered at the sync, `readyCrashEnter` after a crash in the window) moves to the first
write of a split Ready, the image. Its new contents with the old `H` hold the batch's state `S_n` with
the old commit, which is where Tier 1's `StorageHolds` is needed. The second write, the hard-state
file, is a "write that moves no durable state" (`pb = none`), since both its old and new contents hold
`S_n`. New pure lemmas:

* `img_split_ok`: like `img_ready_ok`, with the image's hard state left at `dhs` when the Ready's term
  and vote are `dhs`'s;
* `combine_holds`;
* the decoder spec for the hard-state file.

**The file-system extension suffices as-is.** Only `durable.Write`/`Read` (WalTester's bodied
`durable`, already proved over `fsExt` and copied into `KvRaft/`) are used: no new trusted semantics, no
premise. There is no gap to report. The gap that a WAL-style single file would hit is noted under Tier 3.

**Go test.** Add `contract_test.go`, the issue's discipline test ported to the driver: crash injection
between the two writes. It shows no split with the fixed raft and a split at the unfixed
`e98d795`-style pin.

## 5. The top-level theorem (draft; superseded: no second theorem, `kvraft_robust` covers the split)

In `KvRaft/Spec/.../kvraft/TopLevelRobustness.lean`, beside `kvraft_robust`. `kvraftContractReplicaProgram`
goes in `TopLevelDefs.lean`: `kvraftReplicaProgram` with `RunNodeContract` in place of `RunNode`.

```lean
/-- **kvraft over raft's documented storage contract is robust**: as `kvraft_robust`, with each
replica writing a `Ready` whose term and vote are unchanged as two durable writes, the entries then
the hard state (a crash between them keeps the entries with the previous hard state's commit), or
as the atomic image, chosen at random per `Ready`; a commit-only change left unsynced one time in
two. -/
def kvraft_contract_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions]
    [log_sem : log.NewModel],
  ∀ (cl : ClusterConfig) (dir : GoString) (replicas : List (GoString × state)) (σc : state)
    (g : GlobalState),
    (∀ a σ, (a, σ) ∈ replicas →
      dir ∈ (fsOf σ).fs.roots.map (·.1) ∧
      ∀ c, (fsOf σ).lookup (joinPath dir [c]) = none) →
    let addrs := List.intercalate go!"," (replicas.map (·.1))
    Robustness.Robust
      (replicas.mapIdx fun i p =>
        (kvraftContractReplicaProgram cl addrs dir (W64 ((i : Int) + 1)), p.2))
      [(kvcheckProgram cl addrs, σc)]
      g (threads := 2 ^ 61 + 1) (bound := 2 ^ 61)
```

The premises, extensions and thread bound are `kvraft_robust`'s. Proof:
`KvRaft/Proof/.../TopLevelRobustness.lean`. Trust base: a new collection `etc/tcb-collections/kvraft-contract.txt`
(expected to equal `kvraft.txt`'s, with no new axiom).

## 6. Tier 2 sketch (term and vote lagging the entries)

The README-complete `StorageHolds` would allow the term and vote of the state before the last
log-writing batch:

```lean
  ((σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote) ∨ (σ.hs.Term' = S.wterm ∧ σ.hs.Vote' = S.wvote))
```

Here `(wterm, wvote)` is a new `RaftState` field: `RaftState.next` sets it to the old term and vote when
the batch writes entries, and to the new ones otherwise. A free `σ.hs.Term' ≤ S.term` is unsafe. A
storage at an older term with a vote never cast lets `canVote` (`r.Vote == m.From`) grant a second vote
in that term.

It needs:

* `readyEnter` split into a log half (at the entries' durability) and a hard-state half (the
  batch's promises), or a crash law `readyCrashEnterTorn` that enters the batch's log and drops its
  promises (sound, because their messages were not sent);
* `TermsLe` (`ownRaftGhost_terms_le`, `InvRawnode.lean:1453`), `durPers`'s term bound
  (`GhostState.lean:2980`) and their readers (`TracedRaftStepHup.lean:452-557`,
  `RawNode__acceptReady.lean:296`, `RawNodeApiLinked.lean:128`) weakened to the restart's
  "log terms ≤ max(term, a ghost ceiling)";
* a new election lemma: a candidate of term `t` whose log holds an entry of term `T > t` cannot
  win. The voters of `T`'s election, or of a later commit in `T`, sit at term `≥ T`, and the
  candidate's quorum must overlap them: one configuration apart by the guard, and by the argument of
  §2.3 on the `T`-leader's prefix in the candidate's log.

Estimate: 10-15 agent-days, high risk (a new argument in the dynamic mode, not a re-plumbing).

## 7. Estimate, risks, milestones

**Milestones (Tier 1)**:

* **M0**: #63 lands (its `UnappliedConf` spec and pins). Start from `lean` after it.
* **M1** (2.5 d): the pure model. `StepR.campaign`'s premise, `RInv` without `i1`, `cand`'s conjunct,
  the `RInv_*` rules, `confCount_of_unappliedLogEnts`, `stepCD_hup`, `PreGuard` and its `.step` users,
  `dynEnv` role-guarded with `ownRaftGhostR_env` and its readers. The two spec texts that name
  `PreGuard` change.
* **M2** (2 d): the durable side. `durI1`, `batchOk`/`ownDurGhost`, `ownStepGhost_i1`, `durI1_rebase`,
  `raft_restart`'s `wcommit` premise and `ConfI1` output, `RestartNode`/`RawNodeStart`, the `HwS`
  hypotheses, `StorageHolds` without the conjunct, `StorageHolds_durContents.law`. Regenerate copies;
  VM build of raft, RaftNoAx and RaftTla.
* **M3** (1.5 d): clients. KvRaft, Antithesis, server; the SpecPlan ledger entry and edit;
  `decisions.md` superseded; interfaces regenerated. `kvraft_robust`, etcd and Antithesis green with
  unchanged statements and TCB baselines. Send the `StorageHolds` packet to Upamanyu here
  (Today / With this change / why / risk).
* **M4** (1 d): the Go driver (`RunNodeContract`, the two files, `openStorage2`, the per-Ready choice),
  `contract_test.go`, retranslation.
* **M5** (4 d): the driver's proof (the two-file `kdFileState`, `persist` split, boot combine, the new
  pure lemmas) and `kvraft_contract_robust` with its TCB collection. Send the top-level statement to
  Upamanyu in the same packet as M3 or right after.
* **M6** (0.5 d): `RaftState.wcommit` removed if kept in M2, notes, `issues/` Proof section, STATUS.

**Total: about 11.5 agent-days (range 9-15)** for Tier 1; Tier 2 adds 10-15.

**Risks**:

1. A follower-side reader of I1 that I missed (§2, fallback `kc`: +2 d).
2. `PreGuard`'s new conjunct across every pre-candidate step. It should be mechanical, but there are
   many sites (`TracedRawNodeAdvance` alone has 5).
3. Build cost: the `GhostState`/`RaftState` cone is 6.2k modules, so expect several full VM builds.
   Keep the field in M2 so that only the M1+M2 cone changes once.
4. Tier 1 does not cover the term-and-vote tear, which the README allows. The packet must say so;
   Tier 2 is the open part. SpecPlan's WAL crash law already claims that case ("a prefix of its
   entries with the old state record": old term and vote). After this change Spec/Proof will not
   prove it, so the ledger entry must keep it in SpecPlan as specs-only, or narrow it.
5. Conflict with #63's in-flight edits (`StepLemmasR`, `SpecResults`, `raft__hasUnappliedConfChanges`)
   if #64 starts before #63 lands.

**No blocker for Tier 1.** The relaxed contract is provable with the fix's guard, needs no
trusted-semantics change and no new premise, and the existing proofs only lose a conjunct. The full
README contract (Tier 2) is not unprovable either (real raft is safe there, by the argument above), but
it is a new safety argument, not a relaxation.
