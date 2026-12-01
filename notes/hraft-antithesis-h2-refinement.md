# #68 H2: the refinement (why every report of the traced raft is accepted)

Design, 2026-11-30 (helper `refine` of the H2 lead). The Lean part is
`Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/Sim/Defs.lean` (defs tier, built; `Sim`,
`NodeV`, `TokOk`, the event builders, a `sim_<kind>.law` per event kind, `sim_gc.law` proved).
Citations: B = `third_party/hashicorp-raft-formalized/spec/RaftBinding.tla`, M = `HashicorpRaft.tla`;
Go = `examples/dsverify/hraft/examples/antithesis/` and the fork's `raft.go`.

## 0. Conclusions

1. **The statement was false for the tracer as first translated (two races, C1 and C2), fixed in Go 2026-11-30
   (lead, commit "the tracer's role races": every outgoing call waits for `Attach`, every report point
   reports the role first, read under `roleMu`).**
   Both leave the checker with `role[n] = follower` while raft is a candidate, so with pre-vote on the
   candidate's `rpc.send prevote` adds no fact (B 319-321), its voters' grants add no `pregrant` (B 364),
   and its election's `stable.set CurrentTerm` is `StartElection` with `MayStartElection` false: REJECTED,
   the collector panics. Each needs only the model's scheduler (a timer firing early), no fault.
   - **C1: the outgoing RPC wrappers do not wait for `Attach`.** `tracedTransport.{AppendEntries,
     RequestVote,RequestPreVote,TimeoutNow}` emit at once (tracer/transport.go); only `deliver`, the FSM
     and non-`pre` writes `await`. Raft can time out and become a candidate between `NewRaft` and
     `RegisterObserver` (unobserved: no role report), and `preElectSelf`'s goroutines then report their
     sends with the checker's role `follower`. (The package comment says "the transport … always"
     waits: only `deliver` does.) **Fix:** `tt.t.await()` first in each of the four.
   - **C2: `Attach`'s `syncRole` reports a stale role.** It evaluates `roleName(r.State())` before
     `reportRole` takes `roleMu`; in between the main goroutine can `setState(Candidate)` and its observer
     report `candidate`; `syncRole` then reports `follower` (≠ `lastRole`). Corrected only at the next
     write's `syncRole`, after the pre-vote sends. **Fix:** read the state under `roleMu`
     (`roleMu.Lock(); role := roleName(r.State()); if role != lastRole {…Emit…}; roleMu.Unlock()`), as
     `reportRole` but reading inside the lock. (Order of a reply and a role report does not matter: no
     guard of `Reply` reads `role`. **Wrong** for the TimeoutNow reply, which writes it: race S, §12.0, confirmed
     by a stream in 12.0.S.)
   - **S (race 3; found 2026-12-01, helper hb; confirmed hd, §12.0.S): a role report off raft's main goroutine
     comes before an answered TimeoutNow's reply.** `syncRole` (from `beforeSend` and `tracedFSM.Apply`) read
     and reported the role without flushing the reply; main can answer a TimeoutNow as a candidate, then store
     `Follower`, and the reply reported after `role follower` makes the follower a transfer candidate in B: a
     later term adoption is REJECTED as an election. **Fix (Go, 2026-12-01, helper hv, approved by
     coordinator-E, #68 comment 7304636748):** `syncRole` reads the role, flushes the reply, then reports the
     role, all under `roleMu` (lock order `roleMu` → `replyMu`); flush-then-read is not enough off main (§12.0.S).
   - **S2 (race 4; found 2026-12-01, helper hf; §12.3.A, §12.5): the TimeoutNow's receive was reported at the
     transport**, before raft's main loop takes it, so B credits the node's own candidacy in between to the
     TimeoutNow (`Role`'s `n ∈ tn`), and the late TimeoutNow's election is REJECTED. **Fix (Go, same approval;
     helper hg's (b2)):** `deliverOne` no longer reports a TimeoutNow's receive; `reportReply` reports the
     receive and then the reply, under `replyMu`. B, the checker and the statement's text are unchanged.
   With C1, C2, S and S2 fixed (§12.7: the Go change, its tests, a 60-run batch through the live checker,
   porcupine and TLC), nothing found makes the H2 statement false; it becomes a matter of the raft-side
   facts below.
2. **Stability holds** (§3): every guard a pending report needs is about its own node's fields (which only
   its own reports change: at most one in flight), about facts whose `Garbage` condition is false while the
   report is pending or whose removal makes an alternative disjunct of the guard true, about monotone
   counters (terms, `chain`, `termLen`, `leaders`, `votes`), or a branch (`Over`, `SendCommits`) whose flip
   leads to an unguarded alternative. Checked empirically: §6, 0 failures in 993k delayed reports.
3. **What raft's proof must add** (§5; the critical path). The binding's guards need, at each report, (a)
   the reporting node's raft state (term, log, vote, role) to equal what the checker holds, and (b) that
   facts other nodes reported are in the checker. Raft's current contracts give the protocol facts
   (`leaderIs`, `aeValid`, `candIs`, `voteIs`, `ackIs`) but neither "this fact was reported" (it is minted
   before or after the report, by a raft goroutine the tracer does not see) nor freshness of the
   responder's state at a reply. Six client hooks close it (R1-R6), all generic (trivial for the kit):
   message annotations through the transport (R1, R2), the vote/pre-vote tallies and the commitment
   carrying the response annotations (R3, R4), the RPC's flight token and responder view at `Respond`
   (R5), a role ghost seen by the observer and the windows (R6); and (found later) pre-vote off (R7) and a
   snapshot `Create` that may fail (R8). Estimate **4-7k lines of raft-proof
   edits** (R1-R6 3.5-6k, R7 0.3-0.8k, R8 0.2-0.4k) plus the kit's `rpctransport` generalized (0.5k), 3-5 days with helpers; R4 (commit
   provenance) and R5 (freshness) are the largest and riskiest.
4. **The report protocol** (§4): the collector's invariant (namespace under `storeN`, so a store wrapper
   can open it inside raft's atomic update) holds the checker's state `S`, `Sim S σ V`'s Iris part (the
   tracers' ghost halves of each node's view, the copy multiset of `done`, the token authority). A report
   carries the tracer's view half and its tokens; `Report`'s proof is: open the invariant, combine,
   apply `sim_<kind>.law`, update `S` and the view, mint the report's token.

## 1. The simulation relation

`Sim cfg S σ V` (Lean: `HraftSim.Sim`) between the checker's state `S`, raft's protocol state `σ`
(gprot's authoritative `PState`) and the nodes' views `V : SID → NodeV`.

**A node's view** `NodeV` is what the tracer's wrappers hold as ghost state (a half each; the other half
in the collector's invariant): `dur`, the stores' contents (the wrappers choose `rc.ownL A :=
ownInner A ∗ ghostVar γA (1/2) A` and the same for the stable store and the FSM's `fsmOwn`, so the
wrapper sees the contents at every commit); `ann`, the announced write (its `Begin` report taken, the
write not made); `role` (`Tracer.lastRole`); `applied` (the FSM's last command); `flight` (the append
request handed to raft whose reply is not reported).

**Per node** (`SimNode`): the checker's `currentTerm, voteTerm, voteFor, log` are `dur.after ann`'s
(the write's effect is taken at the report, B 72-81); `snap = []`, `base = 0`, `junk = 0` (no
snapshot, H2); `role`, `lastApplied`, `pending` are the view's; the node is `ready` (its boot is its
first report). **Against raft:** `σ.log i = dur.log` (a log write's ghost step fires at its store commit,
`core.logWin`), `σ.term i ≤ dur.term` and `σ.vterm ≤ dur.vterm` (a term step fires at the
`currentTerm` atomic's store, after the durable write: `TermPend`; the vote at `LastVoteTerm`'s commit).
So the checker is ahead of raft by at most the announced write, per node.

**Global:** every fact of `msgs` is true of `σ` (`FactOk`: an append is `AEok` of its term's leader, a
vote request is `σ.cand`, a grant `σ.votes`, an ack `σ.acked` to the term's leader, a TimeoutNow from a
node that led); `leaders ⊆ σ.leader`, `votes ⊆ σ.votes`; `ledLog[T]` is `logOf (σ.llog T)` or that with
its leader's announced append; `chain` a prefix of `σ.C` (and every `termLen[x]` a committed prefix of
a term `≤ x`); `viol = []`; each `n ∈ tn` has a TimeoutNow fact to `n` (never garbage, B 610). From these
and raft's protocol invariant `PInv σ` (`proto/Invariant.lean`) follow every invariant the checker tests:
`ElectionSafety`, `OneVotePerTerm` (inclusions), and `Track`'s ten (B 686-712) on the successor: the
logs `S` holds are `σ`'s up to announced writes, each of which is a protocol step whose premises hold
(`core.pendPre`, `pendHyps`), so `S`'s logs are the logs of `σ̂` = `σ` with every node's announced step
fired, and `PInv σ̂` (the steps preserve it, `proto/Steps.lean`) gives `LogMatching`, `LeaderCompleteness`,
`CommittedEntriesPreserved`, `CommitSafety`/`StateMachineSafety` (via `chain ⊑ σ.C`) and
`CommitBeyondConfirmed` (R5's `min(LC, lastVouched)`). `σ̂` is a definition in the refinement's lemmas,
not ghost state.

**Iris part** (not in the pure `Sim`): the copies of append requests in flight (an exclusive token per
reported send; `count(done[n], m) ≥` the outstanding copies of `m` to `n`, so `m` is garbage only once
`currentTerm[n] > m.term`), `pending[n] = flight` with `flight ∈ msgs`, and the token authority (§4).

## 2. Per event kind

"Raft gives" is what is in hand at the report point today; "add" is a raft-side change of §5.

| Event (who reports) | Binding action (B) | Facts needed | Where | Status |
|---|---|---|---|---|
| boot (server goroutine, before `NewRaft`) | `Boot`, `n ∉ ready` (133): `Recovered` against `Init` | stores hold term 1, no vote, `[g]`, first 1 | `BootstrapCluster`'s post over the raw stores (unreported) | have; `g ↦ {1,"config",""}` (`entryOf` drops a config entry's data) |
| stable.set CurrentTerm = term (NewRaft's write-back, `pre`) | `StableSet` 153: unchanged | value = `currentTerm[n]` | `bootTerm`; `pendStOk` | have |
| stable.set CurrentTerm adopt `t` (handlers, `runCandidate` on a response) | `AdoptTerm` 156 | `t > term`; some `k ≠ n` with `currentTerm[k] ≥ t`; role not `candidate` at `t - 1` | `.term (.set t)` window's `termOk γ t`; role: raft steps down first (raft.go 309, 346, 1458, 1660, 1820) | **add**: R1 (the message carrying `t` carries its sender's term token), R6 (role in the window) |
| stable.set CurrentTerm = term+1 (`electSelf`) | `StartElection` 155 | role candidate; `MayStartElection`: pre-vote off, `transfer`, or a quorum of pregrant facts | `.term .elect` window: receipt only | **add**: R3 (pre-vote tally's response tokens into the window), R6 |
| stable.set LastVoteCand (`persistVote` 1st) | `SetVoteFor` 159 | not voted in term; `c`'s vote fact of the term, up to date vs `log[n]` | `stWin`'s 2nd disjunct: only `s.vterm < s.term` | **add**: `candIs` + `upToDate` in that disjunct (small), R1 (vote fact token) |
| stable.set LastVoteTerm (`persistVote` 2nd) | `SetVoteTerm` 158 | as above, `voteFor = c` | `.vote c li lt`: `candIs`, `upToDate`, `winPure` (`LastVoteCand = c`) | add R1's token |
| log.store, leader (`dispatchLogs`) | `LeaderAppend` 178 | role leader; first = `|log|+1`; entries of the term | `.app es`: `leaderIs`, `pendPre` | role: **add** R6 |
| log.store, follower (`appendEntries`) | `StoreEntries` via `Storing` 179 | an append fact to `n` in its term covering `(first, es)`, in `msgs` | `.fstore prev pt ents lci j lc`: `aeValid`, `pendPre` | **add** R5 (the flight token in the window: the write is the pending request's) |
| log.delete (`appendEntries`) | `DeleteSuffix` via `Deleting` 201 | as above with the conflict | `.trunc`: `aeValid`, `pendPre` | **add** R5 |
| role follower/candidate (observer, `syncRole`) | `BecomeFollower`/`BecomeCandidate`, or `TimeoutNow` if `n ∈ tn` | for `TimeoutNow`: a TimeoutNow fact to `n` | `Sim.tn` (kept from the recv) | have (after C1, C2) |
| role leader (observer) | `BecomeLeader` 216 | role candidate; quorum of grant facts for the term + own vote | `obsArg`: `leaderIs` only | **add** R3 (vote tally's tokens), R6 |
| rpc.send vote (election goroutine) | 311: fact in `msgs` or term over | the vote fact | `rvReq`: `candIs` | **add** R1 (sender-side: minted at `StartElection`; raft must carry it to the send, or the tracer's vote-term token suffices: §5 R1) |
| rpc.send prevote | 317-321: unguarded | none (fact added iff it matches) | — | have; token minted only if added |
| rpc.send append/heartbeat (replicator, heartbeat goroutine) | `FromLed` + `SendAppendWithCommit` 327 | `(n,t) ∈ leaders`; a slice of `ledLog[t]`; commit `c` recorded or `LedCommit(n,c)` | `aeReq`: `aeValid` (gives the slice: `Sim.ledLog`), `lciOk` | **add** R4 (commit provenance: `LedCommit` needs reported acks) |
| rpc.send timeoutnow (leader loop) | `SendTimeoutNow` 324 | `n` has led | `leaderIs` (`leadershipTransfer` runs only as leader) | have |
| rpc.recv append (deliverOne) | no step; `pending := m` (590) | none (for the invariant: `m ∈ msgs ∨ currentTerm[n] > m.term`) | the copy token (R1) | **add** R1 |
| rpc.recv timeoutnow | no step; `tn ∪ {n}` | for `Sim.tn`: the fact | R1 (request token) | **add** R1 |
| rpc.reply append (deliverOne / `flushReply`) | `Reply` 372-390, then `Replied` | success: `m ∈ msgs`, term = `m.term`, `PrevOk`, `HasFirst`; commit ≤ `m.commit` or `LedCommit`; failure: `resp.term ≤ term` | `aeResp`: `ackIs` (an ack in the past) | **add** R5 (freshness: raft's state at `Respond` is the state at the report), resp term facts (small) |
| rpc.reply vote | 349-357 | granted: own vote recorded; `resp.term ≤ term`; moved commit → `LedCommit` | `rvResp`: `voteIs`, `termOk` | **add** R5, `termLb` of own term in the response (small), R4 for a leader's commit |
| rpc.reply prevote | 358-368 | granted: `req.term ≥ term`, up to date vs `log[n]` | `pvResp`: nothing | **add** granted's facts in `pvResp` (small), R5 |
| rpc.reply timeoutnow | 369-371: `TimeoutNow` if `n ∈ tn` | the fact | `Sim.tn` | have |
| rpc.return vote/append/heartbeat (requester goroutine) | `Return` 416-437 | granted/success: the responder's grant/ack fact, or term past (and commit covering) | `rvResp`/`aeResp` | **add** R2 (response annotation through the kit's transport; raft need not carry it) |
| rpc.return prevote/timeoutnow, rpc.fail | unguarded / no step | none | — | have |
| fsm.apply (FSM goroutine) | `FsmApply` 478 | `k > lastApplied`; `log[n][k]` = entry, a command; none skipped; `SeeCommit(c)`: `c ≤ commitIndex`, or `LedCommit`, or the pending request explains `c` | `isFSM.Apply`: `k0 < k`, `CIdx`, `durLb`, `noCmdBetween`; `c` from `CommitIndex()` (no facts) | **add** R4 (commit provenance: a leader's `c` with reported acks, a follower's `c` set by the flight in hand) |

Notes. A heartbeat is reported `heartbeat` by the sender and `append` by the receiver: the same fact
(B 325, 375). The receiver reports `recv` only for appends and TimeoutNows; votes need none. The leader
never stores a configuration entry (orchestrator: `LeadershipTransfer` only; clients: commands and
barriers). `Name("") = ""` keeps `voteFor`'s Nil. All writes are the main goroutine's (`NewRaft`'s
recovery discard and the snapshot goroutine's compaction need a snapshot), so a node's announced write is
made before its next report (the sink lock is held `Begin`..`End`).

## 3. Stability (a pending report, accepted after others)

Between a report's sending and its acceptance, only other nodes' reports and `GC` steps are taken (the
node has one report in flight; its previous write is made). By the binding's text:

- **Own fields** (`currentTerm, voteTerm, voteFor, log, role, commitIndex, lastApplied, transfer,
  confirmed, pending, undo, junk`, `n ∈ tn`): changed only by `n`'s steps (Track's "only node n changes",
  B 632; `done[n]` is bumped by others' sends but read only by `Garbage`). Stable.
- **Others' terms** (`AdoptTerm`'s `∃ k`, `Over`): monotone. `AdoptTerm`'s witness stays; `Over(t)` can
  become true: `Send` then takes the unguarded `UNCHANGED` branch (B 326, 330), `Return`'s fallbacks
  (421, 428) are about `n`'s own fields. Stable.
- **Facts, under GC** (`Garbage`, B 598-617), per guard:
  vote fact for `MayVote`: garbage only once every term is past it, but the voter is at it;
  grants for `Granted(n)`: garbage once `currentTerm[n] > term`, but it is `n`'s term;
  pregrants for `PreGranted(n)`: garbage once `currentTerm[n] ≥ term = currentTerm[n] + 1`: never;
  TimeoutNow: never; the pending append (`Reply`, `Storing`, `Deleting`, `SeeCommit`): `pending[n] = <<m>>`
  keeps it; acks for `LedCommit(n, c)` (needed only when `c > commitIndex[n]`): an ack with index `≥ c`
  is garbage only if `commitIndex[n] ≥ index` (false) or a larger ack of the same pair and term is in
  `msgs` (which also counts), so "some ack of `j` to `n` in `T` with index `≥ c`" is stable;
  acks/grants for `Return`: removed only when the fallback disjunct (term past, commit covering) holds.
  This is `TokOk`'s definition: a token's meaning is "in `msgs`, or the removal condition, which then stays".
- **Leader logs** (`FromLed`): `ledLog[t]` is dropped only when `Over(t)`, which switches `Send` to the
  unguarded branch.
- **Commit summaries** (`RecordedIn`, `SendCommits`): `chain`, `termLen` only grow, so `RecordedIn` once
  true stays; `SendCommits` flips true → false, to the `UNCHANGED commitIndex` branch, unguarded.
- **Track's violations** read others' logs and roles; `Sim` holds at every state, so they are argued on
  `σ̂` whatever was taken before.
- **No case fails.** One ordering subtlety, not a failure: `rpc.send prevote` adds its fact only on the
  "first copy matching the node's current state" (B 319); a late send of an abandoned round adds none,
  and its grants none, but no live round counts them (each round has its own channel), so the token of
  such a send is a "dud" and R3's tally only counts tokens of its own round's sends.
- The causal orders the collector cannot invert (a send before its delivery, a reply before its return)
  are what the tokens carry; no global ordering beyond per-node sequence and message causality is needed.

## 4. The report protocol in Iris

- **Collector invariant** `collInv` (namespace `storeN.@"coll"`: a store wrapper opens it inside raft's
  atomic update, which runs at `⊤ ∖ ↑storeN`): `∃ S σ' V`, `ghostVar γS (1/2) S` (the other half in the
  collector's lock invariant with `checkerOwn c S`), per node `ghostVar γV(i) (1/2) (V i)`, the copy
  multiset's authority, the token authority (`ghostMap γT` of minted `Tok`s, each with `TokOk S tok`
  re-established at every step: `TokOk` is stable, §3), and `Sim cfg S σ V` with `σ` read from gprot's
  invariant at the step (a law: `σ` only grows (`Grows`) between steps, and `Sim` is stable under
  `Grows` with the logs and terms of `V` unchanged: `sim_made.law` covers the per-node change).
- **A report's token** (the net/rpc service pre of `Collector.Report`, a persistent part and an exclusive
  part): the exclusive view half `ghostVar γV(i) (1/2) v` lent for the call (the tracer holds its sink
  lock, so it is with the sender), the event's premises as persistent facts (`TokOk`-tokens of other
  nodes' facts it received, raft's persistent facts: `leaderIs`, `aeValid`, ...), and for a write the
  announced `Write`. The answer gives back the view half updated (`annV`, `upd`), and the report's own
  token (`Tok.fact` of the fact it added, `Tok.term` of its term).
- **`Report`'s proof**: lock; open `collInv`; agree on `S` and `V i`; open gprot's `Inv` for `σ`
  (and `PInv σ`); apply `sim_<kind>.law` to get `Checker.next ev = .ok c'` with `c'.done = false` and
  `Sim` at `c'.state`; update the ghost halves; mint the token; close. `Checker__Next.spec` (H1) gives the
  Go `Next` computing `next`.
- **At a write's commit** (inside the store wrapper's atomic update): open `collInv`, `sim_made.law` with
  raft's step (`σ → σ'`) and the view's `dur := cur`, `ann := none`.
- **The laws** (`Sim/Defs.lean`, `abbrev sim_<kind>.law : Prop`): `sim_stableSetAdopt`,
  `sim_stableSetElect`, `sim_stableSetVoteCand`, `sim_stableSetVoteTerm`, `sim_logStoreLeader`,
  `sim_logStoreFollower`, `sim_logDelete`, `sim_made`, `sim_roleLeader`, `sim_roleOther`, `sim_noStep`,
  `sim_replyAppendOk`, `sim_returnVote`, `sim_returnAppend`, `sim_gc` (proved). Still to state: the failure
  replies, `reply vote/prevote/timeoutnow`, `send` (append with and without commit, vote, prevote,
  timeoutnow), `recv append`, `fsm.apply`, `boot` and the pre write (each follows the table's row).
- **Done 2026-11-30 (helper ip): `Proto/` (defs tier; no axiom, no `sorry`).** `Proto/Countable.lean`: ghost-value
  instances (checker state, events, views, tokens). `Proto/Defs.lean`: names `AntNames`, deployment `AntCtx`
  (`γ`, `cfg`, `ids`; node `k+1` is `ids[k]`, generation `1`), `antN = storeN.@"coll"`, `antInv` (state `AntSt`:
  nodes table, `S`, the invariant's own `σ`, `V`, tokens; `Sim ∧ PInv σ`; per node a slot: idle, a **deposit**
  (tracer's view half, token premises `tokSet`, acceptance `AccOk cfg i v ev v' toks nt A` with `A σ`,
  `AStable`), or an **answer** (view half at `v'`, minted tokens)); `antProto ac : ReportProto` with
  **`antProto_laws (hL : tok_stable.law) : (antProto ac).Laws` proved** (the collector's laws only need the
  tokens' stability: acceptance is carried by the deposit). Tracer side: `ant_register` (idle → waiting,
  `sent`), `ant_claim` (`taken` → idle at `v'`, `tokSet nt`), `antStale_one`, `ant_made` (`sim_made.law`),
  `ant_sync` (`sim_sync.law`). New pure law statements: `tok_stable.law`, `sim_sync.law` (`NodeKeeps`);
  `SimLaws` bundles every law. `accOk_*` (roleOther, stableSetAdopt/VoteCand/VoteTerm, logStoreLeader,
  sendVote/Prevote, returnVote, recvAppend, fail) from the `sim_<kind>.law`s. `Proto/Hooks.lean`:
  `tracerHooks γ req flight : RaftHooks GF`. **Open:** (1) `ant_made`/`ant_sync`/`ant_register`'s `hA` take
  facts about the invariant's `σ` for every `σ` related by `Sim`: linking it to `gprot`'s authoritative state
  needs a raft-side lower bound of `σ` with every node's log pinned (not exported); (2) laws whose premises
  are about `S` but are no `Tok` (`⟨i,T⟩ ∈ S.leaders`, `S.votes`, `S.commitIndex`, `S.transfer`) need new token
  kinds; (3) `Sim.nodes` requires every node `ready`, false at `init0`: the protocol's allocation needs a
  pre-boot relation; (4) `sim_made.law` lacks "other leaders' logs unchanged" (`ant_made` asks for it);
  (5) the copy multiset of append requests (`done`) is not in `antInv`; (6) `NetHooks.done` (R5) not yet.

- **The σ link (helper gl, 2026-11-30; `0cd87513f9`).** *Why one is needed.* `Sim` reads, for every server, raft's exact
  log and vote term and an upper bound on its term. Those are not monotone, so no persistent fact can carry them.
  Raft keeps the coupling between a server's stores and `gprot`'s state only inside its own `srvDurInv` (`durBody`:
  `logOk`, `voteMatches`, `termDurOk`). That invariant is opened with the server's own generation token (`|NC=`), so
  another machine's thread cannot open it, nor the collector's. Every server shares the namespace `durN`. The store
  windows (`winRes`) show the wrapper the step at its own commit, but they say nothing of *other* servers at a later
  sync. The copy `σ` therefore needs, per server, an exclusive fraction of that server's protocol image, updated
  together with `gprot`.
  - *History part (built, raft side, defs tier).*
    - `proto/GrowsH.lean`: `GrowsH` is `Grows` without `maxT`, `maxI` and the early-vote clause, since no persistent
      fact witnesses those. It has `refl`, `trans` and `of_grows`.
    - `gprot/Lb.lean`: `psLb γ σ` is the `GLb` (persistent part of each `GMapOf`) of every history map, plus
      `monoListLbOwn γ.C`, the term and durable-prefix lower bounds (`srvLbs`), and the fixed parameters.
    - `psLb_get : Inv ⊢ |={E}=> ∃ σ, ⌜GInv σ⌝ ∗ psLb σ`.
    - `psLb_now : Inv ∗ psLb σ0 ⊢ |={E}=> ∃ σ, ⌜GInv σ ∧ GrowsH σ0 σ⌝ ∗ psLb σ`.
    - No existing gprot definition changed.
  - *Per-server part (stated in `Proto`; the raft side is not built).* `AntCtx GF` gains four fields:
    - `γg`, `gprot`'s names;
    - `lk σ D`, the client's per-server link resources at the copy and the stores' contents;
    - `fired i w`, the wrapper's evidence that raft's step for write `w` fired;
    - `linkMask`.

    `antAt` holds `antLk = psLb γg σ ∗ lk σ (durs V)`. The link's two laws:
    - `LinkSync`: from the copy and a caller's lower bound `σ1`, a current `GInv` state `σ'` later than both, every
      server kept (`NodeKeeps j (D j)`: log, own leader logs and vote term kept; term and vote term within the stores').
    - `LinkMade`: at node `i`'s commit, `MadeOk` (sc's frame premises), the other servers kept, and the link
      following `i`'s stores.

    Proved from these:
    - `made_step`/`ant_made`, with `sim_madeH.law`: the made law over `GrowsH` and `NodeKeeps`, proposed to sc in
      `/shared/tmp/i68h2/gl/SHARED.md`.
    - `sync_step`/`ant_sync`, with `sim_sync.law`.
    - `ant_register_sync`: the tracer holds `psLb σ1` with `A σ1`, and `A` is `AStableT` (stable from a lower bound
      under term bounds). This replaces `ant_register`'s `hA`, which ranged over every state.
    - `antInv_accF`: an invariant step with a fancy update inside.
  - *The raft side to build* (design, not implemented; about 0.4k lines of gprot, 1–1.5k of raft call sites, 0.2k of
    kits, 0.5k for the tracer's `svInv`).
    - A per-server image ghost in `gprot`, `img i = (log, vterm, term auth, the leader logs it leads)`. `InvBody` holds
      ½, `durBody` ¼, and the client ¼.
    - The laws that change it take ½: `setTerm`, `electTerm`, `grantVote`, `becomeLeader`, `leaderAppend(Cfg)`,
      `followerStore`, `truncate`, `installDiscard`.
    - A hook `RaftHooks.img` with an accessor that raft opens at each such step (about 40 call sites). The client's
      quarter lives in the tracer's `svInv`: namespace outside `storeN`, `durN` and `gprotN`, with the stores' client
      ghosts.
    - The commit protocol: the wrapper *arms* `svInv` before firing raft's atomic update. Raft's accessor steps the
      image (*fired*). The wrapper then takes `fired i w`, runs `ant_made` (gprot open, outside raft's update), and
      disarms. An `mbTok` in `antInv` rules out the intermediate states for other openers.
    - `lk` is the mirror plus `mbTok`s, and the agreement with the client quarters gives `NodeKeeps`.
    - `becomeLeader` is in the list because of the leader-log component: without it, `NodeKeeps`' own-leader-log
      clause for a term the node no longer leads is not derivable from two states.
  - *Tokens (item 2).*
    - `Tok.leader n T` (`⟨n,T⟩ ∈ leaders`), minted by `accOk_roleLeader` from `Sim.leaderOk`, used by
      `accOk_sendTimeoutNow` and `accOk_returnAppend`.
    - `Tok.vote j T c`, minted by `accOk_stableSetVoteTerm` from `Sim.voteRec`, used by `accOk_roleLeader` (the own
      vote).
    - `Tok.ready n`, minted at the boot report, which every law reading `ready` takes (sc's premise).
    - All three are GC-stable (`ev_tokOk_gc`, `tokOk_gc`), and their sets only grow except at a restart.
    - **`tok_stable.law` was false as stated.** A restart (B 110-127) removes undone facts and votes and zeroes
      `commitIndex`. The law now excludes `ev.e = "boot"`, and the deposit records `ev.e ≠ "boot"` and
      `v'.dur = v.dur`.
    - `S.commitIndex[k]` and `S.transfer[k]` are **not** tokens. They are the node's own fields, and its own later
      steps lower them (restart, and `BecomeFollower`/`StartElection`/`AdoptTerm` clear `transfer`), so no token meaning
      is stable. They belong in the node's view: `NodeV.cidx`/`xfer`, tied by `SimNode`, set by the laws of the reports
      that change them. That change to `Sim` and the laws is not made, since it touches every law's view update.
  - *Copy count (item 4, design only).* `sim_replyAppendOk` needs the request in flight in `msgs`, so `Sim` needs
    `flight = some m → m ∈ msgs ∨ cur.term > m.term`. `sim_recvAppend` can establish this only from the copy count:
    `isGarbage` (Binding 799) keeps an append while `count(done[n], m) > 0`. The plan for `antInv`:
    - a `ghostMap` of outstanding copies `(n, m, id)`, each exclusive: R1's `req` token, minted at a reported
      `rpc.send` and consumed at `rpc.recv`;
    - the pure invariant `#copies(n, m) ≤ count(done[pos n], m) ∨ currentTerm[n] > m.term`;
    - a pure law `cp_step.law`: other steps keep `done[n]` for `m`, or the term passed.

    Built (helper cp, 2026-11-30: §8).
  - **Still open:** the raft side of the link (above); the own-state view
    fields `NodeV.xfer`/`tnIn` and the `cidx`/`rec` tokens; `tok_stable.law` (see §8, helper se). Done (helper
    se): `sim_madeH`, `sim_sync`; the copy count's pure part (`Sim.com.flightOk`, `sim_recvAppend`'s premise);
    ip's (3) is answered by sc's `sim_init`.
  - **Correction (helper se): `S.commitIndex[k]` can be a token.** Every binding step that moves a commit index
    raises it (`SendAppendWithCommit`'s `Max`, `LateCommit` and `SeeCommit` only above the old value), but
    `Restart` (B 119), which `tok_stable.law` excludes; so `Tok.cidx n c` (`commitIndex[pos n] ≥ c`) is stable
    like the term token. `transfer` and `tn`'s membership are lowered by the node's own steps (`BecomeFollower`,
    `StartElection`, `AdoptTerm`, `BecomeLeader` clear `transfer`; the role and reply reports remove `n` from
    `tn`): they stay view fields.
- **Review of the per-server design before building it (helper im, 2026-11-30; nothing built).** Three gaps; the
  route below closes them. It needs one change the design did not have: the store contracts (`iface/Stores.lean`).
  - *Gap 1: the fired state can be seen.* The wrapper runs `ant_made` after the inner store returns. That cannot
    happen inside the commit: the inner store's atomic update runs at `⊤ ∖ ↑storeN` and `antN` is under `storeN`.
    Between raft's image step and `ant_made`, another node's tracer can open `antInv` and sync. For that server the
    image has moved and the copy has not, so `NodeKeeps` fails and `LinkSync` is false in that state.
    - An `mbTok` cannot rule the state out: an invariant's body must admit every state that other openers can
      find. Only helping (the opener makes the fired write itself) or never exposing the state works.
    - The state cannot be avoided by moving the made inside the wrapper's commit either. The wrapper cannot hold
      `antInv` open across raft's atomic update (that update must start at exactly `⊤ ∖ ↑storeN`). And with `antN`
      outside `storeN` it still could not open `antInv` between the steps of one commit and keep other openers out.
  - *Gap 2: the wrapper cannot know the step fired.* Under the store contract, raft's atomic update gives the
    store nothing at its commit. It returns `own A'` and runs raft's continuation `Φ`. So after `inner.StoreLogs`
    returns, the wrapper cannot tell "armed, raft fired" from "armed, raft did not fire". Raft's contracts never
    promise that the step happens at the commit (only `srvDurInv` knows it).
    - Without that promise, a wrapper that still finds itself armed is stuck: it cannot update `i`'s view.
    - R5 solves the same problem for answers. The channel's contract demands `done`, which only `respLaw` makes.
      The analogue here is a commit token in the store contracts. The commit of `isLogStore`/`isStableStore`'s
      atomic update gives the store `Cl op` (a parameter beside `Wl`). Raft instantiates it as
      `hk.img.fired i op`, which only the client's image law makes, together with the image step. Every store
      implementer passes it through (kits: `True`).
  - *Gap 3: `MadeOk` needs more image than `(log, vterm, term bound, led logs)`.*
    - Item 5 (no other node's new vote) is not a two-state fact of `vterm` alone. A vote at `T < vterm` that is
      absent in `σ` is not excluded. The image needs `j`'s vote set: `T ≤ vterm` for every vote (`IVotes`), so it
      can be stored as `(range (vterm+1)).filter (votes j · ≠ none)` with the candidates.
    - Item 4 (no other leader log moved, over every `T`) fails if `becomeLeader` is free: a term led since the copy
      had `llog T = []` (`ILeaders`) and now has the leader's log. So either every `becomeLeader` syncs the copy
      (an accessor call, as at a commit), or item 4 is weakened to the terms led in `σ` (`sim_madeH` is not proved
      yet; `sim_sync` must already take new leaders).
    - The led logs fit in a list over `range (ub+1)`: a leader's term is at most its term, by `cand` in `IVotes`.
  - *Proposed route.*
    - **gprot:** image `(log, vote set, vterm, ub, led logs)` per server, with ½ in `InvBody` (a new component, kept
      by about 100 law closures with `imgOf σ' = imgOf σ`), ¼ in `durBody`, and ¼ for the client. The laws that
      change it take ½. `setTerm`/`electTerm` read `ub` from `durBody`'s ¼. A new law raises `ub` at the
      `CurrentTerm` commit.
    - **Store contracts:** the commit token `Cl` (above).
    - **Raft:** the client's image law `imgLaw rc i` (a `NewRaft` premise like `respLaw`): its quarter, stepped by
      the store op, gives `fired`. Raft calls it at the seven window laws, at `dead_fire`, and at `becomeLeader`
      (2 sites).
    - **Client:** `svInv` per server holds the client's quarter and the mirror (idle, armed `(w, idleTok)`, fired).
      `LinkSync`/`LinkMade` help every fired server first (`sim_madeH` with its deposited `idleTok`), then read the
      images. `lk` is the mirror's other half, plus `⌜term/vterm ≤ D⌝`.
    - **Estimate:** gprot 0.6–0.8k, store contracts and implementers 0.3–0.5k, raft 1.2–1.8k, kits 0.2k,
      client 0.8–1k: **3.1–4.3k** (the design said 2.1–2.6k), and a contract change it did not plan. Stopped for
      the lead's decision.

- **Built: the route above, client side and gprot (helper im, 2026-11-30, approved by the coordinator).**
  One change from the proposal: no fired state and no helping. Raft's image law (hook R9) opens `antInv` itself,
  inside the store's atomic update, and makes the write there. `antN` moved out of `storeN` to `nroot.@"hraftant"`
  so that this opening is possible.
  - **gprot** (`gprot/Defs`, `Internal`, `Laws`, `Ops`, `Cfg`, `Install`, `Lb`; built on the VM):
    - `Img` is `(log, vterm, vset, led, ub, sc)`. `ImgOk σ j m` says `m` is `j`'s image: the log, the vote term,
      the votes up to the vote term (`vsetOf`), the leader logs of the terms led up to `ub` (`ledOf`), and
      `term ≤ ub`.
    - `ImgG` holds the invariant's half per server and is folded into `CcfgG` (now `CcfgM ∗ ImgG`), so no law's
      `InvBody` pattern changed.
    - `imgQ γ i m` is a quarter, exported.
    - Laws that take both quarters and return the new image: `grantVote_upd` (`Img.vote`), `becomeLeader_upd`
      (led only grows), `leaderAppend_upd`/`leaderAppendCmd_upd`/`leaderAppendCfg_upd` (`Img.app`),
      `truncate_upd`, `followerStore_upd`, `installDiscard_upd` (log), and the new `imgSet_upd` (`ub`, `sc`).
    - `setTerm_upd`/`electTerm_upd` take one quarter and `t ≤ m.ub`.
    - `alloc*` give each server two quarters (`img0`).
    - `psLb_img`: from two lower bounds, a later state with every given quarter its image there.
  - **Raft's promise and the client's law** (`iface/Img.lean`, built):
    - `WOp` (in `iface/Hooks.lean`) and `ImgEv` (`w op`, `wsnap op lat`, `lead`).
    - `ImgStep e m m'`: what each step does to the image.
    - `imgLaw γ hk ownSS i` (persistent): an accessor of the client's quarter under `hk.img.N`. `imgPre` is
      `hk.img.ar`, plus, under a snapshot, `▷ ownSS lat` with `lat ≠ none`. `imgPost` is `hk.img.cl`.
    - `RaftHooks.img : ImgHooks` (`N`, `ar`, `cl`; default `True`).
    - Kits: `imgLaw_alloc` (their quarter in an invariant of their own).
  - **Store contracts** (`iface/StoresH.lean`, built):
    - `isLogStoreH`/`isStableStoreH`: at a write's commit the atomic update takes `Ar op` and gives back `Cl op`.
    - `isLogStore_H`/`isStableStore_H`: every existing store is one with `Ar = True`. No implementer is re-proved.
  - **Client** (`examples/antithesis/Proto/Link.lean`, built, no `sorry`):
    - `lkC`, the instance of `AntCtx.lk`: the client's quarter `M j` of every server's image (`ImgOk` at the copy,
      `ImgD` against the views' stores) and each server's arm slot (`armSlot`).
    - **`lkC_linkSync : LinkSync ac`** is proved.
    - **`ant_imgLaw`** proves `imgLaw` for the deployment from `antInv ∗ gprot.Inv` and `sim_madeH.law` and
      `sim_sync.law`. At a write (`antAr`, the armed token) it makes the write inside raft's step, using the pure
      `madeOk_of_img`, `nodeKeeps_of_img` and `imgD_step`, and returns `antCl`. At an election it syncs the copy
      (`nodeKeeps_of_lead`). A write under a snapshot is refuted (`hss`, the empty snapshot store).
    - `ant_arm` and `ant_disarm` are for the store wrapper.
    - `LinkMade`, `made_step`, `ant_made` and `ac.fired` (`Proto/Defs.lean`) are superseded and unused.
  - **Contracts re-proved, for the packet** (Today / With / Why / Risk):
    - *`gprot` laws.* Today: `setTerm_upd`, `electTerm_upd`, `grantVote_upd`, `becomeLeader_upd`,
      `leaderAppend*_upd`, `truncate_upd`, `followerStore_upd`, `installDiscard_upd`, `alloc*`. With: an image
      quarter (one to read `ub`; two to step it) and the new image in the post. Why: the client's quarter makes an
      unchanged image a two-state fact (`NodeKeeps`, `MadeOk`). Risk: low. It is ghost only, every law is proved,
      and `PInv` is untouched.
    - *Store contracts.* Today: `isLogStore`/`isStableStore`. With: raft's contract `isLogStoreH`/`isStableStoreH`
      (`Ar`/`Cl` at the commit); the old contracts and their implementers are unchanged, converted by
      `isLogStore_H`. Why: the store must tell raft that the write is announced, and must learn that it was made.
      Risk: low. It is a conversion lemma, and no implementer changes.
    - *Raft's hooks.* Today: `RaftHooks` with `net`, `elect`, `commit`. With: `img` (`N`, `ar`, `cl`) and
      `NewRaft`'s premise `imgLaw` (to do). Why: raft must step the client's quarter. Risk: medium, as the next
      item says.
  - **Built: the raft call sites (helper im2, 2026-11-30).** Everything below is proved; no axiom, premise or `sorry`.
    - *Crash state.* `durBody`/`durCore`/`durCoreB` end in `imgDur γ i X.D`: raft's quarter, with `ub = curTermD D`
      (stored `CurrentTerm`) and `sc = candD D` (stored `LastVoteCand`). `deadCore`, `deadCoreH`, `srvVacant` end
      in an uncoupled `∃ m, imgQ γ i m`. `raft_arm(_at)` resyncs it: it takes `Inv` and the client's quarter, and
      calls `imgSet_upd` to `(curTermD D, candD D)`. The client's quarter is returned.
    - *`srvDurInv`* gains `imgLaw γ rc.hk rc.ownSS i` (third conjunct), so every window law finds it
      (`srvDurInv_img`). `ImgHooks.N_disj` (a field, default `solve_ndisj`) keeps `N` apart from `raftN`,
      `gprotN` and `storeN` (`img_masks`).
    - *Store writes.* `logWrite_auH`, `logDelete_auH` and `stableWrite_auH` are the H forms. All seven window laws
      take `Ar`, open the law at the write's `ImgEv.w`, peek (`gprot.imgQ_peek`, new) and step both quarters with
      the gprot law, and return `Cl`. `setUint64_term_win` and `set_voteCand_win` now take `Inv`. The fstore window
      takes `j < ents.length` (an empty `StoreLogs` is not an image step; its caller has it).
    - *Writes under a snapshot.* The install's discard (`deleteRange_discard_win`, `bootDiscard_win`) and the
      compaction (`logCell_compact`, image unchanged) use `ImgEv.wsnap` with `lat ≠ none`. For the compaction this
      needs `1 ≤ x`: a new premise of `compactLogs`/`compactLogsWithTrailing` (both callers have it).
    - *New event `ImgEv.snap lat`* (no store's evidence). The boot fires a discard pending from before a crash at
      `FirstIndex`, a read (`bootRead_L_discard`). `ant_imgLaw` refutes it like `wsnap`.
    - *Term steps.* `setTerm_R`/`electTerm_R` read `ub` from `imgDur` (`t ≤ ub` by `termDurOk`).
      `becomeLeader_upd_R` (`runCandidate`) opens the law at `ImgEv.lead` (new premise `N ⊆ E`). The boot's
      idempotent `CurrentTerm` rewrite (`bootRewrite_S`, now `kb = CurrentTerm`) is an image step at the same
      value. `bootEnd` takes `imgLaw`.
    - *Crash.* `dead_fire` and `dead_vacant` take `imgFree γ N i`, a new client accessor (any step, under any
      namespace `N`; `iface/Img.lean`), and fire with both quarters. A no-op `fstore` fires nothing. Kits have it
      from their invariant (`imgFree_inv`).
    - *Contracts.* `raftIfaces`, `NewRaft.spec` and `wp_getLog_repl` take `isLogStoreH`/`isStableStoreH` at
      `fun op => rc.hk.img.ar/cl i op.w`. `NewRaft.spec` takes `imgLaw γ rc.hk rc.ownSS i`.
    - *Kits.* `srvBundle` holds raft's quarter and the kit's invariant `inv hraftimg (∃ m, imgQ)` (`imgInvs_alloc`
      at `kit_draw`). rserver's `srvPkgP` keeps the invariant. The stores convert by `isLogStore_triv` and
      `isStableStore_triv`. `imgLaw_inv` gives `NewRaft`'s premise, and `imgFree_inv` gives the arm and crash
      laws' accessor.
    - *Deleted (unused):* `handlers/Base`'s and `InstallBase`'s `setTerm_step`, and `runCandidate`'s `setTerm_cb`.
  - **Contracts re-proved, for the packet (im2)** (Today / With / Why / Risk):
    - *`NewRaft.spec`.* Today: the stores' `isLogStore`/`isStableStore`. With: the H contracts at raft's hooks, and
      `imgLaw`. Why: raft steps the client's image at its writes. Risk: low (kits discharge it trivially).
    - *`compactLogs(WithTrailing).spec`.* Today: `x < 2^62`. With: also `1 ≤ x`. Why: the compaction is an image
      step under a snapshot, which needs `lat ≠ none`. Risk: low (both callers knew it).
    - *`srvDurInv`, the window laws, `raft_arm`, `dead_fire`/`dead_vacant`, `bootRewrite_S`.* Each change is
      described above. They are raft-internal, and every caller was re-proved. Risk: low.
    - *`ImgHooks`.* With: `N_disj`. *`ImgEv`.* With: `snap`. Why: the masks, and the boot's discard. Risk: low.
  - **sd's `durLb` request** (`c ≤ dur.1` in `cidxProv`): done by helper rx (`cidxProv c := ⌜c = 0⌝ ∨ durLb γ i c ∗ …`).

## 5. Raft-side changes (the hooks), with estimates

Approved by the coordinator (2026-11-30) as proof-internal changes to raft's own specs and proofs: no
new axiom, no premise, no statement change. **Condition:** none of R1-R6 may change the statement text of
`hraft_robust`, `hraft_nocrash_robust` or any kit's; if one would, stop and report. Each hook is a
parameter of a contract (an abstract persistent predicate, or for R5 an exclusive one) chosen by the
client; the kit instantiates it trivially (`True`), so the existing theorems only re-instantiate.

- **R1 Request annotations.** *Today:* a request's contract (`iface/Net.lean`'s `rpcP`, `aeReq`, `rvReq`,
  `tnReq`) carries raft's protocol facts only (`aeValid`, `candIs`, the header). *With:* each request also
  carries the sender's tokens, a client parameter (append: the copy token; vote: the vote fact's token;
  TimeoutNow: its fact; every message: the sender's term token); the kit's `rpctransport` carries them
  over net/rpc (its service spec parametric); raft passes the vote token from `rvReq` into the vote
  windows (`.vote`, `LastVoteCand`) and the term token into `.term (.set t)`. *Why:* the binding's
  `StoreEntries`/`SetVoteFor`/`AdoptTerm` need the fact the request stands for to be in the checker
  already (reported by its sender), which only the sender's tracer knows. ~0.3k (iface) + 0.5k
  (rpctransport) + 0.4k (handlers' windows).
- **R2 Response annotations.** *Today:* `aeResp`/`rvResp`/`pvResp` carry raft's facts (`ackIs`, `voteIs`).
  *With:* the responder's transport adds its reply's token (grant, pregrant, ack, term), returned to the
  requester with the response. *Why:* the requester's `rpc.return` and what follows from it (a quorum, a
  commit) need the responder's reply to have been reported. ~0.3k (iface + rpctransport, with R1).
- **R3 Tallies.** *Today:* `electSelf`/`runCandidate` count granted votes; pre-votes carry no protocol
  fact at all. *With:* per round, the set of voters whose granted response carried a grant token
  (pre-grant token for `preElectSelf`), handed to the observer at `Leader` (`obsArg`) and to the
  `.term .elect` window. *Why:* `BecomeLeader` needs a quorum of reported grants, `StartElection` with
  pre-vote a quorum of reported pre-grants (`MayStartElection`). ~0.6-1k.
- **R4 Commit provenance.** *Today:* the commitment computes the commit index from match indexes; the
  `commitIndex` cell's value has no recorded justification beyond raft's safety facts. *With:* the
  commitment's per-follower match carries the ack token, a recorded commit a quorum of them, and the
  `commitIndex` cell (`cidxCell`) keeps a provenance for its value: a leader commit of the node's term
  with reported acks (`LedCommit`), or a follower commit set while handling the flight `F` (`c ≤ F.lci`,
  the log holding `F`). *Why:* the commit the tracer reports (`fsm.apply`'s, a reply's, a request's
  `LeaderCommitIndex`) must be one the binding can explain from reported facts. ~1-2k: the replicator,
  `commitment`, `leaderLoop`'s commit case, `appendEntries`' commit update.
  **Done 2026-11-30 (helper rc, over Antithesis's patches R1-R5):** `core/Defs`: `matchJ γ rc i j T m` (a
  match index's justification: `i`'s own ack; `j`'s `ackIs` with `rc.hk.net.resp j (.ae i T prev pt ents lci)
  true rt`, `m = prev + |ents|`; or a valid install's `lciOk` with `rc.hk.net.resp j (.is i T m st) true rt`),
  `ledCommit γ rc i T c` (the binding's `LedCommit`: a quorum `Q` of the voters of a configuration entry of
  `llog T`, each `∃ m ≥ c, matchJ`), `cidxProv γ rc i c` (`0`; a leader commit of `i` in `T` past `len0`,
  recorded, with `ledCommit`; a follower commit `c ≤ min(lci, prev + |ents|)` of a valid `aeValid T …` with
  `termLb i T`; or `rc.hk.commit.boot c`). `commitInv`/`isCommitment` take `rc` and keep `ledCommit`;
  `commitment.getCommitIndex` returns it. `cidxCell` keeps `cidxProv` of its value: `setCommitIndex` takes it,
  `raftState.getCommitIndex` returns it (replicator form; a third form over `cidxCell` only), the new
  `Raft.CommitIndex()` spec (any goroutine) returns it, `setupAppendEntries` returns it for its
  `LeaderCommitIndex`. `CommitHooks.boot` (default `True`): `NewRaft`/`restoreFromCommittedLogs` take
  `⌜RestoreCommittedLogs = false⌝ ∨ □ ∀ k, rc.hk.commit.boot k` (kits: `boot_trivial`). `isTransport`'s
  InstallSnapshot success carries `respAnn`; `isPipeline`/`pipeFut` take the sender (`isPipeline x γ hk i j T`;
  kit `isPip p γ i j T`, `futQ γ i T`). No axiom, premise or `sorry`.
  **Addendum (helper rx, 2026-11-30):** `cidxProv γ rc i c := ⌜c = 0⌝ ∨ durLb γ i c ∗ cidxWhy γ rc i c` (`cidxWhy`: the
  three reasons above), so every reported commit is within the node's durable prefix (sd's `durLb`); the follower
  reason carries `ackIs γ i T (prev + |ents|)` (`appendEntries` fires `ackFollower_R` before `setCommitIndex`: sd's
  finding 1). `setCommitIndex`'s update yields the `cidxProv` (a leader commit's `durLb` is `commit_learn`'s step's).
- **R5 Flight token and freshness.** *Today:* a handler's writes and its `Respond` carry no link to the
  request being handled, nor any statement about the responder's state when it answers. *With:* the RPC
  handed to raft carries an exclusive flight token (from the tracer's `deliverOne`); raft lends it in the
  windows of the writes it makes while handling the RPC (`.fstore`/`.trunc`/`.term` of `appendEntries`)
  and returns it at `Respond` with its main view (a ghost step at the deferred `Respond`, holding
  `srvVq`). *Why:* `StoreEntries`/`DeleteSuffix` must be tied to the pending request (`Storing`,
  `Deleting`), and the reply's facts must be about the responder's state until the reply is reported
  (every later write's `flushReply` reports it first; a write in progress cannot overlap `Respond`).
  ~0.8-1.5k: processRPC and the five handlers, the windows.
  **Done 2026-11-30 (helper r5):** `NetHooks.done j m ok rt` (the answer's token) and `NetHooks.fseen j m`
  (persistent, `fseen_mint : flight j m ⊢ flight j m ∗ fseen j m`); `raftAnn hk j` asks `hk.net.done j` of
  every response (the heartbeat handler has `hbAnn`, nothing asked: the traced deployment registers none).
  The client's law `core.respLaw rc i` (`NewRaft`'s premise, `isRaft` keeps it, `isRaft_respLaw`):
  `respFresh m ok rt A B → flight i m ∗ ▷ ownL A ∗ ▷ ownS B ⊢ |={⊤∖durN}=> done i m ok rt ∗ ▷ ownL A ∗ ▷ ownS B`,
  `respFresh` (`iface/Net.lean`) the stores' freshness: stored `CurrentTerm = rt` (a pre-vote: or `rt = T`
  with the stored term below), an append success of term `T` with every entry the log store holds at
  `prev` and `prev+1..` of the request's term, a granted vote of term `T` stored with its candidate. Raft
  fires it at every `Respond` of `appendEntries`, `requestVote`, `requestPreVote`, `timeoutNow`,
  `installSnapshot` (`core/CrashLaws.respFire`: `srvDurInv` opened with the crash token, `srvV` agreeing,
  `respFreshS` in raft's terms → `respFresh_of`). The flight token is lent to the `.fstore`/`.trunc`
  windows (`winFlight`; `Pend.fstore`/`.trunc` record the sender `snd`, so the token comes back the same) and
  back. A follower commit's provenance (`cidxProv`) records `fseen i (.ae snd T prev pt ents lci)`. With
  R6: a `.term (.set t)` window with `t > s.term` carries `roleW rc stFollower` (`winRole rc s p`;
  `setCurrentTerm` takes `s.term < t → st = stFollower`: every adopting call follows `setState(Follower)`,
  checked at all six proof call sites, runCandidate's two included). Kits: `respLaw_trivial`,
  `hbAnn_trivial`. No axiom, premise of a top-level statement, or `sorry`.
- **R6 Role ghost.** *Today:* `raftState.state` is a plain cell; the observer is told the new state with
  no ghost; windows carry no role. *With:* the cell gets a ghost view; `setState`'s observer call
  (`filterOk`/`obsArg`) receives the old and new state with the ghost; every window carries the current
  role; `State()`'s spec returns the ghost's value. *Why:* `LogStore`'s choice between `LeaderAppend` and
  `StoreEntries`, and `AdoptTerm`/`StartElection`'s role test, read the role the checker holds, which
  must be raft's. ~0.4-0.8k.
  **Done 2026-11-30 (helper re):** the role ghost is `rc.dur.role` (a crash-state name: the window families name only
  `rc.dur`; allocated by `durNames_alloc`, handed to `NewRaft`); the main goroutine lends a quarter (`roleW rc st`) to
  every write window (`winRes`'s `winRole`, none for a discard; the `LastVoteCand` window) and to a role change's
  observers (`obsRole rc st0 d`, through `observe`/`filterOk`); `Raft.State()` returns `st` exactly with `roleW rc st`.
  **Off the main goroutine (helper rx, 2026-11-30):** the client's mirror `rc.hk.elect.role i st` (`ElectHooks.role`,
  exclusive) lives in the `state` cell's invariant at the cell's value (`stateCell r rc i`); `setState` moves it at
  the store by the client's law `roleLaw γ rc i` (`NewRaft`'s pure premise, `isRaft_roleLaw`; given `obsArg`,
  persistent), and `NewRaft` takes it at `Follower`; `Raft.State()`'s third form hands it to a client step at the
  read (`∀ st, role i st ={⊤ ∖ ↑stateN}=∗ role i st ∗ Q st`), on any goroutine. Kits: `role_trivial`,
  `roleLaw_trivial`. Client-facing statement: `/shared/tmp/i68h2/rx/SHARED.md`.
- **R3 status (helper re, 2026-11-30).** Leader: `voteTally` keeps each grant's report (`voteAnn`: own vote or
  `respAnn`); `obsArg γ hk i s leaderObs = leaderIs ∗ voteQuorum γ hk i s.term`. Election: the `.term .elect`
  window carries `winElect` = `electWhy γ rc i T` = `⌜rc.pvd = true⌝ ∨ rc.hk.net.tn i ∨ pvQuorum ∨ ⌜pvTallyPending⌝`
  (`RCtx.pvd`, `NewRaft`'s premise `c.PreVoteDisabled' = rc.pvd`; the transfer flag's cell holds `hk.net.tn i` when
  true). Left: the pre-vote tally (voter tokens on `pvP`, `pvTally` in `runCandidate`), then drop `pvTallyPending`.
  **Done (helper pv, 2026-11-30):** `pvP γ hk i T V γp` carries the voter's token `j ↪[γp] ()` and `⌜j ∈ V⌝`
  (`preElectSelf` allocates `γp` and asks the voters `V = cfgOfC γ.cv s.log`, as `electSelf`); `runCandidate`'s
  pre-election phase (`candPhase`, new argument `pg`) holds `Lq = s0.log` and `pvTally γ hk i T γp G` (distinct
  voters, each with `pgAnn`) with `uint.nat pg = G.length`; a won pre-election gives `pvQuorum` (`pvTally_quorum`)
  to `electSelf`. `electWhy` is `⌜rc.pvd = true⌝ ∨ rc.hk.net.tn i ∨ pvQuorum γ rc.hk i T`: no vacuous disjunct.
- **R7 Pre-vote off** (found by helper leaf; approved by the coordinator 2026-11-30: `PreVote` stays in the deployment). *Today:* raft's
  `cfgOk` (`core/Defs.lean`) requires `PreVoteDisabled = false`: `NewRaft`'s spec covers pre-vote on only
  (every kit runs `DefaultConfig`). *With:* the conjunct dropped; `runCandidate`'s `preVoteDisabled` branch
  (straight to `electSelf`) and the handlers' refusal of pre-votes proved. *Why:* the statement's
  deployments with `preVote = false` (Antithesis's `NoPV` configurations). ~0.3-0.8k. (Alternative, a
  statement change: the program always runs pre-vote on.) **Done 2026-11-30 (helper r78):** `cfgOk` lost the conjunct; `raftImm` holds
  `∃ pvd, preVoteDisabled ↦□ pvd`; `NewRaft` joins on `PreVoteDisabled || !true`; `runCandidate` joins on the
  condition's value (pre-vote off: no `cft` load, `electSelf`); Go reads `preVoteDisabled` nowhere else (the
  pre-vote handler does not consult it). `hraft_ant.raftCfgOk` is now `cfgOk c i ∧ PreVoteDisabled = !preVote ∧ …`.
- **R8 Snapshot `Create` may fail** (found by helper leaf; approved 2026-11-30, on the condition that every implementer of `isSnapStore` still proves it and no client proof relies on `Create`'s success). *Today:* `isSnapStore`
  (`iface/Stores.lean`) has `Create` succeed. *With:* `Create` may return an error, which raft's
  `takeSnapshot`/`installSnapshot` already handle in Go (their proofs gain the branch); existing stores
  meet the stronger form. *Why:* H2's `tracer.NoSnapshots` refuses `Create` (how the program enforces "no
  snapshots"). ~0.2-0.4k. **Done 2026-11-30 (helper r78):** `Create`'s continuation is `(success) ∧ (∀ sk err, errOk err -∗
  ⌜errNoFmt err⌝ -∗ Φ (sk, err))` (`errOk`/`errNoFmt` moved from `iface/Net.lean` to `iface/Stores.lean`: raft
  formats the error with `%v`, `fmt.wp_Errorf_snapCreateErr`); `takeSnapshot` returns the formatted error,
  `installSnapshot` responds with it after draining the stream. Implementers (`snapstore`, `disk.Snaps`, the
  conversion `rserver.isSnapStore_conv`) take the left conjunct; clients other than the two callers use only
  `List`/`Open`. `tracer.noSnapshots_isSnapStore` (`tracer/SnapStore.lean`, view `noSnapsOwn`: `⌜old = none⌝`)
  for H2's server; the leaf specs of `errNoSnapshots`/`Create` now give the error's `Error()`, `List`/`Open` a
  later credit (`£ 1`, to commit the store's atomic update at the return).
- **Small.** *Today/With:* `pvResp` granted gains `req.term ≥ term ∧ upToDate`; responses get their own
  term's lower bound (`termLb γ j rp.Term`); `LastVoteCand`'s window gets `candIs`/`upToDate`;
  `rpctransport`'s errors are shown never to contain `"unexpected command"`. *Why:* `preElectSelf` counts
  an error with that text as a grant, and the binding's grant/vote guards need the bounds. ~0.3k.

## 6. Validation against real streams

`/shared/tmp/i68h2/refine/zz_stab_test.go` (scratch, not committed; run inside `check/` as an external
test package): for each of H0's 160 streams (`/shared/tmp/i68/streams/`, crash-free prefix: up to a
node's second boot; 431k events), and each event `e` of node `n`, take the next up to 64 events of other
nodes first (stopping at one the checker rejects without `e`, i.e. a causal successor, or at `n`'s next
event), and check `e` is still accepted after each. **992,907 delays tried, 0 failures, 7,871 of them
across a GC step.** (K = 8: 861,864 delays, 0 failures.) The races C1/C2 are not in the streams (H0's
runs never hit them): they are found by reading the code. H2's own streams (`/shared/tmp/i68h2/streams/`)
did not exist yet.

## 7. The Lean module

`Sim/Defs.lean` (defs tier; imports the checker's `Tla/Check` and `proto/Model` only): `nameOf`,
`entOf`, the event builders mirroring `tracer/events.go` (with the sink's `FNode`), the fact builders,
`Dur`/`Write`/`NodeV`, `SimNode`, `FactOk`, `Sim`, `Tok`/`TokOk`, `Takes`, the laws above, and proved: **`sim_gc : sim_gc.law`** (GC keeps `Sim`
and `violated`), from `gc_frame` (GC changes only `ledLog`, `msgs`, `done`), `violated_gc`, `gc_keeps`,
`gc_ledLog_sub`, `gc_msgs_sub`, `gc_keeps_timeoutnow` (via `foldlM_filter_mem`,
`isGarbage_timeoutnow`). Built on the VM (`lake build` of the module, no warning); tier defs.

## 8. The laws proved (helper sa, 2026-11-30)

`Sim/Eval.lean` (generic: names and positions, GC under `Sim` with every token, `Checker.next` taken
apart, `step_write`, `track_noCommit'`, `Sim.frameG`, quorum lemmas; the names sb's `Sim/Step.lean`
also has are prefixed `ev_`), `Sim/Stores.lean`, `Sim/Role.lean` (defs tier, built, no sorry):
`sim_stableSetAdopt`, `sim_stableSetSame` (new: `NewRaft`'s write-back of the stored term),
`sim_stableSetElect`, `sim_stableSetVoteCand`, `sim_stableSetVoteTerm`, `sim_roleOther`,
`sim_roleLeader` (with `LeaderCompleteness`'s check of the election won: `termLen` + `ICommits` + `ILC`).
`sim_noStep` is sb's.

**Premise changes** (all the laws take `PInv σ`, available at Report):
- `sim_stableSetAdopt`: `(V i).role = follower` (was `role ≠ candidate ∨ t ≠ term + 1`): `AdoptTerm` makes
  the checker's role follower, which `SimNode` needs the view's to be. True of raft (it steps down before
  every adopting `setCurrentTerm`, and the tracer reports the role first), **but raft's window does not
  give it**: `winRole` is `∃ st, roleW rc st`; the hook must add `st = Follower` for a `.term (.set t)` with
  `t > s.term`.
- `sim_replyVote` (sb's): granted needs raft's own vote `σ.votes i T = some (c, _, _)` (R5's `voteIs`), to
  rule out the vote being only announced.

**`Sim` changes** (each where a law needed it): `FactOk`'s vote request is from a server (was `σ.cand`:
`StartElection` adds the fact before raft's `recordCand`); a vote of `votes` may be the node's announced
`LastVoteTerm` write (`SetVoteTerm` is taken at the report, raft's vote at the commit); new fields
`termLen` (I5), `leaderOk` (I3), `srvLen` (I4), `voteRec` (I6), statements in `Sim/Defs.lean`.

**Left** (not proved): `sim_logStoreLeader`, `sim_logStoreFollower`, `sim_logDelete` (their `Track` tests
`LogMatching` against every other node's checker log, and `CommittedEntriesPreserved`: `Sim` needs a
log-matching invariant over the checker's logs, e.g. every node's `cur.log` is `LMok` for `σ`'s leader logs
extended by the leader's announced append; I4 + `IDur` give `CommittedEntriesPreserved`, a truncation being
past the durable prefix), `sim_made` (needs the step's facts as premises: for `.vterm T` the vote
`σ'.votes i T = some (vcand, _, _)`, for a leader's `.store` `σ'.llog T = σ.llog T ++ es`, and no other
term's leader log moved), and the boot law (before its boot a node is not `ready`, which `SimNode`
requires: `Sim` needs a variant with unbooted nodes; not stated).

### Helper sc (2026-11-30): the log writes, the write made, the boot

`Sim/Logs.lean` (defs tier, VM-built, no sorry, no axiom): `sim_logStoreLeader`, `sim_logStoreFollower`,
`sim_logDelete`, `sim_made`, `sim_boot`, and `sim_init` (`Sim cfg (init0 cfg) (proto.init srvs g cv)
(fun _ => bootV g)`: every server a bootstrap voter, `cfg.server = setOf (srvs.map nameOf)`, `cfg.nil = []`,
`g` of term 1 and kind config). Generic: `XLog`/`xlog_agree`/`matching_of`/`lmBad_ok` (`Track`'s
`LogMatching`: two nodes' checker logs agree up to every position of equal terms), `cepBad_ok`
(`CommittedEntriesPreserved` from I4 + `IDur` + `ICommits`, a truncation being past the durable prefix,
`tr_gt_dur`), the binding's append checks evaluated (`prevOk`, `hasFirst`, `storeEntries_cases`/`_some`,
`deleteSuffix_cases`/`_some`), `witnesses_eq` (`Storing`/`Deleting` enumerate every fact: all the
successful ones give the same successor, so no `NondetError`), `sim_logWrite` (`Sim` after a node's log write
taken), `LogInv.annLog`, `FactOk_grows`, `leadApp_made`.

**`Sim` changes** (`Sim/Defs.lean`):
- new field `logs : LogInv S σ V` (I7): `lm`, every node's checker log (`cur.log`) is `LMok σ` or a leader's
  announced append on top of its term's leader log (`LeadApp`: `ann = store (|dur.log|+1) es`, `es ≠ []`, of the
  term, `dur.log = σ.llog dur.term`, `σ.leader dur.term = some j`); `annLead`, a node reported leader has
  announced no truncation, and an append it announced is `LeadApp`; `ledAnn`, the checker's leader log of a term
  whose leader announced an append holds it; `ledSorted`, `ledLog`'s terms increasing (`TermFn.with` replaces only
  the first point of a term). Every proved law keeps it (`LogInv.keep`, `LogInv.annW` for the stable writes,
  `ledLog_sub` for GC and the no-step reports).
- `ledLog`'s second disjunct pins the announced append to the leader's term: `LeadApp σ ℓ (V ℓ) ∧
  (V ℓ).dur.term = T` added (without it, `sim_made` could not tell a stale leader log of an earlier term from the
  one the append extends).
- `SimNode`'s `nameOf i ∈ S.ready` is now `nameOf i ∈ S.ready ∨ v.ann = none` (unbooted nodes; the brief's
  "variant" is `Sim` itself): the laws whose step reads `ready.has n` take `nameOf i ∈ S.ready` (the reporter's
  boot report was taken; the collector's ghost knows it), so they hold while other nodes are unbooted.

**Premise changes**:
- `nameOf i ∈ S.ready` added to every law whose step reads `ready` (the stable-store, log and role laws,
  `sendVote/Prevote/TimeoutNow/Append`, `replyAppendOk/TimeoutNow/Vote/VoteMoved`, `fsmApply`); not to the
  `return`s, `noStep`, `recvAppend`.
- `sim_logStoreFollower`, `sim_logDelete`: the pending request's fact in `msgs` (design §1's Iris part,
  `pending[n] = flight ∈ msgs`; `GC` keeps a pending request, `gc_reach`). The "write is the pending request's"
  premise is `flight = some (aeFact …)` with `AEok`, `prevMatch`, `matchedUpTo` of that request (hook R5's
  flight token in the `.fstore`/`.trunc` window). No role premise is needed for the delete (a leader cannot
  truncate: `leaderOk` + the request a slice of its leader log).
- `sim_made` takes the step's facts: `PInv σ'`; `i ∈ σ.srvs`; every leader log unmoved but the node's own term's,
  extended by its append (`σ'.llog T = σ.llog T ∨ σ.leader T = some i ∧ T = dur.term ∧ w = store f es ∧
  σ'.llog T = σ.llog T ++ es`); no other node's vote moved (`σ.votes j T = none → σ'.votes j T = none`); a
  `LastVoteTerm` write's vote recorded (`w = vterm T → σ'.votes i T = some (dur.vcand, _, _)`). A leader's append
  whose ghost step left the leader log as it was is excluded by `PInv σ'`'s log matching (`leadApp_made`).
- `sim_boot`: the reporter not ready, its log nonempty, no request in flight (`Replied` clears `pending` at a boot);
  the report is the stores' (term, vote term, `Name(LastVoteCand)`, first index 1, last index and term).

**Findings**: none in raft or the checker. `sim_stableSetAdopt`'s `role = follower` kept (helper r5's hook).
The Iris side must keep (for `sim_made`) the vote/leader-log frame of a write commit, and (for `sim_boot`) a
"booted" ghost per node mirroring `S.ready`.

**Left**: the committing laws (`sim_sendAppend`, `sim_fsmApply`, `sim_replyAppendOk`, `sim_replyVoteMoved`), and
`Sim`'s stability under the non-write ghost steps between reports (`becomeLeader`, `ack`, `commit`, ...): `LogInv`
and `ledLog` read `σ.llog` of led terms, which only the leader's own append moves, and `LeadApp`/`ledAnn` hold
vacuously for a term without a leader.

### Helper sd (2026-11-30): the committing laws

`Sim/Commit.lean` (defs tier, VM-built, no sorry, no axiom; imports `Sim/Logs`, `Sim/Rpc`, `Sim/Role`). Proved:
`sim_sendAppend` (append and heartbeat; term over, no commit, `RecordedIn`, `LedCommit`), `sim_replyAppendOk`
(ack; commit not moved, `FollowerCommit`, `LateCommit`), `sim_fsmApply` (`SeeCommit`'s three arms, with
`StateMachineSafety`), `sim_replyVoteMoved` (vote or pre-vote, granted or not, `LateCommit`), `sim_replyPrevote`
(commit not moved), `sim_replyAppendFail`. The four committing statements are `HraftSim.C.sim_<kind>.law` and
supersede `Sim/Defs.lean`'s `sim_sendAppend/fsmApply/replyVoteMoved/replyAppendOk.law` (delete those). Generic:
`track_commit` (`Track` with `CommitRec.c > 0`: `chain'`, `termLen'`, `srvLen'`, no violation from each property's
condition), `track_apply0`, `commit_post`/`nocommit_post` (`Sim` and `SimC` after the step), `lc_ok`
(LeaderCompleteness from `I3` + `ILC`), `cep_ok` (CommittedEntriesPreserved from `I4` + `IDur`), `ledCommit_true`,
`recordedIn_eval`, `ledCommit_mono` (across `GC`), `sms_ok`.

**`SimC`** (a separate structure, beside `Sim`; every other law keeps it with `SimC.keep`, `GC` with `SimC.gc`/`gcStar`):
`commitOk` (a checker commit index is within `chain` and the node's durable prefix `dur.1`), `curDur` (an announced
write keeps `dur.1`: sc's stores at `|log|+1`, `tr_gt_dur` for deletes; `sim_made` trivially), `leadAnn` (implied by
sc's `LogInv.annLead`; can be derived and dropped), `ledHas` (a recorded leadership not over has its leader log:
`BecomeLeader` adds both, `GC` drops only terms over), `confLen` (`confirmed` covers the servers). `sim_init` must
give it (commit indexes 0, the lists of `Server`'s length).

**Premises (what raft gives)**: `c ≤ (σ.srv i).dur.1` for every commit reported (raft's `durLb γ i c`: the
`commitIndex` cell's value is `≤ dur.1` by `IDur`, but `cidxProv`/`CommitIndex()`/`setupAppendEntries` do not export
it: **add `durLb` to what they return**, a small R4 addendum). A leader commit is `LedOk` (R4's leader `cidxProv`:
leadership reported, `σ.leader`, past `len0`, `σ.commits`, `AckQuorum` from the `resp` annotations); a commit
already recorded is `RecOk S T c` (the token the send that carried `c` returns: `sim_sendAppend`'s output; R5's
`fseen` of the flight must carry it); a follower commit is the flight's (`c ≤ lci`, `c ≤ prev + |ents|`).

**Findings** (no case of the binding rejecting a step raft makes was found; three proof obligations for raft/the
Report proof):
1. **`ackFollower` after the commit.** `Raft__appendEntries`'s proof fires the follower's ack ghost step
   (`ackFollower_R`, after `processLogs`) after `setCommitIndex`; the FSM goroutine can apply the new commit before
   it, and the binding's `SeeCommit` third arm then adds the ack fact, whose `FactOk` needs `σ.acked`. Fix
   (proof-internal): fire `ackFollower` right after the store, before `setCommitIndex`. `sim_fsmApply` takes
   `σ.acked i T (prev+|ents|)`.
2. **Reply with an own leader commit `c ≤ lci` beyond the request's last index.** The binding takes
   `FollowerCommit` whenever `commit ≤ m.commit`, and `CommitBeyondConfirmed` then needs `c ≤` the confirmed index.
   A follower whose `c` is its own earlier leader commit (unreported) with `last < c ≤ lci` would be flagged.
   Unreachable in hashicorp raft (a leader's first success to a follower has `prev ≥` the follower's matching
   prefix, which holds `c`), but not given by raft's contracts: `sim_replyAppendOk` takes `lci < c` for the leader
   disjunct; the Report proof must exclude the gap (or raft must export `c ≤ prev + |ents|` when `c ≤ lci`).
3. **`fsm.apply` of a follower commit when the binding's `LedCommit` also holds.** The binding then records the
   commit with the entry's term (`ledRec`), and `LeaderCompleteness` for it needs "committed by an ack quorum of all
   servers in that term ⇒ every later leader holds it": `ILC` gives it for `committed` with an admissible
   configuration, which needs H2's fixed configuration (all servers voters, no configuration entry) as a `σ`
   invariant. `sim_fsmApply`'s flight disjunct takes `S.ledCommit k c = .ok false`; adding the configuration
   invariant (or a `PInv` lemma) removes it.
4. `sim_replyVoteMoved` takes a leader commit only: a follower commit moved at a vote reply is excluded by
   `flushReply` (the flight's reply, with its commit, is reported before any later reply): the Report proof.

VM builds: `lake build …Sim.Commit` (1515 jobs, clean), `etc/tier-check.py --check` ok (Commit: defs).

### Helper tw (2026-11-30): the tracer's sender, sink and basics

Proved (no axiom, no `sorry`; `antithesis/Link.lean` regenerated and built), in `tracer/`:
- **Vocabulary** (`SinkDefs.lean`, defs): `isSender x P` (an interface value delivering reports of an abstract
  `ReportProto` `P`: `p ↦□ w`, `reportOwn w □ va`, `P.sent`, `repFits va` ⊢ returns `sendOk P va` = `taken ∨ stale`);
  `isRPCSender s P` (connection to an address serving `collSvc P`, `antCodec` installed); `SinkCtx` (`P`, node `id`,
  `name`, `gen`, report state `R : Nat → IProp`); `isTraceSink s sc` (lock holds `seq = r` and `R r`); `sinkHeld s r`;
  **`emitStep sc ev r Q`**: `R r ={⊤}=∗ ⌜r+1 < 2^64 ∧ repFits (repOf sc (r+1) ev)⌝ ∗ P.sent … (atNode name ev) ∗
  (sendOk ={⊤}=∗ Q (r+1))` — the caller registers (`ant_register_sync`) and claims (`ant_claim`) inside it; the sink
  only numbers, orders and delivers. `SenderLaws.isSender_rpc`: an `*RPCSender` is a `Sender`.
- **Specs/proofs**: `NewRPCSender`, `RPCSender.Send` (loops until `CallOK`; the report read-only so a resend reuses
  it), `NewSink`, `Sink.emit`/`Emit`/`Begin`/`End`.
- **Tracer basics** (`TracerDefs.lean`: `TracerCtx` = sink, raft's `γ rc i`, ghost contents `roleR` of `lastRole`
  and `flightR` of `flight`; `isTracer t tc γa` with `attached` a broadcast channel publishing `t.r ↦□ r ∗ isRaft r`;
  `attachTok`; `roleStep tc role Q`): `New`, `await`, `raftOrNil`, `commitIndex` (`cidxProv`; `0` before Attach),
  `reportRole`, `syncRole` (with the caller's `roleW rc st`: `Raft.State`'s strong spec).

Hypotheses left to the callers (not yet dischargeable here): `repFits` of every report (frame ≤ `maxFrameN`,
weight < 2^64: a report of a large `log.store` can exceed net/rpc's 1 GiB frame, which `Send` does not check; bounded by
the deployment's command sizes, to be shown), and `r + 1 < 2^64` (the sink's lifetime counter: a receipt bound,
`notes/bounds-plan.md`); both are outputs of the caller's `emitStep`. `syncRole` asks the caller for a quarter of the
role (`roleW`): where that quarter comes from at each report point is R6's accounting, not settled here.

Not done: `observe`, `Attach` (needs `filterOk` of the closure, hence `observe`/`flushReply`), `flushReply`,
`reportReply`, `Boot`, the traced transport (`tracedTransport.*`, `deliver`/`deliverOne`, `Transport`, `beforeSend`) and
the traced FSM (`Apply`, `Snapshot`, `Restore`).

### Helper se (2026-11-30): consolidation

Branch `hraft-antithesis-h2b-se/2026-11-30`; `Sim/Sync.lean`, `Sim/Laws.lean`, `Proto/Laws.lean` new; `Sim/Defs.lean`,
`Commit`, `Logs`, `Stores`, `Role`, `Rpc`, `Step`, `Eval`, `Proto/Defs.lean` changed. Defs tier, VM-built (with the
antithesis `Link`), no axiom, no `sorry`; `etc/tier-check.py --check` ok.

**The statements, final.** `Sim/Defs.lean` holds every law: the superseded `sim_made.law` (over `Grows`) and the
first statements of `sim_sendAppend`, `sim_fsmApply`, `sim_replyVoteMoved`, `sim_replyAppendOk` are deleted; the
committing laws are sd's (`Sim/Commit.lean`'s `C.sim_<kind>`, now internal) without the separate `SimC`, with
sd's `sim_replyAppendFail` and `sim_replyPrevote`; `NodeKeeps`, `MadeOk`, `sim_madeH.law`, `sim_sync.law` moved
there from `Proto/Defs.lean`. `SimLaws` (`Proto/Defs.lean`) is a structure, one field per law naming its theorem;
`Proto/Laws.lean`: **`simLaws (hT : tok_stable.law) : SimLaws`**.

**`SimC` folded into `Sim`** (field `com`), sd's `leadAnn` dropped (`Sim.leadAnn`: `LogInv.annLead` with the cut).
Its fields: `commitOk`, `ledHas`, `confLen` (sd's), and two changed or new:
- `annCut` (`AnnCut`) in place of sd's `curDur` ("the announced write keeps `(σ.srv j).dur.1`"), which is not
  stable under `σ`'s growth (a durable prefix grows between syncs). `AnnCut` is: a store appends at the end; a
  delete is a truncation whose precondition (`truncatePre`, at the stores' term) holds; a `LastVoteTerm` write is
  of a term above the stored vote term. It survives `GrowsH` + `NodeKeeps` (`AnnCut.growsH`: the term is pinned
  between `GrowsH`'s lower bound and `NodeKeeps`' upper one), and gives `curDur` in every state with `PInv`
  (`SimC.curDur'`, by `tr_gt_dur`). The vote-term clause is what `sim_sync` needs for `Sim.votes`' second disjunct:
  a vote only announced stays unrecorded, since a recorded vote of `T` needs `T ≤` the vote term (`IVotes`), which
  `NodeKeeps` keeps below `T`.
- `flightOk` (gl's copy-count plan, its pure part): a node's request in flight is an append to it, and a fact or
  of a term the node left. `GC` never removes a pending request (`gc_keeps_pending`; `sim_gc` moved to
  `Sim/Step.lean` for it). So the four laws that took "the request is still a fact" (`replyAppendOk`, `fsmApply`'s
  follower arm, `logStoreFollower`, `logDelete`) no longer do (`Sim.flight_msgs`), and **`sim_recvAppend` takes
  instead: the request is a fact with a copy in flight (`0 < Count(done[pos n], m)`), or of a term the node left**
  (`GC` keeps such a request until it is pending, `gc_keeps_counted`). That premise is the copy count's to give
  (§4: the invariant's `#copies(n, m) ≤ Count(done[n], m) ∨ currentTerm[n] > m.term`, and "a counted request is a
  fact or of a term left", both whole-step facts of the checker like `tok_stable`); `accOk_recvAppend` takes it as
  `hcp`.

**Proved.** `sim_sync` and `sim_madeH` (`Sim/Sync.lean`; madeH is sc's `sim_made` over `GrowsH`, `MadeOk`,
`NodeKeeps`: exactly gl's statement), `sim_init` with `com`, every other law with `com` kept (the frame lemmas
`SimC.keep`/`congr`/`terms`/`ann`/`flight_keep`/`flight_sub`).

**What `simLaws` and the laws still need** (none is an axiom; each is named where it is taken):
1. `tok_stable.law` (hypothesis of `simLaws`): not proved. It is a property of every non-`boot` step of the
   checker (facts removed only by `GC`'s `Garbage`, leaders, votes and `ready` only grow, terms only rise), over
   the binding's whole step function (`check/Tla/Binding.lean`, 1.1k lines); the same monotonicity lemma would
   give the copy count's step law and the `cidx` token's stability. Estimate 1-2k lines.
2. Law premises about the checker's state that are no token yet (the tracer cannot state them):
   `c ≤ S.commitIndex[k]!` (`replyVote`, `replyAppendFail`, `replyPrevote`, `replyAppendOk`, `fsmApply`): a token
   `Tok.cidx` (above), minted by the laws that move a commit index (their conclusions need it added);
   `RecOk S T lci` (`sendAppend`): a token `Tok.rec T c` (`RecOk ∨ Over(T)`, stable: `chain` and `termLen` only
   grow), minted by `sendAppend`'s conclusion; `S.transfer[k]!` (`stableSetElect`) and `nameOf i ∈ S.tn`
   (`replyTimeoutNow`): view fields `NodeV.xfer`, `NodeV.tnIn` tied in `Sim.com`, set by the laws of the reports
   that change them (`roleOther`, `roleLeader`, `stableSetAdopt`, `stableSetElect`, `noStep`'s `rpc.recv
   timeoutnow`, `replyTimeoutNow`, `boot`); not done (every one of those laws' view update changes, and
   `Proto`'s `accOk_*` with them). `replyVoteMoved`'s `S.commitIndex[k]! < cm` needs no token: the accept proof
   splits on it (`sim_replyVote` below it). `fsmApply`'s follower arm's `S.ledCommit k c = .ok false` (sd's finding
   3) does: the fixed-configuration invariant on `σ` removes it (sd's proof of that arm, reworked).
3. Raft-side premises (law premises the Report proof discharges from raft's facts, R4/R5): `c ≤ (σ.srv i).dur.1`
   for every reported commit (`durLb`, the R4 addendum: `sendAppend`, `replyAppendOk`, `fsmApply`,
   `replyVoteMoved`); `σ.acked i T (prev + |ents|)` at a follower commit (`replyAppendOk`, `fsmApply`), which needs
   `ackFollower` fired before `setCommitIndex` (sd's finding 1); `lci < c` for a leader commit at an append reply
   (sd's finding 2); `LedOk` (R4's leader `cidxProv`).

VM builds: `lake build …Proto.Laws …Proto.Hooks …Sim.Laws …Link` (5089 jobs, clean).

### Helper tx (2026-11-30): the tracer's FSM, outgoing transport, observer, boot and replies

Proved (no axiom, no `sorry`; `antithesis/Link.lean` regenerated and built, with `tracer/FsmIface.lean` and
`tracer/TransportIface.lean`), in `tracer/`:
- **The caller's steps** (`TxDefs.lean`, defs; persistent laws in tw's `emitStep` style, hypotheses of the specs):
  `syncLaw tc` (a report point off raft's main goroutine borrows a quarter of raft's role, `roleW`, and reports
  that role), `applyLaw tc fsmOwn` (`fsm.apply` from `isFSM`'s premises and `cidxProv` of the commit read),
  `obsLaw tc` (a role change raft announces, from `obsArg` and the lent `roleW`), `bootLaw tc ownL ownS` (the boot
  report from the owned stores; `bootLastTerm`), and per outgoing kind `aeLaw`/`rvLaw`/`pvLaw`/`tnLaw` (`rpc.send`
  gives the wire's request annotation `(wa j).req m` from raft's request facts; `rpc.return` gives raft's
  `respAnn` from the responder's facts and `(wa j).resp`; `rpc.fail` nothing), bundled as `txLaws tc wa`.
  `TracerDefs.lean` gains `replyStep tc rpc resp Q` (what `reportReply` may do with raft's answer: nothing for an
  error, `rpc.reply` for an append/vote/pre-vote/TimeoutNow answer, the request read-only `p ↦□ rq`, the response
  struct owned) and `flightCell tc f` (`replyMu`'s invariant is now `t.flight ↦ f ∗ flightCell tc f`: none with
  `flightR null`, or an `*inFlight` with its `in`/`out` bags and the step `Pin resp ={⊤}=∗ replyStep … (Pout resp ∗
  flightR null)`); `New` re-proved. `bag_nb_recv_au_alt` (the `Alt` non-blocking bag receive; raft's
  `ChanLemmas.bag_nonblocking_recv_au` is the `Inner` one; both belong in Perennial's `Bag.lean`).
- **FSM**: `Tracer.FSM`, `tracedFSM.Apply` (await, role, `evApply` with `Raft.CommitIndex()`, the store's `Apply`),
  `Snapshot`, `Restore` (over the store's `isFSM`); `tfsm_isFSM` (raft's `isFSM` of the traced FSM over the store's)
  and `tfsm_types` (neither `BatchingFSM` nor `ConfigurationStore`).
- **Outgoing transport**: `beforeSend`, `tracedTransport.{AppendEntries, RequestVote, RequestPreVote, TimeoutNow,
  InstallSnapshot (refused, errRefused), AppendEntriesPipeline (raft's ErrPipelineReplicationNotSupported),
  Consumer, LocalAddr, EncodePeer, DecodePeer, SetHeartbeatHandler (ignored)}`, `errRefused`; `tt_isTransport`:
  `isTT tt … wa W C ch ∗ txLaws tc wa ⊢ isTransport ⟨*tracedTransport, tt⟩ tc.γ tc.rc.hk snapP tc.i ch` (`isTT`:
  the inner kit transport `isTrans … wa …` and the traced consumer `isRpcChan … (raftAnn tc.rc.hk tc.i)`).
- **Tracer**: `observe` (filter: `flushReply`, then the role, `obsLaw`; gives back `obsArg`/`obsRole`), `Attach`
  (`NewObserver` with the closure's `filterOk`, `RegisterObserver`, `t.r`, `attached` closed with `attP`, `syncRole`),
  `Boot` (the stores' atomic reads from owned contents), `reportReply`, `flushReply` (non-blocking receive on the
  flight's `in`, report, forward on `out`).

**Hypotheses left** (all through the laws above, persistent, the deployment's to prove): `syncLaw` is **not
dischargeable as raft stands** (raft lends `roleW` only to its main goroutine's windows and observers; the sending,
delivering and FSM goroutines hold none: R6's accounting must give them a way to read the role with its report, or
the role report must move); the report laws (`applyLaw`, `obsLaw`, `bootLaw`, `aeLaw`…`tnLaw`, the flight's
`replyStep`) carry the report protocol (`ant_register_sync`/`ant_claim`, the tokens, `repFits`, `r + 1 < 2^64`), which
needs the σ link (im) and se's laws; `flightCell`'s step is the delivering goroutine's to build.

**Not done, blocked by raft's contracts** (not by the tracer):
1. **The receive path** (`deliver`, `deliverOne`, `Tracer.Transport`): raft's `rpcP` hands the request `p ↦ rq` to
   raft whole, and raft's handlers never give it back, but `reportReply` reads it after raft's `Respond`. Fix
   (raft-side, proof-internal): requests read-only in `rpcP`/`aeRpcP`/`isRpcP` (`p ↦□ rq`; the handlers only read
   them; the kit's `rpctransport` decodes a fresh struct it can persist). `replyStep` already asks `p ↦□ rq`.
2. **The traced server's `NewRaft`**: `NewRaft` asks `fsmNotBatching fsm`, whose stage-4 conjunct (REPL4-1) is
   `ConfigurationStore = true` (`Raft__runFSM` rules out a configuration entry left unapplied); the traced FSM is no
   `ConfigurationStore` (`tfsm_types`, deliberate: W's). Fix (raft-side): `runFSM`'s proof covers a
   non-`ConfigurationStore` FSM (a configuration entry is then skipped), `fsmNotBatching` loses the conjunct.

### Helper rx (2026-11-30): raft's remaining hooks

Branch `hraft-antithesis-h2b-rx/2026-11-30`; all hraft targets built on the VM; `hraft_robust`'s and
`hraft_nocrash_robust`'s printed axioms unchanged; no axiom, premise or `sorry`. The shared definitions changed and
the client-facing statements: `/shared/tmp/i68h2/rx/SHARED.md`.
1. **Requests read-only**: `p ↦□ rq` in `aeRpcP`/`isRpcP`/`rpcP`/`hbRpcP` and the handlers', `checkRPCHeader`'s and
   `GetRPCHeader`'s specs (the handlers only read; their proofs split the persistent struct early); the kit's
   `RaftRPC.*` persist their fresh copy. The traced receive path (`replyStep`'s `p ↦□ rq`) is unblocked.
2. **`runFSM` without `ConfigurationStore`**: `fsmNotBatching` is `BatchingFSM`'s conjunct only. A skipped configuration
   entry leaves `lastIndex` below the batch's end: `lastF` (and `snapReqQ`, `cfgReqP`, `mainOwnAt_cfgReq`) use
   `batchLe rc m x := ∃ k, batchEnd rc m k ∗ ⌜x ≤ k⌝` (all `batchEnd` gave them was `x ≤ lastApplied`).
   `tracer.tfsm_fsmNotBatching`.
3. **The role off the main goroutine**: R6's addendum above (mirror, `roleLaw`, `State()`'s third form). tx's
   `syncLaw` (borrowing `roleW`) should be restated over the peek: the tracer's invariant holds the mirror's other half
   with `lastRole`, `roleLaw` keeps them in step, `syncRole` peeks under `roleMu`.
4. **`durLb`** and 5. **the follower's ack before the commit**: R4's addendum above.
5b. **sd's finding 2** (`lci < c` for the leader disjunct of `sim_replyAppendOk`): not provable from raft's contracts
   (`aeValid` bounds nothing below; the follower's log may extend past `prev + |ents|`). Raft guarantees it: the leader
   of `T` starts `nextIndex` past its last index, which holds the follower's earlier-term leader commit `c` (leader
   completeness), and on a failure at `p` sets `nextIndex := max(min(p, LastLog + 1), 1)`; a failure at `p ≤ c` is
   impossible (`c` durable and committed at the follower) and `LastLog ≥ c`, so every append of `T` has `prev ≥ c`
   (heartbeats: `lci = 0`). Proving it needs a replication invariant (`nextIndex − 1 ≥` the follower's leader commits
   of earlier terms, with `LastLog ≥ c` annotated on failure responses), est. 0.5-1k; until then the Report proof needs
   `c ≤ lci → c ≤ prev + |ents|` for that case.

### Helper ty (2026-11-30): the receive path, the store wrappers, `syncLaw` over the role peek

Branch `hraft-antithesis-h2b-ty/2026-11-30`. Proved (no axiom, no `sorry`; the antithesis `Link` regenerated and built
on the VM with `tracer/StoresIface`, `FsmIface`, `TransportIface`), in `tracer/`:
- **`syncLaw` restated over hook R6's mirror** (`TracerDefs.syncStep`, `TxDefs.syncLaw := □ syncStep tc True`): under
  `roleMu`, with `roleR old` in hand, raft's role is peeked at the read (`Raft.State()`'s third form: `∀ st, rc.hk.elect.role
  i st ={⊤ ∖ stateN}=∗ role i st ∗ roleStep1 tc old (roleNameV st) Q`) and reported as `roleStep` does. Any goroutine can make
  it; the deployment keeps the mirror's other half in `roleR` (next to `lastRole`) and `roleLaw` keeps them in step.
  `syncRole`'s spec takes `Q ∧ syncStep tc Q` (no `roleW`); `beforeSend`, `Attach`, `tracedFSM.Apply` re-proved.
- **The receive path** (`RxDefs.lean`, defs): per kind the caller's delivery law (`aeRxLaw`/`tnRxLaw`: the `rpc.recv`
  report; `rvRxLaw`/`pvRxLaw`: a step, no report), from raft's request facts and the wire's request annotation
  `(wa i).req m`, giving raft's `reqAnn hk i m` (R1, R5's flight token) and **the reply's obligation**
  (`aeReplyObl`/`rvReplyObl`/`pvReplyObl`/`tnReplyObl`: an error ends the flight, `flightR null`; a response, with the
  responder's facts and R5's `done`, is reported as `rpc.reply` with the commit index read (`cidxProv`), giving the wire's
  `(wa i).resp` and ending the flight). `aeFlightStep`/`rvFlightStep`/`pvFlightStep`/`tnFlightStep` build `flightCell`'s
  step from it. Specs/proofs: `tracedTransport.deliverOne` (an install refused at once with `errRefused`; otherwise the
  role, the report, the flight cell under `replyMu`, the request handed to raft on the traced consumer with
  `rpcP … (raftAnn hk i)`, then `flushReply` until no request is in flight), `deliver` (never returns: post `False`),
  `Tracer.Transport` (its consumer a new bag channel of `rpcP … raftAnn`, `deliver` forked with `wp_fork_rtok`).
- **The store wrappers** (`StoreDefs.lean`, defs: `isTStable`/`isTLogs`, the caller's write laws `stWriteLaw`/`logWriteLaw`:
  with raft's window for `op` in hand, the write's report (`Begin`), giving back the window, the armed token `Ar op`
  (`ant_arm`) and the step `Cl op ={⊤}=∗ R r` (`ant_disarm`); `ncau_mono`, `ncau_arm`). Specs/proofs: `beforeWrite`,
  `Tracer.Stable`/`Logs`, `tracedStable.{Get, GetUint64, Set, SetUint64}` (`SetUint64`'s `pre`: the boot's term rewrite),
  `tracedLogs.{FirstIndex, LastIndex, GetLog, StoreLogs, StoreLog}`, each write: `beforeWrite`, `Begin` with the law, the
  inner store's atomic update made from raft's with the armed token (`Cl` back), `End`. **`tst_isStableStoreH`**
  (`StoresIface.lean`): the traced stable store meets raft's `isStableStoreH` at any `Ar`/`Cl`. `entriesOf`'s spec takes
  the slice at any fraction (a store's `StoreLogs` lends it).

**Hypotheses left** (the caller's laws, persistent, for `Proto/` to supply): `syncLaw` (now dischargeable: the mirror),
`rxLaws` (the four delivery laws with their reply obligations: `ant_register_sync`/`ant_claim` for the reports, the
copy and flight tokens, the reply's `rpc.reply` from `done`), `stWriteLaw`/`logWriteLaw` (the write's report, `ant_arm`,
`ant_disarm`), and as before `repFits`/`r + 1 < 2^64` inside every `emitStep`.

**Not done: the traced log store's `DeleteRange`, hence `isLogStoreH` for `tracedLogs`** (done since: "Helper ls"). Two contract gaps, both of
raft's `isLogStoreH` (`iface/StoresH.lean`), not of the tracer:
1. `DeleteRange` reads the inner store (`FirstIndex()`, and `LastIndex()` to decide `FCommit`): both need a reader's
   thread token (`rtok tid`), and `LastIndex` an atomic read of the store's contents (`own A`), which raft's
   `DeleteRange` clause does not lend (it lends only `Wl op` and the delete's atomic update). Fix (raft-side, the
   approved hook class): the clause takes `rtok tid` (raft's callers hold one) and lends a read accessor of `own` for
   the call (raft builds its own `LastIndex` reads from `srvDurInv` the same way); or (Go, a behaviour change of the
   tracer, needs approval) the wrapper decides `FCommit` without reading the store.
2. An empty `StoreLogs`: the wrapper passes it through unreported, so raft's commit asks `Ar (.store first [])`, which
   the wrapper does not hold (`tracedLogs.StoreLogs.spec` takes it as `⌜es = []⌝ -∗ Ar …`). Raft never stores an empty
   batch (Go guards both call sites); fix: `⌜es ≠ []⌝` in `isLogStoreH`'s `StoreLogs` clause (raft's two call sites
   know it), or the deployment's `ar`/`cl` trivial on an empty store (`antAr`, `ant_imgLaw`'s identity step).
3. (minor) `StoreLog`'s clause asks only `first < 2^64`, `StoreLogs`' `first + 1 < 2^64`; the wrapper (Go: `StoreLog`
   calls `StoreLogs`) needs the latter (`tracedLogs.StoreLog.spec`); raft never calls `StoreLog`.

### Helper dl (2026-11-30): the tracer's caller laws from the report protocol: the generic step, the counter, the fit; what blocks the rest

Branch `hraft-antithesis-h2b-dl/2026-11-30`; `TracerLaws.lean` new (defs tier); `tracer/SinkDefs.lean` (`emitStep`),
`tracer/Sink__emit.lean`, `tracer/TxDefs.lean`/`RxDefs.lean` (`emitStep_true`/`_wand`) changed. VM-built with the
antithesis `Link`; no axiom, `sorry`, premise of a top-level statement or spec text change (only `emitStep`'s
definition: it hands its caller one more resource).

**Proved.**
- **The sink's counter (`r + 1 < 2^64`), by receipts.** `emitStep sc ev r Q` now takes, besides `R r`, the time receipt
  of the sink's numbering step (`⧗ 1`): `Sink.emit` takes it at `ev.Has | FNode` (`wp_go_step_receipt'`, the first
  pure Go step of `emit`). The deployment's report state keeps one receipt per report, **`antR ac i r := ∃ v, idleTok ac
  i r v ∗ ⧗ r`**, so `antR_tick`: `antR r ∗ ⧗ 1 ⊢ ⌜r + 1 < 2^64⌝ ∗ ∃ v, idleTok … ∗ ⧗ (r + 1)` under the deployment's
  `ReceiptBoundLe GF (2^62)` (already `Orch`'s and `OrchRun`'s). No spec's text changed.
- **The deployment's sink** `antSC ac k i` (collector node `k + 1`, `ac.ids[k] = i`, name `nameOf i`, generation 1,
  `R := antR ac i`), and **a report, generically**: `ant_emitStep` (registration with `ant_registerC`, premise `A` true
  of every related state) and `ant_emitStepS` (with `ant_register_syncC`, `A` at a lower bound `σ1`, `AStableT`): from the
  acceptance `∀ v, AccOkC … v (atNode (nameOf i) ev) (f v) toks nt A c.1`, `AStable(T)`, `ev.e ≠ boot`, `CpOk`, the
  tokens `tokSet toks`, the deposited ticket `cpTkO c.1` and `repFits`, they build `emitStep (antSC ac k i) ev r Q` for any
  `Q` the continuation reaches from the new `antR`, `tokSet nt` and `cpOut c`. `ant_ack`: a `stale` acknowledgment is
  impossible (generation 1), `taken` claims the answer (`ant_claimC`).
- **The fit, reduced to sizes**: `evBoundN ev` (1000 plus the event's strings, `logN` of its entries and its request's,
  `entN` of its entry: an entry is 40 plus its type and value) bounds `encEvent` (`encEvent_le`), and **`repFits_of`**:
  `evBoundN v.ev + 1024 ≤ 2^30 → repFits v` (frame and weight both).
- **The four `rpc.fail` laws** (`ant_failLaws`: `aeLaw`/`rvLaw`/`pvLaw`/`tnLaw`'s third parts, for a tracer whose `sc` is
  `antSC`), via `accOk_fail` (`simLaws.noStep`), over the reports' `repFits` (a hypothesis: below).

**Not dischargeable as the laws and raft's contracts stand** (each needs a change outside this module):
1. **`repFits` is false for some reports the laws quantify over.** The transport laws take any peer `id` (`∀ id j`,
   unrelated: raft's `isTransport` does not say `RequestVote(id, target, …)`'s `id` is the configuration's ID of `target`,
   so `nameV id`, in the report, is unbounded); `bootLaw` takes any stored candidate (`LastVoteCand`'s bytes); a report
   with entries (`log.store`, an append's `rpc.send`/`return`/`fail`/`recv`/`reply`) any number of commands of any size.
   Needed: (a) `id = j` (or `id ∈` the configuration's IDs) in the laws, from raft's transport contract (raft calls with
   `peer.ID`/`peer.Address` of the fixed configuration; in the deployment ID = address = the kit's server address, whose
   length `hraftnet.WellFormed` bounds); (b) the batch bound `|ents| ≤ MaxAppendEntries ≤ 64` exported in `aeReq` and in
   the log windows' `.store` (raft's code has it: `setNewLogs`, `leaderLoop`'s cut, `processLogs`), today only in the proofs'
   locals; (c) a bound on a command's data in every log, a `gprot` invariant over a client predicate on `Raft.Apply`'s data
   (the deployment's clients apply the kit's 8-byte ids; configuration entries report no value). The minimal argument is
   then `repFits_of`: `evBoundN ≤ 2^30 - 1024` from (a)-(c) and the deployment's name bound.
2. **Every other law needs the tracer's view tied to raft's state**, which `antR` (and the sink's lock) does not hold:
   the role laws (`syncLaw`, `obsLaw`: `accOk_roleOther` needs `Tok.ready`; `accOk_roleLeader` the view's `role =
   candidate`, `ann = none`, the leader log `= v.dur.log`, the vote and the grants' tokens); the store laws
   (`stWriteLaw`, `logWriteLaw`, `logDelLaw`: which `sim_stableSet*`/`sim_logStore*`/`sim_logDelete` applies, and its view
   premises `ann = none`, `role`, `dur.term`, `vterm`, `vcand`, from raft's window `winRes`'s `s` against `v.dur`: the σ
   link's `ImgD` holds `v.dur` against the image, not against `s`); the send/return laws (`Tok.leader`, `Tok.recd`, the
   vote fact's token: minted by earlier reports, so the report state must keep them, per term); the receive and reply laws
   (the flight `v.flight`, R5's `done`, the copy ticket); `applyLaw` (`v.applied`, the commit's `CommitWhy`, sd's finding 2
   `lci < c`, helper rb's route B, not merged here). The design this needs: `antR` (or `roleR`, the tracer's `flightR`)
   holding a ghost **coupling of the view with raft's per-server state** — `v.role` with the R6 mirror and `lastRole`;
   `v.dur` with raft's stores (the `winRes` state `s` equal to the stores' contents, `stVq`/`srvVPq`, against `ImgD`);
   `v.ann = none` while idle; `v.flight` with R5's flight token; `v.applied` with the FSM's position — and the tokens
   minted so far (`Tok.ready` after the boot, `Tok.leader`/`Tok.vote` per term won/voted, `Tok.recd` per send). Each law
   is then `ant_emitStep(S)` with that law's `accOk_*`.
3. **`bootLaw`**: the registration lemmas exclude `boot` (`ev.e ≠ boot`: `tok_stable`/`cp_step` hold of non-boot steps);
   a boot report needs its own path (`sim_boot`, the node not ready, `tnIn = false`), not built.
4. **`rxLaws`' reply obligations and the copy ticket**: as 2 (the flight), with `cpAnn` in the deployment's `wa`
   (helper ls's route); not built.

### Helper tv (2026-11-30): the tracer's per-node invariant (the client's half); what raft must export for the rest

Branch `hraft-antithesis-h2b-tv/2026-11-30`. New `antithesis/TracerInv.lean` (listed linking in `etc/tier-linking.txt`:
it imports `Proto.Link`, linking by its name, as `Start`); `Proto/Link.lean`'s arm slot changed (below). VM-built:
`Start`, `TracerInv`, the antithesis `Link`. No axiom, `sorry`, premise of a top-level statement or spec text change.

**The invariant (the deployment's report state, refining dl's `antR`).** `antRV ac γa γr i r := ∃ v, idleTok ac i r v ∗
⧗ r ∗ armH γa i none ∗ roleG γr i v.role ∗ ⌜v.ann = none⌝ ∗ tokSet ac.γ (viewToks i v)`; the sink `antSCV` (`antSC` over
it). What the tracer keeps true of its view by itself: no write announced between reports (a write's report hands the
state back only from the made token: `antCl` → `ant_disarm`, the view `madeOf`); its arm slot empty; **the role last
reported is the view's** (`roleG`: a ghost variable split between the report state and `roleMu`'s invariant,
`antRoleR γr i := roleG γr i` is `TracerCtx.roleR`); **the tokens its view entitles** (`viewToks`: as leader its
leadership of its term, `Tok.leader`; having voted in its term its vote, `Tok.vote`; minted by `accOk_roleLeader` and
`accOk_stableSetVoteTerm`). The node's readiness (`Tok.ready`) is not in the state: every non-boot law is made by the
server program after `t.Boot` (Go: `Boot` precedes `t.FSM/Logs/Stable/Transport`, `NewRaft` and `Attach`), so the laws'
lemmas take `tokF ready` as a premise. The role mirror (`hk.elect.role`): `antMirror LF i st := ⌜st ≤ 2⌝ ∗ □(⌜st =
Leader⌝ -∗ LF i)`, `LF` what the deployment keeps of `obsArg`'s leader case.

**Proved** (`TracerInv.lean`):
- `antV_report`: a report over `antRV`, generically: the caller's acceptance `RepAcc` (from the view's facts and its
  resources, the report's `AccOkC`, tokens, tickets, a lower bound of raft's state with the protocol premise, and what it
  keeps), registered on a synced state, claimed; `antV_reportKeep` (the report state back).
- `antV_write`: **a write's report in the store laws' shape** (`stWriteLaw`/`logWriteLaw`/`logDelLaw`: the window back,
  `antAr`, and `antCl ={⊤}=∗ antRV`): register, arm, disarm. **This needed a fix of the arm slot** (`Proto/Link.lean`):
  `antCl` is existential in the armed `(w, r, v)` and the tracer had deposited its whole `idleTok`, so at the disarm it
  could not tell that the slot and view given back were its own (the report state's counter, role and tokens are about
  them). Now `armDep` holds a quarter of the slot (`slotQ`; the tracer keeps the other) and the report's registration
  record (`armRec`, `regF` of `(r, v)`); `ant_arm`/`ant_disarm` restated, `ant_imgLaw` re-proved.
- `antV_roleOther`: a follower or candidate role report (`roleStep1`'s report branch) at any view (`sim_roleOther`,
  `Tok.ready`), both halves of `roleG` moved.
- `ant_roleLaw`: **the deployment's `roleLaw`** (`NewRaft`'s premise) for `antMirror`, given `obsArg`'s leader case ⊢ `LF`.
- `ant_syncLaw`: **`syncLaw` for the deployment** (`antSCV`, `antRoleR`, `antMirror`), its follower/candidate cases proved,
  its leader case by the hypothesis `LeadAcc` (below), over `repFits` of the role reports (as dl's fail laws).

**What the rest needs: raft's state at the report point, which raft does not export.** Each remaining law is a
`RepAcc` (or `antV_write`'s) of its `accOk_*`; their premises are facts about the view `v` against raft's own state at
the report, and the client sees raft's state only through the image (in `antInv`, at the commit: `ImgD`), the role
mirror (at `setState`, with `obsArg`) and the hooks' tokens. Law by law:
1. **Store writes** (`stWriteLaw`, `logWriteLaw`, `logDelLaw`): the acceptances need `v.dur` against the window's state
   `s` (adopt: `v.dur.term < t` from `s.term < t`; vote: `v.dur.vterm ≠ v.dur.term`, `upToDate li lt v.dur.log` from
   `pendPre`'s on `s`; leader append: `first = |v.dur.log| + 1` from `pendLogOk`'s `|s.log| + 1`; follower append/truncate:
   `s.log` vs `v.dur.log`) and `v.role` against the window's `roleW` (adopt: follower; elect: candidate; leader append:
   leader). `v.dur` is the stores' contents (`ImgD` against the image), `s` raft's in-memory state; their agreement
   (`durBody`'s `logOk`/`termDurOk`/`voteMatches`) is inside `srvDurInv`, which the window does not carry. `v.role` is the
   role reported, `roleW` raft's quarter of its role; their agreement would need the mirror (the wrapper syncs the role
   just before its report, under `roleMu`), but the mirror and `roleW` agree only inside raft's `state` cell invariant.
   **Needed (raft, hook class):** the window lends the image facts of `s` (e.g. `winRes` carries `⌜s.term = m.ub ∧ s.vterm
   = m.vterm ∧ s.log = m.log ∧ …⌝` for the image `m` the client's quarter holds, or a peek of `imgQ` at the window), and
   `winRole`'s `roleW rc st` comes with the mirror's agreement (`roleW rc st ∗ hk.elect.role i st'` ⊢ `st = st'`, e.g. raft
   lends the window a fraction of the mirror, or `Raft.State()`'s third form also takes `roleW`).
2. **The leader report** (`LeadAcc`, `syncLaw`'s and `obsLaw`'s leader case): `sim_roleLeader` needs `v.role =
   candidate`, `v.dur.term = T`, the own vote at `T` (`viewToks`' vote token needs `v.dur.vterm = T`, `vcand = i`) and
   `σ.llog T = v.dur.log`; `obsArg` gives only `leaderIs γ T i ∗ voteQuorum` (enough for the grants: `voteAnn`'s `respTok`
   are the grant tokens, and `isQuorumOf` over the fixed configuration the size). **That the candidate role was reported
   before the leader's cannot be shown by the client**: `roleLaw` sees `setState` without the observer having reported
   the previous change, and raft changes roles before `Attach` registers the observer (follower → candidate is unobserved
   then). Go guarantees it otherwise: every candidacy's `CurrentTerm` write (`electSelf`) and its `RequestVote` sends sync
   the role (`beforeWrite`/`beforeSend` → `syncRole`) while raft is a candidate, and no `setState` comes between that
   write and `setState(Leader)`. **Needed:** raft's `obsArg` at `Leader` (or `roleLaw`'s) carries the election's state
   (`T` the stored term, the own vote at `T`, the log = `llog T`: the image facts at `ImgEv.lead`, which raft already
   steps), and the elect write's window (1.) the mirror at candidate, so that the client records "candidate reported in
   `T`" at that report and finds it at the leader's (a client ghost in the mirror, keyed by the term).
3. **`obsLaw`**: besides 2., `obsLaw` quantifies over every `st`; for `Shutdown` (3) the role `shutdown` is reported,
   which no `sim_*` law accepts. **Needed:** `obsArg`'s non-leader case restricted to Follower/Candidate in H2 (no
   shutdown), or `obsLaw` over `st ≤ 2`.
4. **Sends and returns** (`aeLaw`, `rvLaw`, `pvLaw`, `tnLaw`'s first two parts): dl's 1(a) (`nameV id` against `nameOf j`),
   and the leader token at the request's term (`viewToks` holds it at `v.dur.term`; the request's `T` against it is 1.'s
   coupling at the replicator, off the main goroutine: raft's `aeReq` carries `leaderIs γ T i` only).
5. **Receive and reply** (`rxLaws`): the reply obligations need the role (TimeoutNow: `tnIn → candidate`, raft's
   `setState(Candidate)` before `Respond`) and the term (`rt ≤ v.dur.term`): R5's `done` is made by `respLaw` with
   `▷ ownL A ∗ ▷ ownS B` (the stores, not the image) and `respFresh` — the stores' contents could be tied to the view if
   the deployment's `own` carried a client ghost half (the wrapper updates it at the commit from the armed token's side),
   a design not built.
6. **`applyLaw`**: `accOk_fsmApply` needs `v.applied` (the FSM's position, `fsmOwn k0`: the deployment's `fsmOwn` can carry
   a ghost half tied to `v.applied`, as `roleG`; not built) and sd's finding 2 (`lci < c`, still `accOk_replyAppendOk`'s
   premise: helper rb's branch adds nothing past `a4879bd573`, not merged).
7. **`bootLaw`**: `pendDep` and `tok_stable.law` exclude `boot`; a first boot (node not ready) is a restart of no facts,
   so `tok_stable` holds of it, but the invariant's `pendDep` needs the exclusion relaxed to "`boot` of a node not in
   `ready`" and `node_take` re-proved; `bootLaw`'s `ownL A ∗ ownS B` must also pin `A`, `B` to the view (`bootV`), the same
   own-ghost as 5.

So the remaining laws are blocked on raft-side exports (1., 2., 3.) and on two client designs (the stores' own-ghost,
5./7.; the FSM position ghost, 6.); dl's `repFits` inputs stand. Each export is in the approved hook class (proof-internal,
kits trivial: `True` hooks), but 1. and 2. change `winRes`/`obsArg`, every write window's construction (~7 window laws and
`runCandidate`), est. 0.8-1.5k lines raft-side; **the lead's decision**.

### Helper rw (2026-11-30): raft's exports for the tracer's view, what is client-side, what remains

Branch `hraft-antithesis-h2b-rw/2026-11-30` (shared-definition changes: `/shared/tmp/i68h2/rw/SHARED.md`). No axiom,
premise of a top-level statement, spec text change or `sorry`; the kits are untouched.

**Done.**
1. **No `Shutdown` observed** (tv's item 3; raft side): `obsArg`'s non-leader clause says the observed `RaftState` is
   `Follower` or `Candidate` (every producer is raft's `setState(Follower|Candidate)`; `stateCell` stores only roles;
   no program calls `Shutdown`). `core/ObsHelpers.obsArg_role`: an observation is of a role. Client:
   **`ant_obsLaw`** (`TracerInv.lean`): `obsLaw` for the deployment (`antSCV`, `antRoleR`), follower/candidate
   reports proved (`antV_roleOther`), the leader report by `LeadAcc` (a hypothesis, as in `ant_syncLaw`), the
   observation's argument and raft's role quarter kept (`repAcc_frame`).
2. **The window's state against the view, without a raft export** (tv's item 1, its state half): the deployment
   keeps raft's crash token (`srvCrashTok rc`, `raft_arm`'s: nothing crashes) in an invariant `inv antCrN (srvCrashTok
   rc)`, so it opens raft's crash state itself (`srvDurInvRaw`: the crashed disjunct holds the token) and reads the
   halves a window's quarters agree with. **`ant_winView`**: from a window's quarters (`srvVPq rc s tp dp`, `stVq rc D
   g`: both in `winRes`; the vote-candidate window has `srvVq` = `srvVPq … none none`) and the tracer's view half
   `viewH v` (idle), `v.dur.log = s.log`, `v.dur.vterm = s.vterm`, `v.dur.term = curTermD D`, `v.dur.vcand = candD D`,
   `termDurOk D s tp` (so, with no term step pending, `v.dur.term = s.term`) and `voteMatches D s`
   (`ant_durPeek`: the same against the client's image quarter; `durBody_peek`). This gives every store law its view
   premises from the window's `pendPre`/`winPure` (adopt `v.dur.term < t` from `s.term < t`; vote `v.dur.vterm ≠
   v.dur.term` and `upToDate li lt v.dur.log`; candidate stored `v.dur.vcand = c`; leader append `first = |v.dur.log|
   + 1`; follower append/truncate `prevMatch`/`matchedUpTo` on `v.dur.log`). **For helper sv**: the server program
   allocates `inv antCrN (srvCrashTok rc)` after `raft_arm` and passes `srvDurInvRaw γ rc i` to the laws.

**Not done, and why** (each is the lead's decision: a raft-side refactor in the approved hook class, or a client design).
3. **The window's role against the role reported** (tv's item 1, its role half). The store laws need `v.role` (the
   role last reported) to be the window's `roleW rc st`. Go guarantees it: the wrapper's `beforeWrite` syncs the role
   after raft made the window, and raft cannot change its role while a window holds its quarter. A proof needs (a)
   to compare `roleW` with the mirror (raft's `stateCell` holds both: export `∃ r, stateCell r rc i` in `winRole`, or
   `Raft.State()`'s third form hands the agreement), and (b) to know that no role change came between the wrapper's
   sync and its report, i.e. an exclusive client resource that raft's `roleLaw` needs and that the window carries
   (`ElectHooks.roleM i st`: the client's piece travelling with the main goroutine's role half, lent in `winRole` and
   `obsRole`, `roleLaw` taking and giving it back; or `roleLaw` handing the client raft's whole role ghost, with the
   wrapper depositing the window's quarter in `antInv` from its sync to its report). Client side then: a sync record
   in `antInv` (the role reported at the mirror's epoch; `roleG` split three ways). Estimate: raft 0.6-1k (the main
   goroutine's role half is threaded through ~20 files), tracer/client 0.4-0.6k. Not started.
4. **The leader report** (`LeadAcc`, tv's item 2). `sim_roleLeader` needs, of the view at the report, `role =
   candidate`, the term `T` of the election, the own vote at `T` and `σ.llog T = v.dur.log`. Raft's state at
   `setState(Leader)` has them (`s.term = T`, `candIs γ i T |s.log| …`, `becomeLeader` sets `llog T := s.log`), and the
   client can read raft's current crash state (2.), but the image's `led` and raft's crash state say nothing of the
   role, and between the election and the report the view may move only by the leader's appends, which a client
   must exclude by the role protocol of 3. So `LeadAcc` waits for 3.; what raft should export then: at `ImgEv.lead`,
   `m.vterm = m.ub ∧ m.sc = i ∧ (m.ub, m.log) ∈ m'.led` (the image's step promises the election's durable state; raft
   has it in `becomeLeader_upd_R`, `X.s` and `termDurOk`), so the client's image law records it while the role
   mirror moves to `Leader`.
5. **Terms and indices below `2^63`** (new; every value-carrying report). The tracer reports `int(v)` of a `uint64`
   (`evStableSetUV`'s `sint.Z v`, `evLogStoreV`'s `first`, `evApplyV`'s index and commit), the `sim_*` laws use the
   `Nat`s: a report is the law's event only when the term or index is below `2^63`. Nothing bounds them today.
   Raft-side export (hook class): `gprot`'s term and log steps consume receipts (`electTerm`'s `receipt 1`,
   `pendHyps .app`'s `receipt |es|`), so under `ReceiptBoundLe GF (2^62)` gprot can keep `σ.term j < 2^62` and
   `|σ.log j| < 2^62`, exported through `ImgOk` or `psLb`. Est. 0.2-0.4k.
6. tv's items 4-7 (sends' leader token at the request's term, the reply obligations, `applyLaw`'s FSM position,
   `bootLaw`): client-side as tv wrote them; item 4's coupling at the replicator is 3.'s role protocol plus the term
   (2. reads raft's term only at a window, not at a replicator's send: `aeReq` carries `leaderIs γ T i`, and
   `viewToks` holds `Tok.leader` at `v.dur.term`, so the send law needs `T = v.dur.term` or the token per led term:
   minting `Tok.leader` at every led term is client-side, `viewToks` over the image's `led`).

### Helper rf (2026-11-30): `repFits`' inputs, and the fail and role reports' fit

Branch `hraft-antithesis-h2b-rf/2026-11-30`. dl's three inputs and the stored candidate, approved by the coordinator
(proof-internal raft; kits trivial); shared-definition changes listed in `/shared/tmp/i68h2/rf/SHARED.md`, the
packet entries (Today/With/Why/Risk) in `/shared/tmp/i68h2/rf/PACKET.md`. No axiom, `sorry`, premise of a top-level
statement or `TopLevel*` text change.

1. **The peer is a server** (raft's transport contract, `iface/Net.lean`): `isTransport`'s `AppendEntries`,
   `RequestVote`, `RequestPreVote`, `TimeoutNow` are at `(j, j)` (no `∀ id`): raft calls them with a configuration
   server's `ID = Address` (`srvsOkIn`), and `leadershipTransfer` (whose spec lost its `id`) at `(j, j)`. The kit's
   `isTransport` instantiates `id := j`; the tracer's four wrapper specs are at `(j, j)` with `isSrv tc.γ j`, and
   `aeLaw`/`rvLaw`/`pvLaw`/`tnLaw` quantify over the server `j` (`isSrv tc.γ j -∗`, `nameV j`); the AE fail law
   also takes the request's `aeReq` (for its entries).
2. **The batch bound**: `gprot.aeValid` (so `aeReq`, and the follower's store window, whose `pendHyps` is
   `aeValid`) carries `|ents| ≤ 64` (`setNewLogs`' post: its loop cuts at `MaxAppendEntries ≤ 64`); a leader's
   store window carries `|es| ≤ 65` (`winPure`'s `.app`: Go's group commit takes `MaxAppendEntries` more futures
   after the first, so a batch is `MaxAppendEntries + 1`; `dispatchLogs` takes `|fs| ≤ 65`, `leaderLoop` proves it).
3. **The command data** (the coordinator's "client predicate on `Raft.Apply`'s commands", realized in the operation
   token instead of a new `Raft.Apply` premise): `GNames.cp` (a pure parameter of the run, `alloc_names`' `cp`,
   default `True`); `opTok γ d n` carries `⌜γ.cp d⌝` (`opTok_new` takes it); gprot's `OpsG` keeps `OpsCp` (every
   token in the invariant satisfies `cp`), so `llogIdx_cp`: every command of every leader log does. The kit: `HK.cpLe
   : ∀ n d, |d| ≤ 1000 → (γs n).cp d` (`True` for its protocols), `kit_register` takes `γ.cp d`, `apply_dep` the
   datum's `|d| ≤ 1000` from `Sys.try`'s premise (Go's `command(c, seq, x)`: a byte, `opID`'s 8, a put's 8). The
   deployment allocates with `antCp` (`|d| ≤ 1000`, `Proto/Defs.lean`; `antPre_start`'s `⌜γg.cp = antCp⌝`).
   `Raft.Apply`'s, `ApplyLog`'s and `API.Apply`'s spec texts are unchanged (no API parameter needed).
4. **The stored candidate**: `gprot.candIs_srv` (a candidate is a server; `stWin`'s `LastVoteCand` write carries
   the candidate's `candIs`), beside `srvOwn_vcand`.
5. **The fit** (`TracerLaws.lean`): `AntSizes ac` (servers' and nodes' IDs ≤ 64 bytes, `γg.cp d → |d| ≤ 1000`;
   `antSizes_of` from `sidsUpTo`, `ids = srvs`, `cp = antCp`), size lemmas (`typeNameV_len`, `nameV_len`,
   `entN_entOf`, `logN_entsOf`, `evBoundN_rpc`, `repFits_name`), `repFits_fail`, `repFits_role`, `isSrv_len`,
   `aeReq_len`, `logWin_store_fit` (a `StoreLogs` window's batch: ≤ 65 entries, commands within `cp`), `emitStep_pre`.
   **`ant_failLaws` no longer takes `repFits`** (it takes `AntSizes`, `tc.γ = ac.γg` and `gprot.Inv ac.γg`), nor
   **tv's `ant_syncLaw`** (`AntSizes`). The other laws' fit follows the same way once they are discharged: a send or
   return as the fail (`repFits_fail`'s pattern), a `log.store` from `logWin_store_fit`, a receive from the wire's
   `aeReq` (its `snd`: the deployment's `wa` must say the sender is a server, open), a `LastVoteCand` set from
   `candIs_srv`.

### Helper rp (2026-11-30): the role protocol (a write's role pinned from its sync to its report), terms below `2^62`

Branch `hraft-antithesis-h2b-rp/2026-11-30` (shared changes: `/shared/tmp/i68h2/rp/SHARED.md`). No axiom, premise of
a top-level statement, statement-text change or `sorry`; kits re-instantiate trivially (hraftnet: one pattern).

**Design (differs from rw's sketch: no client token threaded through raft's main goroutine).** A write's window
already carries a quarter of raft's role ghost (`roleW rc st`), which pins raft's role while it is held (raft changes
its role only with the whole ghost). So the writer's sync **deposits that quarter** in a client invariant, and its
report withdraws it; the only raft change is that the sync's peek can compare the role it reads with the quarter:
- **raft** (`Raft.State()`'s and `raftState.getState`'s third form): the peek is also lent the `state` cell's half of
  `rc.dur.role` at the value read (proof: three lines). `NewRaft` returns a non-nil `*Raft` (`⌜r ≠ null⌝`, from the
  allocation's points-to before `iStructNamed`), so that the tracer's `syncRole` after `Attach` cannot skip its sync.
- **tracer**: `attDone` (the `attached` channel closed, `.Done`: `await` returns it), `raftOrNil`'s `dn` (with
  `attDone` never nil, and never nil when not null), `syncRole`'s `dn` (`syncArg`: once attached, `syncStep tc Q`
  alone), `beforeWrite(pre)` takes the caller's `syncArgPre tc pre Q` and returns `Q` (was: `syncLaw`, `True`);
  `attP` and `Attach` carry `r ≠ null`; `syncStep`'s peek is lent the cell's half. The store laws restated
  (`stWriteLaw`/`logWriteLaw`/`logDelLaw`): with the window, first the sync's step (`syncArgPre tc pre P`), then
  from `P` the report (`tracedStable.{Set,SetUint64}`, `tracedLogs.{StoreLogs,DeleteRange}` re-proved).
- **client** (`TracerInv.lean`): the role reported (`γr i`) is split ½ (`antRV`'s `roleG`), ¼ (`roleMu`'s, `antRoleR`
  = `roleQ ∗` its half of a sync record `(opn, pin)`), ¼ in the **role invariant** `roleSI γr γo γd rc i` (deposits
  `M`: raft's quarters, all at `pin`, open, the role reported `pin`'s). `roleSI_peek` (a sync's read closes the record
  if nothing is deposited, else learns `pin` = the role read), `roleSI_set` (a report keeps the invariant: the
  reporter shows a deposit's role is its role, `hK`: a sync from its record, an observer from its own quarter),
  `roleSI_deposit`, `roleSI_withdraw` (**at the write's report, with `antRV`'s half: `v.role = roleNameV st` for the
  window's `st`**), `roleSI_alloc` (the deployment allocates one per server: `lastRole`'s initial `follower`).
  `antV_roleOther` restated over it; `ant_syncGen` (a sync, generically: the caller's `Pre` read against the role,
  its finish), `ant_syncLaw` (nothing to finish), **`ant_syncDep`** (a writer's sync: the window's quarter deposited;
  `pre`: maybe no sync), `ant_obsLaw` (the observer's own quarter as `K`). Why no stale report breaks a deposit: a
  sync's report follows its read under `roleMu`; a deposit needs `roleMu`'s half of the record (`roleSI_deposit`
  updates it), so none is made between a read and its report, and the read closed the record if none was open.
- **Terms and indices below `2^62`**: `ant_durPeek`/`ant_winView` now also give `s.term < 2^62 ∧ |s.log| < 2^62` for a
  window's state `s` (gprot's `srvOwn_facts`, from receipts under `ReceiptBoundLe GF (2^62)`), so the reports'
  `int(v)` of an election's term (`s.term + 1`), a vote term, a leader's or a follower's first index (`≤ |s.log| + 1`)
  are below `2^63`; commit indices: gprot's `durLb_lt`.

**Not done.**
1. **The role facts per write kind** (adopt: follower, as `winRole` has; elect: candidate; leader append: leader;
   follower append/truncate: not leader): with the deposit, `v.role = roleNameV st` for the window's `st`; raft's
   `winRole` must also say `st` per kind (`winRes_make`'s `hrole` → a `winRoleOk s p st`, proved at `setCurrentTerm`'s
   `.elect` call (runCandidate after `setState(Candidate)`), `dispatchLogs`/`appendConfigurationEntry` (`mainOwnAt …
   stLeader`), `appendEntries`' `.fstore`/`.trunc` (after its step-down check)). ~0.1-0.3k, raft-side, hook class. Then
   each store law is `ant_syncDep` + `roleSI_withdraw` inside `antV_write`'s acceptance with its `accOk_*`.
2. **`LeadAcc`** (restated over the protocol; still a hypothesis of `ant_syncLaw`/`ant_obsLaw`): `sim_roleLeader` needs
   the role reported `candidate` at the first `leader` report. With the protocol, the vote/elect write of the term
   reported `candidate` with the deposit, and nothing changes the role reported until the next role change; but the
   client cannot tell that raft made no role change between that write and `setState(Leader)` (a candidacy that
   stepped down and came back at the same term without a write is excluded only by raft's code: `runCandidate` always
   `electSelf`s first). Raft must say it, e.g. `obsArg`/`roleLaw` at `Leader` given a token of the current candidacy's
   election write (threaded `electSelf` → `runCandidate` → `setState(Leader)`, the client's evidence produced at that
   write's commit), or a role-change epoch in raft's role ghost (`(st, n)`, `roleW` at an epoch, the elect window's
   epoch recorded in `winElect`, `obsArg` at `Leader` saying the epoch has not moved since). Est. 0.3-0.6k raft-side.
   With it, the image's lead step (`m.vterm = m.ub ∧ m.sc = i`, `(m.ub, m.log) ∈ led`, rw's item 4) gives the rest.
3. **An adopted term's bound** (`.term (.set t)`, `t` from a message): `termOk γ t` → `t < 2^62` needs a gprot law over
   `termLb`/`candIs`/`leaderIs` against `maxT` (not written).
4. The deployment's start must allocate `roleSI` per server (`roleSI_alloc` from `roleMu`'s former half split in two)
   and give the tracer `antRoleR γr γo i`; `srvLaws`' store laws are now the restated ones.

### Helper rl (2026-11-30): the role per write kind, the adopted term's bound; `LeadAcc` sized, not proved

Branch `hraft-antithesis-h2b-rl/2026-11-30` (on rp's `13ae622e83`; shared changes: `/shared/tmp/i68h2/rl/SHARED.md`).
No axiom, premise of a top-level statement, statement-text change or `sorry`; no kit changes.

- **Raft, the role a write is made in** (rp's item 1): `winRoleOk s p st` (`core/Defs.lean`): an adoption
  (`.term (.set t)` past `s.term`) as `Follower`, an election (`.term .elect`) as `Candidate`, a leader's append
  (`.app`, `.cfg`) as `Leader`, a follower's append/truncation (`.fstore`, `.trunc`) not as `Leader`; `winRole` carries
  it (was: the adoption case only). `winRes_make` takes it; the windows `storeLogs_{app,cfg}_win` take `st = stLeader`
  (`dispatchLogs`, `appendConfigurationEntry`: `rfl`), `storeLogs_fstore_win(_k)`/`deleteRange_trunc_win` take
  `st ≠ stLeader` (`appendEntries`: `ae_notLeader`, from the step-down case `Hcase` and the not-own-request fact; a
  transfer candidate's append is as `Candidate`), `setUint64_term_win`'s and `Raft.setCurrentTerm.spec`'s election
  disjunct `st = stCandidate` (`electSelf`: `rfl`, its role is `Candidate`).
- **Client, the write's role reported** (`TracerInv.lean`): `roleOkV s p r` (the Sim laws' role premises per kind),
  `roleOkV_of`, `winRes_role` (a non-discard window = its role quarter at a `winRoleOk` role + the rest),
  **`ant_syncWin`** (the writer's sync over a window: `ant_syncDep` on its quarter; `∃ st, ⌜winRoleOk⌝ ∗ syncArgPre …`)
  and **`ant_winWithdraw`** (at the report: `roleSI_withdraw`, the window whole again, `⌜roleOkV s p a⌝` for the role
  reported `a`). So each store law's acceptance gets its role premise (`accOk_stableSetAdopt`'s `follower`,
  `accOk_stableSetElect`'s `candidate`, `accOk_logStoreLeader`'s `leader`, the follower's `≠ leader`) from the window;
  the laws themselves (`stWriteLaw`/`logWriteLaw`/`logDelLaw`) still need their other premises (the view against the
  window, `ant_winView`; the tokens) and the non-`winRes` disjuncts of `stWin`/`logWin` (the vote-candidate write, the
  same-value rewrite, the compaction delete).
- **gprot `termOk_lt`** (rp's item 3): `Inv γ ∗ termOk γ t ⊢ |={E}=> ⌜t < 2^62⌝` (`H_termOk`: `t ≤ maxT`, receipts).
- **`LeadAcc` (rp's item 2): not done, sized.** `sim_roleLeader` needs, at the first `leader` report, the view a
  reported candidate's with `v.dur = (T, vterm T, vcand i, L)`, `σ.leader T = i`, `σ.llog T = L`. The client can read
  raft's durable state at any time through the crash token (`ant_durPeek` without a window: the view's stores are
  `X.s`'s/`X.D`'s), so what is missing is raft's: **while its role is `Leader` and it has made no write since,
  `X.s.term = T`, `X.s.vterm = T`, `candD X.D = i`, `llog T = X.s.log`** (with `leaderIs T i`), and that the role
  reported is `candidate` then. Neither of the two sketched routes is small: (a) a role epoch in raft's role ghost
  (`rc.dur.role` at `(st, n)`; every `setState`, `roleW`, `winRole`, `State()`'s peek, `mainOwnAt`, the observers
  change type: ~40 raft files) plus, raft-side, that no write happens at the election's epoch after its vote write
  (false as stated: a TimeoutNow candidate appends at its term as `Candidate`, excluded only by election safety at
  `setState(Leader)`, so `runCandidate`'s loop must carry "no write since the election, or `leaderIs T ℓ`, `ℓ ≠ i`");
  (b) a client token from the vote write's commit (`cl`), carried by raft to `setState(Leader)` and handed to the
  mirror, with every role change and every write at the same role handing it back (the windows and `roleLaw` take an
  optional token). Estimate 1-1.5k lines raft-side + 0.3k client: over this helper's bound; **lead's decision**
  (a third, cheaper option: make `srvDurInv`'s crash body keep, at role `Leader`, `leaderIs X.s.term i ∗
  X.s.vterm = X.s.term ∗ candD X.D = i ∗ llog X.s.term = X.s.log until the first append` — raft's main goroutine
  already knows all four at `setState(Leader)`; the client still needs the role reported `candidate`, which the
  election's vote write's deposit gives only with a client record of "no view change since", i.e. one of (a)/(b)).
- **Round 2 (lw merged, `d07ddf567a`): `RvRetH` discharged, field `rvRet` dropped from `AntOpenAt`.** Raft's transport
  contract (`isTransport`, `iface/Net.lean`) gives `RequestVote` the sender's premise `⌜rvOwn i c T li lt⌝` (`c = i`,
  term and last entry below `2^63`; `electSelf` proves it from `srvOwn_facts` and the new gprot law `candIs_lt`:
  `T < 2^62 ∧ lt < T`); the kit's transport ignores it (one intro pattern), the traced transport's spec takes it and
  hands it to `rvLaw`'s send and return clauses. `RvRetH`/`RvSendH` take it as a premise; `antRvRetH : gprot.Inv ⊢
  RvRetH` (`rvResp`'s `termOk` and `termOk_lt`); `ant_rvLaw` no longer takes `RvRetH`. `rvResp` already carried
  `termOk` of the answer's term.
- **Left in `AntOpenAt` after rl**: `lead` (`LeadAcc`), `rvSend` (its `c = i` and bounds now from `rvOwn`; its two
  tokens, the election's vote fact and term token, must be carried by raft from the election's `CurrentTerm` commit
  to `askPeer`), `pvSend` (needs raft's `pvd = false` at `preElectSelf` tied to the checker's flag: the transport
  contract has no `rc`), `tnSend` (its leadership token is `LeadAcc`'s record), and the others' (`ae`, `rx`, `apply`,
  `boot`, the store laws).
- **`LeadAcc`, the lead's go-ahead (route (b) preferred): stopped, over the budget, with what a second look found.**
  The pieces that are cheap: the client can read raft's durable state at the report (crash token, as `ant_durPeek`,
  if the leader report's acceptance is also lent the node's `viewH`: a variant of `antV_reportKeep`, ~60 lines);
  gprot's `ICurrent` gives `log = llog T` once `term = T` and `leader T = i`; `IVotes` gives the vote once raft adds
  `voteIs γ i T i` to `obsArg`'s leader case. The two pieces that are not: (1) raft must say that while its role is
  `Leader` its term is the led term with no term step pending (`X.s.term = T`, `tp = none`): neither `obsArg`
  (persistent, at the `setState`'s state `s`, which the client cannot tie to `X.s` later) nor the role mirror (keyed
  on the role only) can carry it without lending the main goroutine's view quarters through `roleLaw` or adding a
  role-conditioned conjunct to the crash body; (2) the client must know the role reported is `candidate` at the
  first leader report, which needs a client protocol over role changes (the observer of `setState(Candidate)`
  reports before the next `setState`, except before `Attach`, when no observer is registered) that rp's deposit
  protocol does not give. The write token of route (b) answers neither directly (it would ride the vote write's `cl`
  to `setState(Leader)`, but the view can still change after that write: the transfer candidate's append at `T`,
  which election safety excludes only at `setState(Leader)`, and role reports). Estimate, all pieces: 2-2.5k lines,
  raft-side ~1k (mainOwnAt and the leader loop's invariants), client ~1-1.5k; over the 1.8k budget.
### Helper sr (2026-11-30): the outgoing calls' laws (vote, pre-vote, TimeoutNow), the deployment's wire; what blocks the rest

Branch `hraft-antithesis-h2b-sr/2026-11-30`. New `antithesis/TracerTx.lean` (linking, listed in `etc/tier-linking.txt`:
it imports `TracerInv`). No axiom, `sorry`, premise of a top-level statement, spec text or raft change.

**Proved** (`TracerTx.lean`):
- **The deployment's wire** `antWa γ j` (for `LawCh.wa`): a request carries an append's copy ticket (`cpAnn`) and its
  sender's term token, a vote request its sender's term token and vote fact, a TimeoutNow its fact, a pre-vote nothing
  (what raft's `reqAnn` needs at the delivery, besides the deployment's `req`/`flight`); a response carries raft's
  response annotation over the tracer's hooks (`antWa_resp`: `(antWa γ j).resp ⊢ respAnn hk`, for any hooks whose
  `net` is `tracerHooks γ …`'s, as tp's `antHooks`); `ns = true`.
- `antV_keep` / `antV_keepFree` / `antV_keepT`: **a report that leaves the view as it is** (send, return, fail) over
  `antRV`, from its acceptance at every view (`antV_reportKeep` with `f = id`); `emitStep_preI`, `psLb_srv`,
  `accOk_returnFree`, `cpOk_noAE` (a send that is no append's), `repFits_ret`/`repFits_send`, the `2^63` bridges
  (`rvReqV_eq`, `pvReqV_eq`, `voteRespV_eq`: a report's `int` fields are `Sim`'s `Nat`s below `2^63`).
- **No hypothesis:** `ant_tnReturn`, `ant_pvReturn` (`sim_returnFree`), `ant_failLawsV` (the four `rpc.fail` laws
  over `antSCV`: dl's `ant_failLaws` was over `antR`, which the deployment no longer uses).
- **Over explicit hypotheses** (persistent, per node `i`; each true of the Go code, each a raft-contract or role-protocol
  export not yet made): `ant_rvSend` (`RvSendH`), `ant_rvReturn` (`RvRetH`), `ant_pvSend` (`PvSendH`), `ant_tnSend`
  (`TnSendH`); **`ant_rvLaw`, `ant_pvLaw`, `ant_tnLaw`**: `rvLaw`/`pvLaw`/`tnLaw tc (antWa ac.γ)` whole, from `antInv`,
  `gprot.Inv`, the node's `Tok.ready` and those hypotheses. The hypotheses:
  - `RvSendH`: a vote request the node sends is its own (`c = i`: raft's `isTransport` quantifies over the candidate;
    Go: `electSelf`'s `Candidate`/`getRPCHeader` are `localID`), its fields below `2^63` (rp's item 3), and its vote
    fact and term token minted (the "elected in `T`" record: the election's `CurrentTerm` report mints the vote fact,
    `accOk_stableSetElect`; the client must find it at the send, a per-term record in `antRV` or the role protocol);
  - `RvRetH`: the same request facts and the answer's term below `2^63` (`termOk` bounded: rp's item 3);
  - `PvSendH`: the checker's `preVote` is on when raft sends a pre-vote (raft's `pvReq` does not say raft's
    `Config.PreVote`, which the deployment sets from `D.preVote`), the request's three fields below `2^63` (`pvReq` bounds
    only nothing: its `LastLogIndex`/`LastLogTerm` are not raft facts at all);
  - `TnSendH`: a TimeoutNow the node sends is its own (`c = i`), to another server (`j ≠ i`), the node a reported leader
    (`Tok.leader` of some term: the role protocol's leader record, rp's item 2).

**Not done, and why** (each a change outside the client, or the lead's decision):
1. **`aeLaw`'s return step is unprovable as stated** (finding). It must give raft's `aeFail γ hk.noSnap rp j T prev hb`
   (`noSnap = true` in H2) from `aeReq`, `aeResp` and `(wa j).resp m ok rt`; `aeFail`'s failed-in-`T` case is
   `failW γ j T prev (uint.nat rp.LastLog')`, about the response's `LastLog`, which no `ChanAnn.resp` (indexed by
   `m, ok, rt` only) can carry. The responder does give it (`aeReplyObl` returns `aeFail γ (wa i).ns rp …`, `aeRespQ`
   holds it), but the kit transport drops it: `raftSvc`'s AppendEntries answer (`rpctransport/Facts.lean`) carries
   `aeRespW` and `wAnn`, not `aeFail`, and `Transport.AppendEntries.spec`'s answer has no `aeFail`. Fix (kit,
   mechanical): `raftSvc`'s answer carries `aeFail γ (wa j).ns r…` of the decoded response, `RaftRPC.AppendEntries`
   puts it there from `aeRespQ`, `Transport.AppendEntries.spec` (and the pipeline's) gives it; the kits' `wa` have
   `ns = false` (`aeFail_false`), so their proofs only pass it. Then `aeLaw`'s return passes it through.
2. **`aeLaw`'s send step**: `accOk_sendAppend` needs `Tok.leader i T` (as `TnSendH`), `Tok.recd T lci` (the commit
   `lci` recorded: minted by the previous send of it, or `LedOk` from a quorum's ack tokens, raft's leader `cidxWhy`
   at the leader's `setCommitIndex`, not carried by `aeReq`), `AEok` (`aeValid`) and `lci ≤ durLb`. The client needs a
   per-term record of the recorded commits (in `antRV`) and raft's `aeReq` to carry `lci`'s provenance (`cidxProv`).
   The send's post is `antWa`'s request: the ticket from the answer (`cpOut_send`), the sender's term token.
3. **`rxLaws`**: the delivery's report (`aeRxLaw`: `accOkC_recvAppendDep` with the wire's ticket; `tnRxLaw`:
   `accOk_recvTimeoutNow` with the wire's fact) is in reach over `antV_report`, but each must also return raft's
   `reqAnn` (its `req`/`flight` parts are the deployment's hooks, `LawCh.req/flight`) and the **reply obligation**,
   whose response case needs the view at the reply against raft's (`replyAppendOk`: `v.dur.term` = the request's term,
   `ann = none`, the flight, `CommitWhy` from `cidxProv`, rb's `lateCommit_or_covered` with the sender's `aePrev`
   carried in `antWa`'s request; `replyVote(Led)`: the vote recorded, `rt ≤ v.dur.term`; `replyTimeoutNow`: `tnIn →
   candidate`). That is the flight design (R5's `done` made from the deployment's `flight`, holding a client ghost of
   the request in flight and the view's term), not built.
4. **`applyLaw` and `bootLaw` are unprovable over `srvLaws` as it stands**: `srvLaws` (and tp's `antRcLaws`) ask them
   for **every** raft context `rc` with the deployment's hooks, so `rc.fsmOwn`, `rc.ownL`, `rc.ownS` are arbitrary.
   `applyLaw` needs `v.applied` = the FSM's position `k0` (`accOk_fsmApply`'s `v.applied < idx`, no command between),
   which only an `fsmOwn` holding a ghost half of the view's position gives; `bootLaw` reports what `ownL A ∗ ownS B`
   hold and `sim_boot` takes the view's `dur`, so `A`/`B` must be pinned to the view (`bootV`), again an `own` with a
   client ghost. Needed: `srvLaws` fixes `rc.fsmOwn`/`rc.ownL`/`rc.ownS` to the server program's (`server.lean`'s
   `rcOf`: `inmemLogs γs1`, `kvView γs2`, `service.fsmOwn alb`, which it already passes to `Tracer.Boot`), the
   traced FSM's `fsmOwn` := the kit store's `∗` a ghost half of `applied` (`tfsm_isFSM` and `tracedFSM.Apply` re-proved:
   the report moves the half with the view), the traced stores' `own` the same for `dur` (the boot reads them before
   `NewRaft`). And `bootLaw`'s report needs its own registration path (`sim_boot`, the node not ready; `pendDep` and
   `tok_stable.law` exclude `boot`: "Helper tv" item 7).

### Helper fs (2026-11-30): `applyLaw` and `bootLaw`, stopped over the bound (what each needs)

Branch `hraft-antithesis-h2b-fs/2026-11-30`: only `server.lean`'s `isSnapStore ∗ snapNone` fix (tp's `b1ac775047`).
Stopped before changing `srvLaws`: `applyLaw` cannot be finished client-side (three of its premises are outside the
client), and `bootLaw` alone is est. 1-1.6k lines across raft's `InmemStore`, `Proto/`, `Sim/` and the tracer. The pieces,
each checked against the code:

**`applyLaw`** (`accOk_fsmApply`: `v.applied < idx`, `idx ≤ c`, `ent v.cur.log idx = some e`, no command between in the
view's log, a `CommitWhy`):
1. *The FSM position ghost is unsound without a raft change.* The plan was `fsmOwn k := service.fsmOwn alb k ∗ appH i k`
   (a ghost half whose other half is in `antRV`, `⌜v.applied = k⌝`). But `isFSM`'s `Restore` row must take `fsmOwn k0` to
   `fsmOwn k0'` (`k0 ≤ k0' ≤ s`) with no report (Go: `Restore` is not reported), and nothing in the row is refutable in
   this deployment: its `snapP s b` is the kit's (`rcOf`'s `T.snapP`, satisfiable), `snapP` is used both co- and
   contravariantly (`Restore`'s premise, `fsmSnapOk`'s `Persist` premise), so no client choice of `snapP` excludes it; and
   `Restore` is unreachable only because raft never restores without a snapshot (`snapNone`), which the row does not see.
   **Needed (raft, hook class):** `isFSM`'s `Restore` row under `⌜hk.noSnap = false⌝`; raft's two call sites
   (`fsmRestoreAndMeasure` from `tryRestoreSingleSnapshot`: a listed snapshot gives `lat ≠ none`, so `snapNone` gives
   `noSnap = false`; from `runFSM`'s restore branch: `fsmRestoreP` carries `⌜noSnap = false⌝`, its producers
   `installSnapshot`/`Raft.Restore` having closed a sink into the snapshot store). Kits: `noSnap = false`, the row as
   before. Est. 0.15-0.3k raft-side.
2. *`idx ≤ c` has no source.* `c` is `CommitIndex()` read after raft dispatched the apply; `cidxProv` gives `c = 0 ∨ durLb ∗
   cidxWhy`, and `cidxV` is a ghost variable, not monotone; `isFSM`'s `Apply` premises (`CIdx`, `durLb`) bound nothing
   about the local commit index. **Needed (raft):** a monotone commit-index lower bound (`cidxV` as a mono-nat, or a
   `cidxLb rc k` lent with `Apply`'s premises) and `CommitIndex()`'s post `k ≤ c` given it. Est. 0.2-0.4k raft-side
   (`runFSM`'s batches carry it from `processLogs`).
3. *The `CommitWhy` tokens are other designs':* `.seen` needs `Tok.cidx i c` (minted by an earlier apply or by
   `replyAppendOk`, the flight design: "Helper sr" 3.), `.leader` needs `Tok.leader i T` and the quorum's ack-fact tokens
   (`LeadAcc`, `aeLaw`'s return: "Helper sr" 1.-2.), `.follower` needs the request still in flight (`v.flight`, the flight
   design). Client-side once those exist: pick the case from `cidxWhy`'s.
4. Client-side and in reach: `ent v.cur.log idx = some e` and no command between, from `CIdx γ k e`, `durLb γ i k`,
   `noCmdBetween γ k0 k` against the view's log through the invariant's σ link (`antLk`: `ac.lk σ (durs V)`) with `v.ann =
   none` (`antRV`).

**`bootLaw`** (`sim_boot`: node not ready, view's log nonempty, no flight, `tnIn = false`; event `boot(term, vterm, vcand,
first = 1, |log|, lastTerm)`):
5. *`first = 1` has no source.* `Tracer.Boot` reports `FirstIndex()` of the raw `InmemStore`, whose spec
   (`InmemStore.FirstIndex.spec`, and `isLogStore`'s row) returns an arbitrary `r`; the checker's `recoveredTail` needs
   `BootFirst(ev) = b + 1 = 1` (`lastIndex = 1 > snapIndex = 0`, no junk). Go returns `lowIndex = 1` after
   `BootstrapCluster` into a fresh store. **Needed (raft package, `InmemStore`):** `lowIndex` in the store's invariant tied
   to its own (e.g. `inmemLogs γs A` with a ghost of `lowIndex`, `0` for a never-written store, set by the first
   `StoreLogs`), `FirstIndex` returning it; `Tracer.Boot`'s spec then takes that store's `FirstIndex` (not
   `isLogStore`'s). Est. 0.1-0.25k.
6. *Pinning the stores:* no ghost needed. The boot is the server's one call, before `NewRaft`, at `BootstrapCluster`'s
   post (`LogAbs.empty.store 1 [genesis]`, `sstBoot`): `bootLaw tc ownL ownS P` with a pure `P A B` (the bootstrapped
   contents), `Tracer.Boot`'s spec taking `⌜P A B⌝` (spec change, proof-internal). `srvLaws` need not fix
   `rc.ownL`/`ownS` for this.
7. *A boot ticket:* the law is `∀ r`, so a second boot report (`r ≠ 0`) must be refuted: an exclusive per-server token
   `bootTk i` the server passes to `Boot` (a new `SrvT`/`LawCh` field in the draw piece, tp's), deposited in `antRV` at the
   boot (`R r := … ∗ (⌜r = 0 ∧ v = v0 i⌝ ∨ bootTk i)`).
8. *The registration path (collector side):* `pendDep` and `tok_stable.law` exclude `boot`. With a `bootDep` alternative in
   `nodeInv`'s slot (`r = 1`, the event the view's boot, no tickets, `nt = [Tok.ready i]`) and an `antPure` conjunct
   "`nameOf i ∈ S.ready` only if node `i` has a taken report" (`nodes[k].2 ≠ 0`; maintained by a pure lemma that a step of
   node `n` makes no other node ready: `BMonoW` gets the converse field `readyNew`, ~all step lemmas of `Sim/Mono.lean`), the
   take of a boot is `sim_boot` (`n = 0` gives not ready); other deposits' tokens and copy count survive a first boot (only
   `ready` grows: a first-boot `StepMono`, `tok_stable`/`cp_step` extended to it). `node_take`, `take_step`,
   `node_register` (one more `ileft`), the claim, and an `ant_registerBoot`. Est. 0.5-0.9k.
9. The tracer law `antV_boot` (from `antRV` at `r = 0`, `v = v0 i`: the bootstrapped view, `viewToks = []`) and
   `server.lean`/`srvLaws` plumbing (`P`, `bootTk`): est. 0.2-0.35k.

So `bootLaw` is client-side but for 5. (an `InmemStore` spec strengthening), ~1-1.6k in all; `applyLaw` needs 1. and 2.
(raft) and 3. (the flight design, `LeadAcc`, `aeLaw`) before its client part (4., the ghost, `Apply` re-proved, ~0.3-0.5k).
Shared shapes this would change (the lead's/tp's): `SrvT`/`LawCh` (a boot ticket; the FSM ghost's name), `chInit`/`srvPiece`,
`srvLaws`/`antRcLaws` (`bootLaw … P`, `applyLaw` over `fsmOwn ∗ appH`), `Tracer.Boot`'s and `tracedFSM.Apply`'s specs.

### Helper ap (2026-11-30): the `Restore` row under `noSnap = false` (done); the commit-index bound, stopped over the bound

Branch `hraft-antithesis-h2b-ap/2026-11-30`. No axiom, premise or `sorry`; no `TopLevel*` text change;
`hraft_robust`/`hraft_nocrash_robust` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`, as before.

**1. Done: `isFSM`'s `Restore` row takes `⌜hk.noSnap = false⌝`** ("Helper fs" 1.). Raft shows it at both callers:
`restoreSnapshot` (`NewRaft`'s) reads the store's latest through the List accessor and applies `snapNone` (now a premise
of its spec, which `NewRaft` already holds) to it: a snapshot to restore means the hook is off; `tryRestoreSingleSnapshot`
and `fsmRestoreAndMeasure` take the fact as a premise and pass it on. `runFSM`'s restore branch gets it from
`InstallBase.restore_open`, which now takes `snapNone` (`isRaft_snapNone`) and hands the continuation `rc.hk.noSnap = false`
(the store's latest is the install's snapshot there); `fsmRestoreP` and `installSnapshot` unchanged. Clients: the kit's
`store_isFSM` ignores the premise (kits unchanged otherwise), `tracedFSM.Restore`'s spec takes it and passes it to the
store, `tfsm_isFSM` forwards it. For the traced deployment (`tracerHooks … .noSnap = true`) the row is now vacuous, so an
FSM state carrying a ghost the restore cannot move (`service.fsmOwn alb k ∗ appH i k`) satisfies `isFSM`.

**2. Not done: the monotone commit-index bound (`idx ≤ c`)**, stopped over the bound (with 3., >1.5k lines). The
sizing ("Helper fs" said 0.2-0.4k) missed the leader's side. Raft's commit index is monotone in Go, but the proof
must show it at every `setCommitIndex`:
- *follower* (`appendEntries`): `idx = min(lci, getLastIndex())` with `lci > getCommitIndex() = s.cidx`, and
  `s.cidx ≤ s.dur.1 ≤ |s.log|` (gprot's invariant, `Laws.lean:193`): cheap;
- *boot* (`restoreFromCommittedLogs`): from 0: cheap;
- *leader* (`leaderLoop`'s commitCh case, `setCommitIndex(commitment.getCommitIndex())`): needs `c ≥ s.cidx` where
  `s.cidx ≤ n0` (election-time log) or `s.cidx` was an earlier commit of this leadership. Two missing facts:
  (a) **the commitment's index is monotone and the main goroutine holds a lower bound** of it: a `mono_nat` `γcm` per
  commitment (`commitInv` holds its authority at `ci`; `recalculate` raises it; `getCommitIndex` returns `c ≥` any held
  bound), with leaderOwnM's `pb` (already "the max commit read") carrying `monoNatLbOwn γcm pb`; and the main goroutine's
  `s.cidx` tied to `pb`. The tie is the hard part: `s.cidx` lives in `mainOwnAt`, which every leaderLoop callee
  (`processRPC`, `dispatchLogs`, ...) returns with an arbitrary `s'`; the robust place is `mainOwnAt`'s leader arm (its
  `Hcix` disjunct, ~12 sites), but the arm knows no `γcm`. Candidates: the arm's disjunct records `pubIs γ T s.cidx` and
  `pubOwn` is split in halves, one with the commitment's `γcm` (so publications `≤ ci`; ~25 `pubOwn` sites and gprot
  lemmas for halves), or a per-term name map keyed by `T` (needs a uniqueness argument for `runLeader` per term).
  (b) **`commitCh` fires only after `ci ≥ startIndex`**: `c = 0` with `s.cidx > 0` is otherwise allowed by
  `getCommitIndex`'s spec; `commitCh` is a `notifyChan` (no predicate): it needs a bag predicate `monoNatLbOwn γcm (n0+1)`
  (`recalculate`'s `asyncNotifyCh`).
- then the cell: a `mono_nat` in `cidxCell` (new `DurNames` field, `durNames_alloc`, `NewRaft`), `setCommitIndex`'s
  update returns `c0 ≤ c` and gives `cidxLb rc c`; `CommitIndex()` takes `cidxLb rc k`, returns `k ≤ c`;
  `processLogs`' callers pass `cidxLb` of the handed index, `fsmBatchP`'s items carry it, `runFSM` hands it to `isFSM`'s
  `Apply` row (a new `isFSM` parameter `cLb`, raft passing `cidxLb rc`: ~24 files mechanical).
Est. 0.9-1.3k raft-side (`leaderLoop` 1.6k lines, `appendEntries` 1.8k, the commitment's five proofs, `runLeader`).

**3. Not done: the FSM position ghost and `applyLaw`**, blocked by 2. (an apply's `idx ≤ c` has no other source: with a
false stand-in hypothesis such as "`cidxProv c` gives `idx ≤ c`", `cidxProv 0` holds trivially and would make it
vacuous). Its shape, for whoever continues: `srvLaws` must fix `rc.fsmOwn` (`fun k => service.fsmOwn alb k ∗ appH i k`,
`alb` the server's, `appH`'s name a `SrvT` field; helper lw is reshaping `srvLaws` now); `antRV` gets the matching half
(`v.applied = k`; `antV_report`'s reports keep `applied`); `applyLaw`'s post gives `appH i k` (the report moves both
halves); `tracedFSM.Apply`'s spec takes the store's `fsmOwn` and `appH` apart, `tfsm_isFSM` takes `⌜tc.rc.hk.noSnap =
true⌝` for the vacuous `Restore` row; then `accOk_fsmApply` per case ("Helper fs" 3.-4.).

### Helper ff (2026-11-30): fe's fix built; stopped at a gap: `flushArg`'s sent case can be taken twice per flight

Branch `hraft-antithesis-h2b-ff/2026-11-30` (from the lead's `d9c22969be`), commit `9ae89ed3b4`; plan
`/shared/tmp/i68h2/ff/PROGRESS.md`. No axiom, premise, `sorry` or `TopLevel*` text change; kits and raft untouched. +16/-9 lines
(2 files).

**Built (fe's fix, approved).** `flushArg`'s sent-answer wand is lent the null cell's token: `K := spscProducer γi [r] -∗
tc.cellR none ={⊤}=∗ tc.cellR none ∗ P'` (`flushArg`, `flushArg_flight`, `flushArg_close` now takes `cellR none`;
`flushArg_true` unchanged); `flushReply` passes the `cellR none` the report's step returns, before `nullCell_of`.

**Found: the sent case can be taken twice in one flight** (tracer interface; checked against `flushArg`, `flushArg_flight`,
`Tracer__flushReply.lean`, while designing (d)'s per-channel states). The flight conjunct is lent `cellR (some γi)` and
gives it back in both cases. In the sent case the client hands out the producer's token `spscProducer γi [r]` (which `lkC`
held since raft's `respLaw` wand gave it back for `pw½ none`) and `K`. Interleaving: (1) the flight on `γi` is answered and
sent; `lkC`'s entry of `γi` holds `[r]`, the image `M i = im` frozen. (2) Writer W1's flusher calls its conjunct: the client
hands out `[r]` and `K1`, and the caller has `cellR (some γi)` back. (3) The caller (the interface allows it; `flushReply`
does not) calls writer W2's conjunct, lent the same `cellR (some γi)`. The client must give `P'₂` (a deposit) or `[r]`,
which it no longer has; `cellR (some γi)` agrees with `lkC`'s half, raft holds its `pw½` again (its wand was called), W2's
quarter at `some p` contradicts nothing. So it deposits; raft's write step redeems the receipt and moves `M i`. (4) W1's
flusher receives `r` and reports `rpc.reply` through the cell's wand: the obligation needs `M i = im` and cannot refute.
A token hidden in `cellR` does not help: whatever the second call needs, the first call returns in `cellR (some γi)`.
In Go only one flusher sees a flight's sent state (it receives under `replyMu`: the select's receive is ready).
**Proposed (tracer interface, proof-internal; the lead's call):** in the sent case the conjunct keeps `cellR (some γi)` and
returns it for the producer's token:
`∀ γi, cellR (some γi) ={⊤}=∗ (cellR (some γi) ∗ P') ∨ ∃ r, spscProducer γi [r] ∗ (spscProducer γi [r] ={⊤}=∗
cellR (some γi)) ∗ (cellR none ={⊤}=∗ cellR none ∗ P')`.
`flushReply`: `D := cellR (some γi) ∗ P'` in `spsc_nb_recv_au_flush` (its no-receive branch has only `D`); at the receive,
the sent case gives the token back (`spsc_nb_recv_au_flush` returns it) for `cellR (some γi)`, the cell's wand ends the
flight, the third wand gives `P'`. Then no second call can happen in the sent state without the token being back in
`lkC` (the client hands it out again), and `K` (no producer's token now) still runs only once the flight is over. The
(d) states are then: no entry, or the cell's entry pending (raft holds `chan`), answered (`pw½ none` parked, raft's wand
pending), sent (`[r]` in `lkC`); ended entries hold `chanUsed`. Est. +25-40 lines (`TracerDefs`, `flushReply`).

**Left**: the decision above; then (d), (b), (e), (f), as in "Helper fe".

### Helper fg (2026-11-30): ff's fix built; handed off before the audit

Branch `hraft-antithesis-h2b-fg/2026-11-30` (from the lead's `e70ee3bc4a`), commit `49554ffc40`; plan
`/shared/tmp/i68h2/fg/PROGRESS.md`. No axiom, premise, `sorry` or `TopLevel*` text change; kits and raft untouched. +43/-25
lines (2 files). Built on the VM: `Tracer__flushReply` (b1); the full hraft/antithesis build and the axiom check not run
(wound down by the lead).

**Built (ff's fix, approved).** `flushSent tc P' γi := (cellR (some γi) ∗ P') ∨ ∃ r, spscProducer γi [r] ∗ (spscProducer γi
[r] ={⊤}=∗ cellR (some γi)) ∗ (cellR none ={⊤}=∗ cellR none ∗ P')` (`TracerDefs.lean`); `flushArg`'s flight conjunct is
`∀ γi, cellR (some γi) ={⊤}=∗ flushSent tc P' γi` (the sent case no longer returns the cell's token);
`flushArg_flight` gives `flushSent`; `flushSent_recv` (at the receive: the cell's token back, for the producer's token
the select returned); `flushArg_close` takes `(cellR none ={⊤}=∗ cellR none ∗ P') ∨ P'`. `flushReply`: the select's
no-receive branch has `D := cellR (some γi) ∗ P'`.

**Left** (handed off to zeldovich-proving-3): the tracer-side interface audit table (the brief's step 2), then (d), (b),
(e), (f), as in "Helper fe"/"Helper ff".

### Helper ha (2026-12-01): (d) the reply freeze's client side and (b) the writers' deposit, built

Branch `hraft-antithesis-h2b-ha/2026-12-01` (from the lead's `bd8b5c891b`, the lead's `3ead5e4075` merged), commits
`3f1f743d82` (WIP), `4e2d00e6b2`; plan `/shared/tmp/zeldovich-proving-3/h2b/ha/PROGRESS.md`, packet `PACKET.md` there. No
axiom, `sorry`, premise, `TopLevel*` text, raft, kit or trusted change. The whole antithesis tree builds on the VM (b9);
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'` (hraft kits
not rebuilt: nothing outside `examples/antithesis` changed). +1592/-426 lines (17 files), at the 2k budget: stopped there.

**Built (d).**
- `AntNames.cell`, `.fr`, `.fl`, `.fd` (allocated at the draw, `antFlts_alloc`; the tracer's halves through `antSrvPkg` →
  `chInit`). `Proto/Link.lean`: `lkC` is now `∃ M, imgQs ∗ ⌜ImgOk ∧ ImgD⌝ ∗ [∗list] srvSlot γ γa j (M j)`; **`srvSlot`**
  holds the arm slot, the deposit map (each deposit with its tie, `depE`), the flight map's stages (`γ.fl i`: exclusive
  `(m, pend|ans|sent)`), the answers' records (`γ.fd i`: persistent `(m, ok, rt, im)`), the link's halves of the cell
  (`cellH`) and of the idle token (`frH`), each entry's body (`entB`: `usedC` once closed; `parked` (raft's `pw½ none`,
  tied) once answered; once sent and open the stage's fragment with the producer's token ("home"), or the tracer's half of
  the cell ("out", the fragment with the flusher's wand)), and **`SlotOk`** (the freeze `frz`: the open answered entry's
  image agrees with `M i` on `ub`, `log`, `vterm`, `sc` (`Frz`) and no deposit is in the slot; `arm`: an unmade arm has a
  deposit in the slot or rewrites the stored term). `ant_slotAcc` (an accessor), `ant_arm`/`ant_disarm`/`ant_imgLaw` over
  it.
- `antCh`: `chan := antChan` (the pending fragment, with `antInv`), `done := antDone` (the record and `respFreshImg` at
  its image), `cellR := cellH`, `flightR := frH` (exclusive: row A2), `tie := tieF`; `antLawCtx` gains the tie.
- `Flight.lean`: **`ant_respLaw`** (raft's `respLaw`, replacing `antCh_respLaw`): C4 (a deposit's quarter vs raft's
  `½ none`, same tied name), the record at `im = M i` (the two image quarters agree), raft's half parked; the wand (D1-D4)
  takes the answer's stage fragment (captured at `respLaw`, so a second call cannot be mistaken) back, returns the half,
  keeps the producer's token. **`ant_flushDep`** (`flushArg tc (antWb γ i g)` from the window's second quarter):
  `ant_depIdle` (H1, G1), `ant_depFlight` (E2 pending: deposit; E3 answered: refuted by the parked half; E5 sent home: the
  token out with the stage's fragment, F1-F3 its wand back, G the deposit at the flight's end; E6 out: three halves).
- `ant_imgLaw`: the election keeps `Frz` (K5); a write's step keeps it because, frozen, the slot has no deposit, so
  the armed write rewrites the stored term (K4, K7), which leaves `ub = v.dur.term = (M i).ub`. K3 (the parked half against
  the record lent whole) is not needed: the arm's evidence covers the answered state too.

**Built (b).** `Tracer.beforeWrite.spec` takes `flushArg tc P' ∗ (P' -∗ syncArgPre tc pre Q)`; the store laws
(`stWriteLaw`, `logWriteLaw`, `logDelLaw`) give `∃ P', flushArg tc P' ∗ (P' -∗ syncArgPre tc pre (step))` (the four
wrappers' proofs follow). `TracerStores.lean`: `flushCore`/`flushWin` (the window's second quarter flushed, `ant_flushSlot`;
a window given with a receipt: nothing to deposit), `flushNone` (the stored term's rewrite, the open laws), `syncArgPre_mono`;
the deposit cases (`ant_stVoteTerm`, `ant_stTermSet`, `ant_stElect`, `ant_stVoteCand`, `ant_logLeader`) take the window as
`winResX … (pwQ …)` (`TracerInv.lean`: the window with its pending-write half replaced; `winRes_roleX`, `ant_winWithdrawX`,
`ant_syncWinX`, `winRes_viewX`, `ant_winBackX`, `winRes_persX`) and the receipt `armR … (some pw)`, which
`antV_writeV` hands to **`ant_arm`** (it reads it: K2) and gives back to fill the window (`winRes_fill`); `ant_stSame`
arms with `none` and the report's fact that the term is the stored one (K7).

**§11 rows that needed a change (written into §11, "Rows amended by helper ha").** K7 (the freeze's "no unmade arm"
cannot be kept: a `stWin` third-disjunct write has no deposit and nothing refutes its arm; the freeze allows it, it rewrites
the stored term), K2 (the arm needs its receipt *read*: the receipt is in the window, so the writer carries the window with
its quarter apart until the arm), D3 (a second wand call is excluded by the stage fragment the wand captures, not by the
producer's token, which is not exclusive), E5/F (the "out" state keeps the tracer's cell half only; the stage's fragment
goes with the flusher's first wand, which needs it back). No change to raft, a kit, a statement or an axiom.

**Not taken: §12 D1-D3** (the lead's message of 2026-12-01). D1 (`flight` an exclusive `ghostVar (γ.ft i) ½ (some m)`):
`rxSet` would mint it from `ft = none`, which after an error answer needs raft's half back (F1, raft side, not built), so
building it now would leave `rx` unprovable at the next flight; the slot is ready to take it (a field beside `cellH`). D2
(`AntCtx.lk` over the views) and D3 (a closed entry's `rep` and minted tokens) are additions to `SlotOk`/`Ent` with no
conflict with (d) as built. **Left for (e)**: the lemmas the obligations need on top of `srvSlot` (the set step minting an
entry, B1-B4; the flight's end closing it, I4/J1; the reply's report reading `Frz` and `done`'s record, I1/I2).
### Helper hc (2026-12-01): raft's hook items F1, N1, FC1, FC2 (§12.0) built

Branch `hraft-antithesis-h2b-hc/2026-12-01` (from the lead's `3ead5e4075`); commits F1 `5782e4f7c7`, N1 `a0d19cb5e7`,
FC1 `7869b899fe`, FC2 `5ad94b60e6`. Packet (Today/With/Why/Risk per item, every changed contract):
`/shared/tmp/zeldovich-proving-3/h2b/hc/PACKET.md`. No axiom, `sorry`, trusted text or `TopLevel*` text changed; the
kits discharge every new hook trivially (`True`). Built on the VM: raft's `Link`, `snapstore.Link`, `hraftnet.Link`,
`hraftnet.TopLevelRobustness` (`hraft_robust`, `hraft_nocrash_robust` and their `_kit`s; rserver in its cone),
`antithesis.TopLevelRobustness`. `#print axioms` of `hraft_robust`, `hraft_nocrash_robust`,
`hraft_antithesis_robust_nocrash_of'`: `[propext, Classical.choice, Quot.sound, net.http.wp_initialize']`, as on the base.

- **F1** (error answers give back the request's tokens). `rpcRespP ty P E r := (errOk r.Error' ∗ E) ∨ …` (and
  `rpcRespAnyP`); `ChanAnn.back` (default `True`), `raftAnn`'s and `hbAnn`'s `back m γc := flight j m ∗ chan j m γc`;
  `hbRpcP` hands the handler its `back` (a heartbeat carries no flight token; `hbAnn_trivial` stays `rfl`). Raft's four
  error answers (installSnapshot's create-sink and copy failures, processHeartbeat's two refusals) give it back;
  appendEntries and requestVote never answer with an error. The kit's transport takes the wire's `back` as a premise
  (`isTrans`'s `Hwbk`, `New.spec`), discharged by `raftAnn_trivial_back` and (antithesis) `antWa_back`
  (`LawCh.wa_back`, `antSrvShare`'s pure facts). The tracer's reply obligations' error branch receives raft's `back`
  (the open `rxLaws`: `ha` uses it).
- **N1**. `discLo … (.discard _) (.del …) := ⌜rc.hk.noSnap = false⌝ ∗ …`; the install's two discards get it from
  `latLb_noSnap`, `NewRaft`'s fix 2 from the new `NewRaftBoot.bootV_noSnap` (the boot pin at `lat ≠ none` against
  `snapNone`).
- **FC1**. `appendEntries`' success path calls `respFire_pw` right after `ackFollower_R`, before the commit update; the
  commit's `wp_join` carries the kept `pw ½` (the freeze from the commit to the send); the freshness at the new site is
  the old site's (`respFreshS` of `{s with term := T, log := L5, dur := d5}`: the commit changes neither term nor log).
  `cidxWhy`/`cidxFol`/`cidxFolAt`'s follower case carries `∃ γc, done i (.ae snd T prev pt ents lci) γc true T`
  (`fseen` kept); `NetHooks.done_pers` (default `by intros; infer_instance`). The antithesis' `done` is the parameter
  of `tracerHooks`, abstract there: `tracerHooks` takes its persistent part (`done := <pers> done`, the same once `ha`'s
  `done` is a persistent fragment); `antCh_respLaw`'s hypothesis follows.
- **FC2** (the success answer carries a commit lower bound). `aeRespQ`'s fifth conjunct
  `⌜rp.Success' = false⌝ ∨ ∃ g, ca.tc g ∗ monoNatLbOwn g (min lci (prev + |ents|))`; `ChanAnn.tc` (default `True`),
  `raftAnn`'s/`hbAnn`'s `tc := hk.net.tieC j`; `NetHooks.tieC` (default `True`), `srvDurInv` keeps
  `□ tieC i rc.dur.ci` (`NewRaft`'s premise, `bootEnd`, `srvDurInv_tieC`; kits `tieC_trivial`; antithesis `rcLaws`
  carries it, `True` today). Raft: appendEntries' success gives `cidxLb` of the new commit (`setCommitIndex`'s) or of the
  kept one (new `DurHelpers.cidxCell_lb_R`, read before the branch; `min … ≤ s.cidx` from the branch condition
  `idx ≤ commitIndex`); processHeartbeat's success `0` (`monoNatLbOwn_0`). The tracer: `aeReplyObl`'s success branch
  receives raft's bound and returns the wire's (`antWa.tc := True`); `Tracer.commitIndex.spec` takes
  `⌜k = 0⌝ ∨ attDone ∗ cidxLb tc.rc k` and returns `⌜k ≤ c⌝` (`reportReply` passes `k = 0` today).

**Left for the client (`ha`, (d)/(e)), not built here** (beyond trivial instantiation, in `ha`'s files):
1. `AntNames.tieC` (per server, allocated unset at the start as `AntNames.tie`), set to raft's `rc.dur.ci` by the
   per-context step (`antRcInit`), `tracerHooks`' `tieC i g := dghostVar (γ.tieC i) □ (some g)`; `rcLaws`' `□ tieC`
   from it.
2. The reply's read of the commit index under the bound: `replyStep`'s AE success case carries `∃ k, attDone ∗
   cidxLb tc.rc k ∗ ⌜min lci (prev+|ents|) ≤ k⌝` (the flight step converts raft's `∃ g, tieC i g ∗ lb g k` through the
   tie's agreement; `attDone` holds in the flight: the deliverer starts after `Attach`, `deliver`'s `await`), and its
   continuation gets `⌜k ≤ c⌝`; `reportReply` passes `k` to `commitIndex`. This changes `replyStep` (`TracerDefs`) and the
   obligations (`RxDefs`): a two-phase obligation (the client converts raft's bound before the read), or the agreement
   in `isTracer`.
3. `done`: `ha`'s persistent fragment (the `<pers>` in `tracerHooks` is then the identity).

### Helper hf (2026-12-01): X1 stopped at the design; a binding gap S2 found and confirmed

Branch `hraft-antithesis-h2b-hf/2026-12-01` (from the lead's `ca93bdecd3`). Task: raft's hook item X1 of §12.0 (the
TimeoutNow token exclusive and two-state), then X2. **Stopped before building** (the brief's rule: a design that does
not fit raft's code is written as a §12.3 amendment): §12.3.A. No Lean changed, no VM build run; X2 not started (gated
on X1). Findings:
- **S2** (binding/tracer, coordinator-E): B takes the node's own candidacy for a TimeoutNow received but not yet taken
  by raft's main loop; when raft then answers it as leader and elects without pre-vote, the checker rejects. Confirmed:
  `check/testdata/races/gen-s2.py` (REJECTED 55; control ACCEPTED 55), pinned by `races_test.go`'s
  `TestRaceTimeoutNowAfterOwnCandidacy` (`go test -run TestRace` passes). The H2 statement is false on that run as
  the program and binding stand. Candidate fix (a): `role candidate` never consumes `tn` (the reply does).
- **X1 as approved does not fit**: `respLaw(.tn)` must return `tnSt i true` (raft elects on the flag it stored before
  `Respond`), and the `true` cannot reach `runCandidate` through `mainOwnAt` alone (the handlers' uniform specs allow a
  step-down from the state `timeoutNow` returns); design G (flag mirror `RNames.cft`, `mainOwnAtG` with the armed slot,
  `mainOwnC` at the loop points, relational `processRPC`/`timeoutNow` posts), ~0.7-0.9k raft: §12.3.A.
Packet: `/shared/tmp/zeldovich-proving-3/h2b/hf/PACKET.md` (the contracts design G would change, none changed).
### Helper he (2026-12-01): §12.0 D1-D3, FC2's commit tie, (e)'s deliveries and the TimeoutNow reply; the reply reports open

Branch `hraft-antithesis-h2b-he/2026-12-01` (from the lead's `ca93bdecd3`); commits `ac44b3f585` (D1, D2, D3, tie),
`6c0c0c25ae` (`Rx.lean`), `68221c6479` (`RxLaws.lean`), `cb4e0526e5` (`rx` narrowed), `b67bc382f6` (the TimeoutNow reply). Plan and
packet: `/shared/tmp/zeldovich-proving-3/h2b/he/{PROGRESS,PACKET}.md`. No axiom, `sorry`, premise, `TopLevel*` text, raft
(`core/`, `iface/`), kit or trusted change: every file changed is under `examples/antithesis`. The antithesis tree builds on
the VM to `TopLevelRobustness` (b6); `hraft_antithesis_robust_nocrash_of'` prints `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`. +1359/-151 lines (16 files).

**Built.**
- **D1** (`AntNames.ft`; `Link.lean`'s `ftH`, `ftB`, `FtOk` in the slot's new extras `slotX`): raft's `flight i m` is
  `ftH (some m)`, a half; the set step mints it from `none` (the cell idle, so no token is out: `FtOk`), `ant_respLaw` (new
  premise `hfl`) absorbs it (both halves back at `none`), an error answer gives it back (F1, `ant_endErr`). With it, a closed
  pending entry keeps its pending fragment (`stB .pend true`), so `respLaw`'s entry is the open one: **§11 C2 is R** (row
  amended below).
- **D2, as a pin** (`AntNames.vf`, `vfH`): the report state `antRV` holds a half of the view's `flight`; the other half is the
  delivering goroutine's (`flightR null := frH ∗ ∃ f, vfH f`, and the reply obligation's while a request is in flight). Every
  report that keeps the view's `flight` keeps the pin (`antV_reportKeep(L)`, `ant_wrStep`, `antV_writeV`: a new hypothesis
  `hfl`/`hff`, `rfl` by default); the append's `rpc.recv` moves it (both halves) to the request's fact. **Not** hb's form
  (`AntCtx.lk` over the views): the invariant's views change at the collector's takes, which are generic in the event, so
  `lkC` reading flights would need every take to know which report closes which entry; the pin needs no change to the
  takes (row amended below).
- **D3** (`AntNames.rp`, `RepV`, `repB`, `RpOk`): a closed answered entry has its report's record (persistent, `γ.rp`:
  the commit read and, for an append's success, its term), the tokens it minted (`Tok.cidx`, `Tok.reci`) in the slot, and
  (FC2) the record's commit is at least the answer's bound `min lci (prev+|ents|)` (`aeLow`); every closed answered entry
  has one (an error closes only pending entries). Made by `ant_endRep`.
- **FC2, the tie** (`AntNames.tci`, `tieCF`; `tracerHooks`' and `LawCh`'s `tieC`): unset at the draw (in `rcInit`), set to
  `rc.dur.ci` and persisted by the per-raft-context step; `rcLaws`' `□ tieC` is now the client's tie.
- **(e)'s flight steps** (`Rx.lean`): `ant_setFlight` (B1-B4: the fresh channel by `chanUsed` against the consumer's empty
  token, the new open pending entry, the token and the pending fragment), `ant_endErr` (I4, J1, F1), `ant_endRep` (I1, I2's
  close, D3; E6 refuted).
- **(e)'s deliveries** (`RxLaws.lean`, `ant_rxLaws`): `ant_aeRxLaw` (`rpc.recv` by `accOkC_recvAppendDep`, the copy ticket
  deposited and given back, the pin moved), `ant_tnRxLaw` (`rpc.recv` by `accOk_recvTimeoutNow`, the view's `tnIn`),
  `ant_rvRxLaw`, `ant_pvRxLaw` (not reported); the set step `ant_rxSet`; every obligation's error case `ant_rxErr`. The
  reports' fit needed the sender's name bounded: the wire's request annotation (`antWaReq`) now carries `⌜snd.length ≤ 64⌝`
  for an append and `⌜c.length ≤ 64⌝` for a TimeoutNow (their senders' send laws give it from `AntSizes`). The obligations'
  response cases are split out of `aeReplyObl`/`rvReplyObl` (`aeReplyResp`, `rvReplyResp`, `RxDefs.lean`, same meaning).
- **The TimeoutNow reply** (`ant_tnRep`): the report by `accOk_replyTimeoutNow` (view lent, `antV_reportKeepL`), the flight's
  end (`ant_endRep`, no record kept), the wire's empty response annotation, the idle token back; its premise `tnIn → role =
  candidate` is the open `TnRoleH` (below).

**Open (`AntOpenAt`, `rx` replaced by two fields).**
- `rxRep : antLawCtx … ⊢ antRepLaws ac tc (antWa N.γ)` = `aeRepH ∗ rvRepH ∗ pvRepH`: the append's, vote's and pre-vote's
  reply reports, each from what its delivery leaves the obligation (the idle token's half `frH`, the view's flight pin `vfH`
  (the append's at its fact), an append's copy ticket `cpTk`, the request's facts, an append's sender name bound) to the
  obligation's response case (`aeReplyResp`, `rvReplyResp`, `pvReplyObl`). What each needs: the reply's acceptance at the
  frozen image (I1/I2: inside `RepAccL`, open the slot, `SlotOk.frz` and `ImgD` give the view's `dur` the record's image;
  the pin gives `v.flight` for `accOk_replyAppendOk`/`Fail`), the commit reasons (the read's `cidxProv`: `0`; a leader
  commit, `accOk_reply*Led` with mx's `matchJ_acks`/`ledCommit_get` as `ant_aeWhy`; a follower commit by FC1's `done … γc`:
  open and frozen it is the reply's own request, `.follower`; closed, D3's record gives `Tok.cidx c'` with `c ≤ c'` **once the
  reply's read carries FC2's bound**, below), then `ant_endRep` with the minted tokens.
- `rxTn : antLawCtx … ⊢ TnRoleH ac γr i` (`RxLaws.lean`): `□ ∀ v c0 γi, antDone γ i (.tn c0) γi true 0 -∗ cellH γ i (some γi)
  -∗ viewH γ i v -∗ roleG γr i v.role -∗ |={⊤}=> ⌜v.tnIn = true → v.role = candidate⌝ ∗ (the three back)`: at the report of
  a TimeoutNow answer the view's `tnIn` holds only with the role reported `candidate`. Needs §12.0 S's tracer fix
  (coordinator-E) and raft's X2 (the role parked at `respLaw`); with both, the role park (X2) and the reports' order (S)
  give it.

**Not built: FC2's reply read.** The reply must pass its bound to `commitIndex()` (`Tracer.commitIndex.spec` takes
`attDone ∗ cidxLb tc.rc k`, gives `k ≤ c`): `replyStep`'s append case carries `∃ k, (⌜k = 0⌝ ∨ A ∗ cidxLb tc.rc k) ∗ (… ⌜k ≤
c⌝ -∗ …)` with `A` the tracer's `attDone t tc γa`, which the flight cell must hold (the deliverer has it: `deliver` awaits
`Attach`): `flightCell`/`replyInv` take `t γa` (or `A`), `reportReply` passes `k`, `aeFlightStep` takes `□ A`, and the
obligation's response case turns raft's `∃ g, tieC i g ∗ monoNatLbOwn g k'` into `cidxLb tc.rc k'` through `tieCF` (the
client's, built) before the read. Tracer plumbing in `TracerDefs`, `RxDefs`, `Tracer__reportReply`, `Tracer__flushReply`,
`tracedTransport__deliverOne`, `New` (~0.2-0.3k); only `aeRepH`'s `.seen` case needs it.

### Helper hj (2026-12-01): §12.2 built, `AeFolH` and `AppFolH` proved; `aeFol` and `appFol` out of `AntOpenAt`

Branch `hraft-antithesis-h2b-hj/2026-12-01` (from the lead's `b546f77e35`); commits `4e24a526b1` (§12.2's P table, before
building), `86c14902b5` (the open entry's `vfP`), `7e5fe457df` (`FolRec.lean`), and the one with this entry. Packet
`/shared/tmp/zeldovich-proving-3/h2b/hj/PACKET.md`. No axiom, `sorry`, premise of a top-level statement, `TopLevel*` text,
raft (`core/`, `iface/`), kit or trusted change: every Lean file changed is under `examples/antithesis`. The antithesis
tree builds on the VM to `TopLevelRobustness` (b3); `hraft_antithesis_robust_nocrash_of'` prints `propext,
Classical.choice, Quot.sound, net.http.wp_initialize'`. ~0.6k lines (FolRec.lean 0.4k).

**Built.**
- **The open entry's `vfP`** (§12.2's added table, rows P-1..P-9): the lookup needed two facts D1-D3 do not give, the
  view's `flight` (D2's pin is between `antRV` and the deliverer, out of the FSM's reach) and the request's sender's
  leadership of `T` with `snd ≠ i` (`aeValid` names some leader, not the sender; `sim_fsmApply`'s third arm and
  `AeFolH`'s refutation at `T = Tf` need the sender). `slotX` gains `vfO γ i (openMsg E o)`: an open append entry
  holds a quarter of the pin at its fact (`vfQ`), the sender's `Tok.leader` and `⌜snd ≠ i⌝`. The deliverer splits its
  half at the append's `rpc.recv` (`ant_aeRxLaw`): a quarter captured by the set step (`ant_rxSet`, `ant_setFlight`),
  one to the obligation; the flight's ends give it back (`ant_endErr`, `ant_endRep` return `vfP`). The wire's append
  annotation (`antWaReq .ae`) carries the sender's leader token and `⌜snd ≠ j⌝` (`ant_aeSend` has both: raft's `led`,
  `aeOwnP`'s `j ≠ i`).
- **`ant_folRec`** (`FolRec.lean`): the answer `antDone … γc true T` of an append; the entry closed (by its reply: D3's
  `RpOk`) gives the record's `c' ≥ min lci (prev+|ents|)` (`aeLow`, FC2's bound, which `ant_endRep`'s caller supplies)
  and `Tok.cidx i c'`, `Tok.reci T c'`; open, the frozen image (`SlotOk.frz`, `respFreshImg`) gives `σ.term i ≤ T`
  and, with the view given, its term `T` and log `σ.log i` (`ImgD`, `ImgOk`), the pin its `flight`, and the sender's
  token its leadership (`Sim.leaders`) at a state later than the caller's bound and the copy.
- **`ant_appFol : AppFolH`**: closed, `ApWhy.seen`; open, `ApWhy.fol` (the request's `AEok` and `i`'s ack from
  `cidxFol`'s `aeValid`/`ackIs`, the agreement from `IAcks` at `σ.term i ≤ T`). `AppFolH` (and `RepAccA`) now lend
  `antRV`'s half of the pin (`vfH ac.γ i v.flight`), which `antV_apply` has.
- **`ant_aeFol : AeFolH`** (statement unchanged): closed, `Tok.reci Tf c'`; open, refuted (`leaderIs T i` and the
  frozen term give `T = Tf`, two leaders of `Tf`, `snd ≠ i`).
- `AntOpenAt.aeFol`, `.appFol` deleted; `ant_rcLawsC` applies the two proofs (`hdone` from the hooks).

**For helper hh** (the reply reports, `aeRepH`): its premise is now a **quarter** of the pin (`vfQ`); `ant_endRep`
returns the entry's `vfP` (for an append, the other quarter); the reply's pin update needs `antRV`'s half, the
obligation's quarter and `ant_endRep`'s, so call `ant_endRep` inside the report's continuation (`antRV` held, as
`ant_tnRep` does) before rebuilding `antRV`. `ant_endRep`'s `hxy` (`aeOk y → x.2 = some T ∧ aeLow y.1 ≤ x.1`) is where
FC2's reply read enters; nothing else of §12.2 needs it.

### Helper hi (2026-12-01): §12.1 built, the follower's log windows; `logWrite` and `logDel` out of `AntOpenAt`

Branch `hraft-antithesis-h2b-hi/2026-12-01` (from `b546f77e35`, reset onto the lead's `6e694fc563` to reuse hj's `vfP`).
No axiom, `sorry`, premise, `TopLevel*` text, raft, kit, `Sim/` or trusted change; only `TracerStores.lean` and
`SrvLawsLinked.lean` (`examples/antithesis`). The antithesis tree builds on the VM to `TopLevelRobustness` (b6);
`hraft_antithesis_robust_nocrash_of'` prints `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.
- `accOk_logStoreFollower` (from `sim_logStoreFollower`), `accOk_logDeleteV` (from `sim_logDelete_core`, any reported
  `first` and commit: the generalization §12.1 asked for, proved by the core, no `Sim/` statement changed), `FolA`,
  `aStable_fol`; `srvOwn_aeNow`, `ant_winNow` (the window's state now), `ant_vfWin` (the pin through hj's `vfP`),
  `ant_folWin` (the acceptance's read of a follower window); `RepAccVF`, `ant_wrStepF`; `repFits_del`, `cpOk_del`.
- `ant_logFol` (`.fstore`, L1'), `ant_logTrunc` (`.trunc`, L2'); `ant_logWriteLaw` takes no open law; `ant_logDelLaw`
  (the discards and the compaction refuted by N1's `noSnap = false`, L12/L13). `SlHyp` gains `hfl`, `hns`.
- Deleted: `logWinRest`, `logWinRest_logWin`, `ant_logRest`, `AntOpenAt.logWrite`, `AntOpenAt.logDel`.
Rows amended: §12.1.A (L1', L2', L12', L13'). Left in `AntOpenAt`: `rxRep`, `rxTn`, `stWrite`.

### Helper hk (2026-12-01): X1 by design G and X2 built (raft hook class; kits `True`)

Branch `hraft-antithesis-h2b-hk/2026-12-01` (from `18eb8c2ab9`). Design G of §12.3.A fit raft's code at every call site;
no obstacle, §12.3.A's plan built as written but for the points below. Kits discharge every new hook trivially (`tnSt`
default `True`, `tnSt_trivial`); `hraft_robust`, `hraft_nocrash_robust` keep their text and axioms. No axiom, `sorry`,
`TopLevel*` text, trusted, `Sim/` or Go change. Contracts, with Today/With/Why/Risk: the helper's `PACKET.md`.
- Raft (X1): `ElectHooks.tnSt` (`NewRaft`'s caller gives `tnSt i false`); `RNames.cft` and `cftCell r γf` (the flag's
  mirror), `cftH`, `wp_cft_LoadM`/`StoreM`; `mainOwnAt`'s (and `mainOwnAtSt`'s, the leader's `mainRest`'s) slot `∃ b,
  tnSt i b`; `mainOwnAtG` (slot `P`); `mainOwnP F0 s st F` (flag unchanged with `mainOwnAt`, or set as a candidate with
  `mainOwnAtG … (tnSt i true)`), `mainOwnC := mainOwnP false`, `mainOwn := ∃ s st F, mainOwnC …`; `electWhy … b`,
  `winElect` lends the token (`b = true` the transfer disjunct), `winPost`/`setCurrentTerm(.elect)` give it back
  `false`; `tnIn`/`tnOut` in `setState` and `roleLaw` (a change away from `Candidate` takes it to `false`); `timeoutNow`
  (`cftH F` in, `cftH true ∗ mainOwnAtG … (tnSt i true)` out), `processRPC` (post `mainOwnP F …`), `electSelf` (`∀ b`,
  `mainOwnAtG … (tnSt i b) ∗ electWhy … b`), `runCandidate` (pre `mainOwnC s Cand F`: the flag read with the mirror,
  the `defer`'s store with it), `runLeader`/`leaderLoop` (`cftH false`). `respLaw` at `.tn` takes the token at `b` and
  returns it `true` (`tnArg`).
- Raft (X2): `respLaw` is lent main's role quarter (`ghostVar role ¼ st`, `roleW`) and its wand returns it with the
  record's half after the send; `respFire*`/`respSent_pw` carry it (9 `Respond` sites).
- Points the design did not spell out: (1) `leaderLoop`'s invariant is a disjunction, the old one with `cftH false`, or
  *armed* (a TimeoutNow made it a candidate with the flag set: `mainOwnAtG … (tnSt true) ∗ cftH true`, with what the exit
  needs), which exits at the next check (`ileft` at its 20 exits); (2) `runCandidate`'s loop forgets the armed state
  (`∃ F, cftH F`, any token): a TimeoutNow answered inside a round is harmless (the round's `defer` clears the flag);
  (3) `tnIn st := ⌜st = Cand⌝ ∨ ∃ b, tnSt i b` lets the two `setState(Candidate)` sites lend nothing.
- Client (minimal; `tnSt := True` kept): `ant_respLaw` frames the quarter through its wand (and takes `htn`); `ElAt.tn`,
  `ant_roleLaw` gives back `True`; `rcLaws` `+ ⌜∀ b, tnSt (sidOf j) b = True⌝` (for `NewRaft`'s premise);
  `winRes_elect` returns `∃ b, electWhy … b`; `stWinRest` loses its `hk.net.tn i` conjunct (raft no longer cites it; the
  window alone: a superset, which §12.3 deletes). `NetHooks.tn` stays in `reqAnn`, unused by raft.
Open (unchanged): the client's real token (`AntNames.xf`, §12.3) once coordinator-E decides S and S2 (§12.5's (b2)).

### Helper hp (2026-12-01): P5 stopped at the design, an interleaving it misses (nothing built)

Branch `hraft-antithesis-h2b-hp/2026-12-01` (from `b7ae723304`). Before building, ho's P5 (§12.6.1) was checked against
the pinned raft: a TimeoutNow inside a live pre-vote round leaves the round running, and the flagged candidate stores
entries of its term without stepping down (raft.go 1480), so the client's epoch invariant breaks at a log window that
lends no `pvSt`, and the round's `electSelf` is B's transfer election, not a pre-grant one (§12.6.1, "P5 does not fit",
rows P5-O1..O5). Every repair needs relational handler posts keeping main's slot across `processRPC` (O5), which ho's
estimate omits; repair (a) (close the round at `respLaw(.tn)`, cite `b = true` at O4) is ~1-1.5k raft + 0.3-0.5k client,
over this helper's budget, and its TimeoutNow case lands in `stWrite`'s open transfer case (§12.3). No Lean change, no
build; `AntOpenAt.rxPv` stays.

### Helper hq (2026-12-01): repair (a) + P5 stopped at the plan, three more rows (nothing built)

Branch `hraft-antithesis-h2b-hq/2026-12-01` (from `d575e0e010`). Before building repair (a) and ho's P5a-e, each changed
statement was traced to its call sites; three places do not fit as written (§12.6.1, "Repair (a) + P5, the plan checked",
rows P5-G1..G3): the epoch cannot reach the reply's report and back (the wire's annotations are keyed by `NetMsg`, and two
epochs share a request): `NetMsg.pv` needs a ghost epoch (G1); the view's role is synced lazily (`syncRole`), so the
client's epoch invariant must be over raft's role mirror and the send's sync, not the view at the open (G2); the follower
log write cannot refute a live epoch without raft's evidence, and closing at `respLaw(.tn)` comes after the flag store:
close at every `roleLaw` store and keep `flag ⇒ pvSt none` in `cftCell` (G3). Sized 2.1-3.4k with O5, past the stop line;
a two-helper split proposed (raft first, then the wire and the client). No Lean change, no build; `AntOpenAt.rxPv` stays.

### Helper hr (2026-12-01): repair (a) + P5, the raft half built, with G1 (hq's split, part 1)

Branch `hraft-antithesis-h2b-hr/2026-12-01` (from `069f25a297`). Packet (Today/With/Why/Risk) and plan:
`/shared/tmp/zeldovich-proving-3/h2b/hr/{PACKET,PROGRESS}.md`; what was built, with the exact statements: §12.6.1 "Repair (a) +
P5, the raft half built". No axiom, `sorry`, `TopLevel*` text, trusted, `Sim/`, `StepC`, `PState` or Go change; raft hook
class (kits discharge every new hook by `True`: `pvSt_trivial`, `pvOpen_true` inside `roleLaw_trivial`); `hraft_robust`,
`hraft_nocrash_robust` keep their text and axioms.
- G1: `NetMsg.pv c T li lt e` (ghost epoch) everywhere (raft, kits, tracer); `pvP`/`pgAnn`/`pvTally`/`pvQuorum` at `e`.
- P5a-c, G3: `ElectHooks.pvSt`/`pvRd`; the slot `mslot` (`tnSt ∗ pvSt`, closed unless a candidate); `pvOpen` (in `roleLaw`)
  opened at `preElectSelf`; every role store closes the epoch (`tnIn`/`tnOut`); the election window lends it and gives it
  back closed; the follower log windows lend it closed (`winFlight`; `appendEntries` reads the flag with its mirror).
- O5 and the armed loop: the handlers' relational posts (`mainOwnAtV`, `mslotJ`, `mainOwnR`), `runCandidate`'s
  `candPhase`/`candRel`: the pre-vote quorum's election cites `pvQuorum` of the live epoch, or `b = true` after a TimeoutNow
  inside the round (repair (a)); `respLaw(.tn)` unchanged (the epoch is closed at `timeoutNow`'s `setState(Candidate)`).
- Antithesis (minimal): `ElAt.pv`/`.rd` (`True`), `rcLaws` `+ ⌜∀ o, pvSt = True⌝`, `ant_roleLaw` proves `pvOpen` trivially,
  `winRes_elect`/`ant_stElect`/`ant_folWin` follow the windows. One more row, P5-G4 (§12.6.1): an InstallSnapshot of the
  candidate's own term changes the log of a live epoch (snapshots on only; at the antithesis refuted by `noSnap`).
Open for part 2 (the client): the real `pvSt`/`pvRd` (`AntNames` epoch auth), `pvOpen` (G2: over the role mirror and
`beforeSend`'s sync), the send's mint or `dead e` (`pvRd` at `isTransport`, hn's `ant_pvSendF`), `respTok (.pv … e) true :=
tokF pregrant ∨ dead c e`, `ant_stElect` refuting `dead e`, `pvRepH`, and `AntOpenAt.rxPv` deleted.

### Helper hs (2026-12-01): P5's client half stopped at the design, two more rows (nothing built)

Branch `hraft-antithesis-h2b-hs/2026-12-01` (from `1e412060ca`). Before building the client's epochs (hq's split, part 2),
the epoch invariant was traced to what the client owns at the open, the send and every view change (§12.6.1, "The client
half checked against the built raft half", rows P5-G5, P5-G6). P5-G5: `pvOpen` cannot show the role mirror is `Candidate`
(it gets `roleW`, and mirror and role agree only in the `state` cell, unknown to the client's laws); fixes: raft lends the
mirror at the open (raft hook, outside the brief), or a client-only kill path (`roleSI` stores the cell at the first
sync, a sync reading another role kills the live epoch, `ant_stElect` refutes it through the cell). P5-G6: the epoch's
term/log half needs a home beside the view (`nodeInv`) and every view-changing report to keep it, the leader's log store
refuted by the role. With G2's role part (`roleSI` epoch state, `beforeSend` returning its sync's `Q`, `pvLaw`'s sync),
~1.4-2.1k: past the budget. No Lean change, no build; `AntOpenAt.rxPv` stays.

### Helper ht (2026-12-01): the pre-vote path end to end (§12.6.2), and the raft half it needs built

Branch `hraft-antithesis-h2b-ht/2026-12-01` (from `88d3c8dda4`). First the whole pre-vote path as the deployment runs it,
every interleaving a row (§12.6.2: the open O1-O3, the send S1-S6, the wire W1-W4, the tally and election T1-T3, the
interleavings I1-I11), against the client epoch state the lead chose (main's `pvSt` ½, the rest in `roleSI` and
`nodeInv`, the closed counter, the records, the seen counter). Two more misfits, both raft hook class: **P5-G7** the
election's window gave its lent `tnSt`/`pvSt` back twice (`stWinB` held `winRes`'s `winElect` besides `winPost`'s fresh
tokens; unprovable for exclusive tokens), and **P5-G8** the view's `dur` moves only at the made step (`ant_imgLaw`), where
the client held no epoch token, so a log write's made step could not keep the term/log half. Built (raft hook class, kits
unchanged, the antithesis's `pvSt`, `pvRd` still `True`; Today/With/Why/Risk in `/shared/tmp/zeldovich-proving-3/h2b/ht/PACKET.md`):
- P5-G5 fix (a): `pvOpen` takes and gives back `▷ hk.elect.role i stCandidate` at `⊤ \ stateN`; `preElectSelf` opens the
  `state` cell around it (its value `Candidate` by main's role ½).
- P5-G7: `winResB` (`winRes` without `winElect`); `stWinB`'s given-back window is `winResB`; `winResB_back` (and
  `winRes_back` through it); `stWinB_stWin` for ops no election writes; `NewRaft`'s boot rewrite reads `stWinB` directly.
- P5-G8: `iface.pvLend hk i v` (`pvSt i none` at a pending log write, `True` else) in `imgPre (.w op)` and `imgPost (.w op)`;
  `img_open` lends it, `img_openL` (log writes, the token apart), `img_openT` (other writes); the four log commits lend it
  (the follower's from its window's `winFlight`, the leader's from `mainOwnAt`'s slot at `Leader`: `storeLogs_app_win`,
  `storeLogs_cfg_win` take and give back `pvSt i none`; `mainRest_stVpv`; `dispatchLogs`, `appendConfigurationEntry`
  thread it); the antithesis's made step returns it (`ant_imgLaw`).
Left (the client half, §12.6.2's design, ~1.5-2.5k): the epoch ghost and its allocation; `roleSI`'s relations (`c` live
⇒ mirror `Candidate`, seen ⇒ reported `candidate`); `nodeInv`'s `EpOk` over `dur` (the made step reads `pvLend`'s `none`;
`pvOpen` against the crash state); the closes at `roleLaw` and the election (`ant_stElect` refuting `dead e`); the sync's
`seen`/`dead` with `beforeSend.spec` taking `syncStep tc Q`; the send's mint or `dead e`; `respTok … true := tokF pregrant ∨
dead c e`; `ant_pvRep`; `AntOpenAt.rxPv` deleted. `AntOpenAt.rxPv` stays.

### Helper hu (2026-12-01): the pre-vote client half built (§12.6.2), `pvRepH` proved, `AntOpenAt.rxPv` deleted

Branch `hraft-antithesis-h2b-hu/2026-12-01` (from the lead's `db15aaa123`, ht merged). §12.6.2 built as tabled, with the
amendments written first (§12.6.2.A): **P5-G9** (raft hook class, kits unchanged): `pvLend hk i op` keyed on the store
write (`.store`/`.del` lend `pvSt i none`), not on the pending record, which the client's image law cannot tie to the write;
**T2**: the election's `winElect` is taken apart once, in `ant_stBody` (`winRes_elect` returns the window with its election
slot `True`, `winResXE`, and the tokens with their `electWhy`), so the pre-election's epoch stays linked to the live
epoch's token that refutes a closed epoch's grants (a re-opened `winElect` gives a fresh `o`; the window plumbing
`ant_syncWinX`, `ant_winBackX`, `winRes_viewX`, `winRes_roleX` became generic in that slot). Built (Today/With/Why/Risk:
`/shared/tmp/zeldovich-proving-3/h2b/hu/PACKET.md`):
- the epoch ghost: `AntNames.pv/pcl/prd/psn` (allocated at the draw, `antEpG`; the node's quarter into `nodeInv`, the
  rest, `epX`, through `chInit` and `rcInit` to the role invariant and to raft's half, which the per-raft-context step now
  gives `NewRaft`'s caller: `srvLaws`' continuation `rcLaws ∗ pvSt i none`, the `pvSt = True` premise gone; `antSrvLaws.law`
  says `ch.elect.pvSt = pvStA`); `pvSt := pvStA` (½), `pvRd := pvRdA` (persistent record), `deadA`, `seenA`;
- `nodeInv` holds `epN` (¼ and `EpOk` over `dur`), kept by the made step (`ant_imgLaw`: a log write's `pvLend` at `none`,
  any other by `SimC.curTerm`, `epOk_made`); `roleSI` (now over `AntNames`) holds `pvPart` (¼, the counters, the records,
  `PvRel`), carried by every role-invariant step (`pvRel_peek`/`setSync`/`setR`/`pkNone`);
- the role law closes the epoch at every store (`pv_close3`), `pvOpen` closes and opens against the crash state
  (`ant_epAccS`, `pv_open3`);
- the sync: `ant_syncGenE` with the request's record (`roleSI_peek`'s `pkOut`: `Candidate` read or the epoch closed),
  `roleSI_seen` at the finish; `beforeSend.spec` takes `syncStep tc Q`; `pvLaw` is `∃ PQ` (sync for the request's epoch,
  send with `PQ e`), `tracedTransport.RequestPreVote.spec` takes raft's `pvRd`;
- the send (`ant_pvSendF` over `PvSendH`, `pvSendH_of`): the token at a `PvSendOk` view (seen, live: `ant_epRead`'s `EpOk`),
  else `deadA`; the wire `antWaReq (.pv c T li lt e) := isSrv c ∗ ⌜c ≠ j ∧ bounds⌝ ∗ (tokF pvFact ∨ deadA c e)`;
  `respTok (.pv c T _ _ e) true := tokF pregrant ∨ deadA c e`;
- the election (`ant_stElect`, `ant_electQ`, `tokSet_grantsX`, `pv_notDead`): a closed epoch's grant refuted by the live
  epoch's token, then the close (`roleSI_pvClose`) giving `winPost`'s `pvSt i none`;
- `ant_pvRep` (`ant_pvRepK`, `accOk_replyPrevoteW`): the pre-vote's reply report at the frozen view; `AntOpenAt.rxPv` deleted.
Left: none of §12.6.2. `AntOpenAt` keeps `rxTn` and `stWrite` (§12.3's transfer).

### Helper hw (2026-12-01): §12.8 written (S, S2 (b2), `rxTn`, the TimeoutNow token, the transfer's election); the transfer's acceptance built over `XferH`; X3 found

Branch `hraft-antithesis-h2b-hw/2026-12-01` (from `1d061aef5b`). §12.8: the Lean side of S (`syncStep`'s flush between
the read and the report; no caller's spec moves, S-1..S-8), of S2 (b2) (`tnRxLaw` report-free, `tnReplyObl` two nested
reports, B-1..B-5), `rxTn` (a three-state ghost `tnA` of the answered TimeoutNow, `TnR`, the sync's `TnFl`, T-1..T-13,
`RInv`'s `REq` inside a window), the client's token (`AntNames.xf`, XR in `roleSI`, XV in `nodeInv`, K1-K16, the
pre-vote epochs' K12-K14). **Finding X3** (raft hook class, not built: not in this helper's brief): at a TimeoutNow's
answer raft must lend the client its mirror at `Candidate` and the settled cell's `ready` (`tnArg`), else both `rxTn`
and the token's grant are unprovable (the interface lets raft answer at any role, and an observation in progress
cannot be refuted from the parked quarter). Built (no Go, no raft): `XferH` (`TracerStores.lean`), `ant_stElect`'s third
justification (`stElectJ`: `b = true` with `XferH`, `accOk_stableSetElectT` at `Q = []`), `ant_stBody`/`ant_stWriteLaw`
over `XferH`; `stWinRest`, `stWinRest_stWin`, `ant_stRest` deleted; `AntOpenAt.stWrite` narrowed to `AntOpenAt.xfer`.
TopLevelRobustness builds; axioms unchanged. Waits: X3 (the lead's go), then the token (12.8.d) and `XferH`; hv's
retranslation, then 12.8.a/b and `TnRoleH`.

### Helper hy (2026-12-01): §12.8.a and §12.8.b built over hv's retranslation; `TnRoleH` (12.8.c) waits on X3

Branch `hraft-antithesis-h2b-hy/2026-12-01` (from `253fd80c94`, hv merged). The three failing proofs build again; no
caller's spec moved (S-1..S-8, B-1..B-5 hold as tabled):
- **S (12.8.a)**: `syncStep` (`tracer/TracerDefs.lean`) ends, after the peek, in `∃ P', flushArg tc P' ∗ (P' -∗ roleStep1 …)`;
  `Tracer.syncRole`'s proof calls `flushReply` at `dl = false` between `State()` and the compare (`flushReply.spec` a new
  callee). The client's `ant_syncGenE` flushes at `P' := True` for now (`TnFl` comes with 12.8.c); `syncStep_mono`
  carries the flush. `tracedFSM.Apply`'s and `syncRole`'s proof files gain the `Net.NetProtoGS` section variables (the
  linked `wp_flushReply` needs them).
- **S2 (b2) (12.8.b)**: `tnRxLaw` no longer reports (an update, as `rvRxLaw`); `tnReplyObl` and `replyStep`'s TimeoutNow
  disjunct report the receive and then (`∀ r2`, as `Sink.Emit`'s spec composes) the reply; `reportReply` emits both,
  `deliverOne` neither. Client: `tnRepH` takes the wire's fact (`tokF (.fact (tnFact c0 i))`, the delivery keeps it);
  `ant_tnRxLaw` is the set step and the obligation; `ant_tnRep` reports `accOk_recvTimeoutNow` then
  `accOk_replyTimeoutNow` (still over `TnRoleH`).
- `Link.lean` regenerated (`etc/gen-link.py --hraft-ant`). TopLevelRobustness builds; axioms of
  `hraft_antithesis_robust_nocrash_of'` unchanged; `etc/goose.py --check --project dsv-hraft` passes.
- **Not built: 12.8.c** (`tnA`, `TnR`, `TnFl`, `REq` strengthened, `TnRoleH`, `AntOpenAt.rxTn`). Its establishing row T-1
  is `ant_respLaw`'s `.tn` case over raft's X3 (helper hx, not on this base), and `TnR`/`tnA` sit in `roleSI` and the slot
  beside hx's XR/`xf`: building them in parallel would fork `roleSI` and `ant_respLaw`. No row found false; T-1' stays open.

### Helper hx (2026-12-01): X3 built (raft hook class); the client's TimeoutNow token with XR; XV, `XferH` open

Branch `hraft-antithesis-h2b-hx/2026-12-01` (lead's `0a31e1e76e`, hy's §12.8.a-b, merged). §12.8.e has the rows amended.
- **X3** (raft, kits trivial): `tnArg … (.tn c) b := tnSt i b ∗ ▷ role i stCandidate ∗ ▷ ready i`; `respLaw` at
  `(⊤ \ durN) \ stateN`; `core/Crash.lean` `durCore_cellObs` (the cell settled between role changes: main's ½, the cell's ¼
  and the crash state's ¼ exclude an observation's ¼); `core/CrashLaws.lean` `respFire_tn_pw` (opens `srvDurInv` then the
  `state` cell; replaces `respFire_any`/`respFire_any_pw`); `respFire` lifts the law (`fupd_mask_mono`);
  `Raft__timeoutNow` calls it. `tnArg_true` also over `role`/`ready`; `tnArg_step` (unused by the deployment now) kept.
- **The token** (client): `AntNames.xf`, allocated with the epoch names (`EpN` a 5-tuple, `epX` whole at `false`); raft's
  half `xfStA` (`antElect.tnSt`, `ElAt.tn`); the role invariant's half in `pvPart`, with **XR** (`XRel`: `true` → the
  mirror `Candidate`, a sync's window read `Candidate`). K1: `ant_tnGrant` in `ant_respLaw` (X3's mirror and `ready`: `m =
  Candidate`, `p = none`, `PWin` gives the windows' reads), the role invariant reached through the deployment's `tie` hook
  (`tieX`: `tieF ∗ ∃ rc', inv roleRN (roleSI … rc' i)`); K3: the role law (`pvPart_xfOff` before `pv_close3`, which now
  takes a side resource `Q` with `xfQ_pure`/`xfQ_false`); K10: `roleSI_pvClose` takes the window's token back; the
  per-context step gives `NewRaft`'s caller `tnSt i false` (`rcLaws`' `⌜tnSt = True⌝` gone).
- **Open**: XV and K2/K9, so `XferH` (`AntOpenAt.xfer`) stays; 12.8.c (`TnRoleH`, `AntOpenAt.rxTn`) not started. Why
  (§12.8.e): XV in `nodeInv` must be re-proved by every report that changes the view, through the generic report steps.
- Builds: the five targets; axioms of `hraft_robust`, `hraft_nocrash_robust`, `hraft_antithesis_robust_nocrash_of'`
  unchanged (`propext, Classical.choice, Quot.sound, net.http.wp_initialize'`).

### Helper hz (2026-12-01): XV placed, 12.8.c amended (G1, G2 found); G1, half of G2 and the observer's flush step built; `TnRoleH`, `XferH` open

Branch `hraft-antithesis-h2b-hz/2026-12-01` (from hx's `d066588a2a`). §12.8.f has the decisions and rows (written before
building). Found, before building, that 12.8.c does not close as designed:
- **G1** (T-4/T-9): `respLaw`'s parked role ¼ cannot be compared with a sync's peek (only `rc.dur.pw` is tied; `tieX`'s
  role invariant is of some `rc'`), and the mirror is not frozen while an answer waits (the client holds nothing `roleLaw`
  lends). Fix (raft hook class, kits trivial), **built**: the TimeoutNow token comes back with the send (`tnRet`, the
  wand's), the mirror and `ready` at once (`tnArgR`); `core/Defs.lean`, `core/CrashLaws.lean` (`respFire`,
  `respFire_tn_pw`, `respSent_pwX`), `Raft__timeoutNow`; the client keeps raft's token to the send (`ant_respLaw`, for now in
  the wand's closure: `TnR` will park it in `roleSI` while `tnA = some false`, which refutes `roleLaw` at a non-candidate
  store, T-9 R).
- **G2** (T-1/T-13): `REq` at the answer fails inside the first sync window ever (role reported `follower`, mirror
  `Candidate`), and nothing carries T-13's "a sync closed before the set". Fix (tracer proofs, client), **half built**:
  `RInv`'s third clause holds in every window once `sy ≥ 2` (`1 ≤ sy → (pk = none ∨ 2 ≤ sy) → REq`), a closed window marks
  `sy ≥ 2` (`roleSI_syn2`, `synW2`); the TimeoutNow delivery law carries its own sync at the caller's `Q` (tracer
  `RxDefs.tnRxLaw := ∃ Q, □ syncStep tc Q ∗ □ (Q -∗ …)`; `deliverOne` syncs with it, `attDone` in hand), the client's
  `Q := synW2` (`ant_syncLaw2`). **Not built**: the consumer (the `chan` hook at `.tn` carrying `synW2` from the set step to
  `respLaw`, where `REq` gives `r = candidate`).
- **T-8**: the observer's flush gave the client nothing (`Tracer.observe` flushed at `flushArg_true`). **Built** (tracer):
  `obsLaw := □ ∀ …, ∃ P', flushArg tc P' ∗ (P' -∗ roleStep …)`, `observe` flushes with it; the client at `P' := True`.

**Open (in order, sizes from §12.8.f)**: (1) `tnA` (`AntNames.ta`, slot half `taH γ i (taOf E o)` in `slotX`, role half
in `roleSI`), with the flush tokens `fls`/`flo`: a work-in-progress patch of the names, `taOf`/`taOfM`/`taH`, the `slotX`
tie, `epX` and the draw's allocation is `/shared/tmp/zeldovich-proving-3/h2b/hz/tnA-plumbing-wip.patch` (not built; the
role half still to place: `pvPart`'s xf conjunct as `xfA γ i x := ghostVar xf ½ x ∗ tnA γ i` touches only `pvPart_init`,
`_xfOn`, `_xfOff`, `xfQ_*`, `pv_close3`'s `hQ`); the slot steps keeping `taOf` (`taOf_insert_same`; new, close: `none`),
the three that move it (`respLaw`'s answer and send, `ant_endRep` at `.tn` through a premise opening `roleSI`); (2) `TnRel`
in `roleSI` (it needs `p`: a `tnPart γ i r m p pk` conjunct beside `pvPart`, or `pvPart` indexed by `p`) through the ~25
`roleSI` lemmas; (3) `TnFl` in `ant_syncGenE` (the flush always issues the `fls` token, after ending a sent TimeoutNow's
flight as `ant_depFlight`'s sent case does; the sync record's half lent to the flush and returned in `P'`) and the
observer's `P'` (`flo`, the `due` lent); (4) G2's consumer; (5) `TnRoleH` (as a lemma over `roleSI`, `AntOpenAt.rxTn`
deleted); (6) XV's mirror and `XferH` (M-1..M-9). ~2k in all: two or three helpers.

Builds: the five targets at each commit (b2, b3, b5; `final` at the head); axioms of `hraft_robust`,
`hraft_nocrash_robust`, `hraft_antithesis_robust_nocrash_of'` unchanged (`propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`). `AntOpenAt` keeps `rxTn` and `xfer`.

### Helper ia (2026-12-01): §12.8.f items 1-5 built, `TnRoleH` proved, `AntOpenAt.rxTn` deleted; three rows amended

Branch `hraft-antithesis-h2b-ia/2026-12-01` (from hz's `61d7004894`, with hz's WIP patch applied and finished). §12.8.g
has the amended rows (written with the build) and the row table over `TnRel`. Built (client-side only; no raft, tracer,
Go, `Code/`, statement or trusted change):
- (1) the answered TimeoutNow `tnA` tied to the slot (`taOf E o`, with its channel; `slotX`'s half, `roleSI`'s `tnPart`
  the other; every slot step keeps it, the answer, the send and the flight's end move it), allocated at the draw (`epX`,
  `antEpG`, `srvSlot_init`); raft's TimeoutNow half parked under `AntNames.xo` (§12.8.g row T-1/T-2);
- (2) `TnRel` through every `roleSI` lemma (`tnPart_mono`, `tnRel_*`);
- (3) the flushes: `ant_flushTa` (any flusher whose `P'` the role invariant gives), `roleSI_fsFlush` in `ant_syncGenE`
  (`P' := flTok (γ.fls i)`), `roleSI_foFlush` in `ant_obsLaw` (`P' := ⌜k ≠ 1⌝ ∨ flTok (γ.flo i)`), the permits
  (§12.8.g row T-6/T-7/T-8; the deployment's `due` hook carries the observer's);
- (4) G2's consumer: the TimeoutNow's `chan` (`antChan … γd`) carries `synW2` (`chX`), from `ant_tnRxLaw`'s sync to
  `ant_tnGrant`;
- (5) `ant_tnRoleH` (`TnRoleH` from the slot and `roleSI`), used by `ant_tnRep` (which also ends `tnA`, `ant_endRepG`);
  `AntOpenAt.rxTn` deleted. `AntOpenAt` keeps `xfer` only.

Open: item 6 (XV's mirror, `XferH`, `AntOpenAt.xfer`), §12.8.f M-1..M-9, the mirror's `roleSI` half beside `xo` in
`tnPart`. Builds: TopLevelRobustness (`b3`), then the five targets (`final`); axioms of `hraft_antithesis_robust_nocrash_of'`
unchanged (`propext, Classical.choice, Quot.sound, net.http.wp_initialize'`).

### Helper ib (2026-12-01): XV's mirror built, `XferH` proved, `AntOpenAt` empty; `hraft_antithesis_robust_nocrash` with no hypothesis

Branch `hraft-antithesis-h2b-ib/2026-12-01` (from ia's `22ee5f90ba`). §12.8.h has the amended rows (written before the
build's last fixes) and the row table over `XvRel`. Built (client-side only, `examples/antithesis/`: no raft, tracer,
Go, `Code/`, `Sim/`, trusted or statement change; the spec file untouched):
- the mirror `xvH γ i (xfer, tnIn)` (`AntNames.xm`, allocated with the epoch names: `epX = epXR ∗` the report state's
  half, `ant_chInit` puts it in `antRV`); the generic report steps keep it (`hxt` by `rfl`), the moving sites use the
  `X` variants (`antV_reportKeepLX`/`KeepX`, `RepAccVX`, `ant_wrStepX`) and update both halves (`roleSI_xm*`);
- the token's half moved from `pvPart` to `tnPart` (`xvP`, `XvRel`); `pv_close3` loses its side condition;
- the received TimeoutNow `rd` (`AntNames.rd`) with the obligation's idle token deposited (`ant_tnRcvG`,
  `roleSI_tnRcv`, `roleSI_taEnd`; `ant_endRepG` takes a frame `Z`);
- `XferH` restated (the token, the mirror, the deposit receipt lent) and proved, `ant_xferH`; `RepAccVF` lends the
  receipt (`dep`);
- `AntOpenAt`, `antOpenLaws`, `hraft_antithesis_robust_nocrash_of'` removed; `antSrvLaws_holds : antSrvLaws.law`;
  `TopLevelRobustness.lean`: `theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`, axioms
  `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

Open: the TCB collection (the lead's). Builds: TopLevelRobustness (`b3`), the five targets (`final`).

## 9. Open items (lead, 2026-11-30), for whoever continues

- (helper ib, 2026-12-01) §12.8.h: XV's mirror built (M-1..M-9), `XferH` proved (`ant_xferH`), `AntOpenAt` empty and
  removed with `antOpenLaws` and `hraft_antithesis_robust_nocrash_of'`; `hraft_antithesis_robust_nocrash` proved with no
  hypothesis. Rows amended: the token's half in `tnPart` (XV across parts), `rd` with the idle token deposited (TI/M-6:
  the receive of this flight), `XferH` over the mirror and the deposit receipt (M-8). Open: the TCB collection (lead).

- (helper ia, 2026-12-01) §12.8.g: hz's items 1-5 built; `TnRoleH` proved (`ant_tnRoleH`), `AntOpenAt.rxTn` deleted.
  Rows T-1/T-2 (the parked token keyed on `AntNames.xo`, not `tnA`: a reply can be reported before raft's send wand),
  T-2 (`tnA` carries its channel), T-6/T-7/T-8 (flush permits, `fls`/`flo` at `0`/`1`/`2`) amended. Open: item 6, XV's
  mirror and `XferH` (`AntOpenAt.xfer`), §12.8.f M-1..M-9.

- (helper hz, 2026-12-01) §12.8.f: XV placed (a mirror of the view's `xfer`/`tnIn` in the report state and `roleSI`;
  K2, K9 amended, M-1..M-9); 12.8.c's T-4/T-9 (G1) and T-1/T-13 (G2) do not hold as designed. Built: G1 (raft hook class:
  the TimeoutNow token returned at the send), G2's first half (`REq` once a window closed; the delivery law's own sync),
  the observer's flush step (tracer `obsLaw`). Open: `tnA` and its slot tie (WIP patch in hz's scratch), `TnRel`, `TnFl`,
  G2's consumer, `TnRoleH`, XV's mirror, `XferH` (§8 "Helper hz", ~2k).

- (helper hx, 2026-12-01) X3 built; the TimeoutNow token `xf` with XR, K1 (via the `tie` hook, `tieX`), K3, K10 built
  (§12.8.e). Open: XV's placement (every view-changing report re-proves `nodeInv`: thread an `xfer`-preservation premise
  through the generic report steps, or keep a mirror of `xfer` beside `xf` updated by the clearing reports and the reply),
  then K2 (rests on 12.8.c's `TnR`, or `TnRoleH` strengthened to `tnIn ∨ xfer` at the reply), K9 = `XferH`, deleting
  `AntOpenAt.xfer`; 12.8.c on top (the `tnA` deposit at T-1 goes in `ant_tnGrant`'s place in `ant_respLaw`).

- (helper hy, 2026-12-01) §12.8.a (`syncStep`'s flush, the client at `P' := True`) and §12.8.b (S2 (b2)) built; the three
  tracer proofs build. Open: 12.8.c (`TnRoleH`, `AntOpenAt.rxTn`), to build on hx's X3 and `ant_respLaw(.tn)`: T-1 deposits
  `tnA := some false` there; then `TnFl` replaces `P' := True` in `ant_syncGenE`, and the observer's flush takes `tnFlushed`.

- (helper hw, 2026-12-01) §12.8 designed; the transfer's election proved over `XferH` (`AntOpenAt.stWrite` → `.xfer`). Open:
  `rxTn` and `xfer`, both needing raft's **X3** (the TimeoutNow's answer lent the mirror at `Candidate` and `ready`) and,
  for `rxTn`, hv's retranslation (S's flush in `syncRole`, (b2)'s receive in `reportReply`).

- (helper hu, 2026-12-01) §12.6.2's client half built and `pvRepH` proved: `AntOpenAt.rxPv` deleted (§8 "Helper hu"), with
  P5-G9 (raft hook class: `pvLend` over the store write) and the election's justification taken apart once (§12.6.2.A).
  `AntOpenAt` keeps `rxTn`, `stWrite`.

### Helper hv (2026-12-01): races S and S2 fixed in the tracer's Go (approved), tests, the 60-run batch, `wrap.go`

Branch `hraft-antithesis-h2b-hv/2026-12-01` (from `db15aaa123`). Coordinator-E approved both fixes (#68 comment
7304636748). Go only, translation regenerated, no Lean touched (§12.7):
- S: `syncRole` reads the role, flushes the answered reply, reports the role, all under `roleMu` (`roleMu` → `replyMu`).
- S2 (b2): `deliverOne` no longer reports a TimeoutNow's receive; `reportReply` reports receive then reply under `replyMu`.
- `tracer/races_test.go`: five tests, three of which fail on the old tracer; `check`'s race fixtures unchanged and passing.
- 60 runs (`ANT_VERIFIED=1`, as H2's rerun), 1,161,249 events: live checker 60/60, porcupine 60/60, TLC 60/60 ACCEPTED;
  309 TimeoutNow receives, each just before its reply.
- Antithesis's `wrap.go` @ `abcc6e40`: S2 exactly (receive at the transport, 436-439, before the handoff, 447); S in shape
  at `attach` (199) and the snapshot sink's `Close` (370-371, flush-then-read off main), not at the sends or `Apply`
  (which report no role there).
- Lean to adapt (the lead, later): the proofs of `syncRole`, `reportReply`, `deliverOne` (bodies changed), and with
  `syncRole.spec`'s flush and the TimeoutNow reply's two reports their callers (§12.7).

### Helper ib (2026-12-01): XV's mirror built, `XferH` proved, `AntOpenAt` empty; `hraft_antithesis_robust_nocrash` with no hypothesis

Branch `hraft-antithesis-h2b-ib/2026-12-01` (from ia's `22ee5f90ba`). §12.8.h has the amended rows (written before the
build's last fixes) and the row table over `XvRel`. Built (client-side only, `examples/antithesis/`: no raft, tracer,
Go, `Code/`, `Sim/`, trusted or statement change; the spec file untouched):
- the mirror `xvH γ i (xfer, tnIn)` (`AntNames.xm`, allocated with the epoch names: `epX = epXR ∗` the report state's
  half, `ant_chInit` puts it in `antRV`); the generic report steps keep it (`hxt` by `rfl`), the moving sites use the
  `X` variants (`antV_reportKeepLX`/`KeepX`, `RepAccVX`, `ant_wrStepX`) and update both halves (`roleSI_xm*`);
- the token's half moved from `pvPart` to `tnPart` (`xvP`, `XvRel`); `pv_close3` loses its side condition;
- the received TimeoutNow `rd` (`AntNames.rd`) with the obligation's idle token deposited (`ant_tnRcvG`,
  `roleSI_tnRcv`, `roleSI_taEnd`; `ant_endRepG` takes a frame `Z`);
- `XferH` restated (the token, the mirror, the deposit receipt lent) and proved, `ant_xferH`; `RepAccVF` lends the
  receipt (`dep`);
- `AntOpenAt`, `antOpenLaws`, `hraft_antithesis_robust_nocrash_of'` removed; `antSrvLaws_holds : antSrvLaws.law`;
  `TopLevelRobustness.lean`: `theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`, axioms
  `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

Open: the TCB collection (the lead's). Builds: TopLevelRobustness (`b3`), the five targets (`final`).

## 9. Open items (lead, 2026-11-30), for whoever continues

- (helper hv, 2026-12-01) Races S and S2 fixed in the tracer's Go (approved, #68 7304636748; §0, §12.7): `syncRole` read/flush/report under `roleMu`; a TimeoutNow's receive reported with its reply (b2). Tests, translation regenerated, 60-run batch all accepted (live, porcupine, TLC). Open for the lead: adapt the Lean proofs the new bodies break (§12.7, "What the regenerated translation breaks"); then `rxTn` and §12.3's `stWrite` over S/S2's order.
- (helper hs, 2026-12-01) P5's client half stopped at the design (§12.6.1 rows P5-G5, P5-G6): the open cannot see the role mirror (raft lends it at `pvOpen`, or the client's kill path through a stored `state` cell), and the epoch's term/log invariant needs a half beside the view in `nodeInv`, kept by every view-changing report (the leader's log store refuted by the role). ~1.4-2.1k with G2's role part; decide G5(a) (raft hook) vs (b) (client) and split. `AntOpenAt.rxPv` stays.
- (helper ht, 2026-12-01) §12.6.2: the pre-vote path end to end, every row closed with two more raft rows (P5-G7 the election's window gave its lent tokens twice; P5-G8 the made step saw no epoch). Built the raft half: (a) (`pvOpen` with the mirror), G7 (`stWinB` over `winResB`), G8 (`pvLend` in `imgPre`/`imgPost`, the leader writers lend their closed slot). Left: the client half (~1.5-2.5k, §8 Helper ht). `AntOpenAt.rxPv` stays.
- (helper hr, 2026-12-01) Repair (a) + P5, the raft half built with G1 (§8 "Helper hr", §12.6.1 "Repair (a) + P5, the raft half built"): `NetMsg.pv … e`, `pvSt`/`pvRd`/`pvOpen`, G3 (every role store closes the epoch, the follower log windows lend it closed), O5's relational handler posts and the armed `runCandidate` loop; kits trivial, the antithesis `pvSt`, `pvRd := True`. Open: the client half (part 2: P5d-e's client side, G2, `pvRepH`, `rxPv`); P5-G4 (installs with snapshots on).
- (helper hq, 2026-12-01) Repair (a) + P5 stopped at the plan (§12.6.1 rows P5-G1..G3): the wire needs a ghost epoch in `NetMsg.pv` (G1), the client's epoch invariant must use the role mirror and `beforeSend`'s sync (G2), the epoch closes at every `roleLaw` store with `flag ⇒ pvSt none` in `cftCell` and the follower log windows lend it (G3). 2.1-3.4k in all: split raft (P5a-c, G3, O5, armed loop; client `pvSt := True`) from the wire and client (G1, P5d-e, G2, `pvRepH`).
- (helper hp, 2026-12-01) P5 (§12.6.1, ho's epochs) stopped before building: a TimeoutNow inside a live pre-vote round (the flagged candidate stores without stepping down) breaks the epoch invariant at the log windows; rows P5-O1..O5 and repairs (a)/(b) in §12.6.1 ("P5 does not fit"). Next: the lead decides (a) (relational handler posts O5, the armed `runCandidate` loop, `respLaw(.tn)` closing the round), ~1.5-2k in all.
- (helper hk, 2026-12-01) X1 by design G and X2 built (§8 "Helper hk"): raft's `tnSt` token (main's slot, the flag's mirror `cftH`, `mainOwnP`/`mainOwnC`, relational `processRPC`/`timeoutNow`, `setState`/`roleLaw` take it to `false`, the election window lends it), `respLaw` returns it `true` at `.tn` and parks the role quarter to the send; kits `True`, antithesis `tnSt := True` for now. Left for §12.3: the client's `xf` token and `ant_stXfer` (after coordinator-E on S/S2).
- (helper hi, 2026-12-01) §12.1 built (§8 "Helper hi"): `AntOpenAt.logWrite` and `.logDel` discharged (`ant_logWriteLaw`, `ant_logDelLaw`), `logWinRest` deleted; the follower windows read the view's flight through hj's `vfP`; nothing left of §12.1.
### Helper hh (2026-12-01): FC2's reply read built; the append's and the vote's reply reports proved, `rxRep` narrowed

Branch `hraft-antithesis-h2b-hh/2026-12-01` (from the lead's `b546f77e35`, the lead's `6e694fc563` merged: hj). Plan and
packet: `/shared/tmp/zeldovich-proving-3/h2b/hh/{PROGRESS,PACKET}.md`. No axiom, `sorry`, premise, `TopLevel*` text, raft
(`core/`, `iface/`), kit or trusted change; every file changed is under `examples/antithesis` (the tracer's Lean specs
included). The antithesis tree builds on the VM to `TopLevelRobustness`; `hraft_antithesis_robust_nocrash_of'` prints
`propext, Classical.choice, Quot.sound, net.http.wp_initialize'`. Case table: §12.6.

**Built.**
- **FC2's read** (§12.2 F-11, F-12): `replyStep t tc …` names the read's bound before the kind switch (tracer.go reads
  `CommitIndex()` first): `∃ k, (⌜k = 0⌝ ∨ attS t tc ∗ cidxLb tc.rc k) ∗ ∀ c, cidxProv c -∗ ⌜k ≤ c⌝ -∗ …`; `attS` (`Attach`
  has run at some names of `attached`: the flight cell is inside `isTracer`, so it cannot name `isTracer`'s), `isTracer_att`;
  `reportReply` passes the bound to `commitIndex`; `deliverOne` takes `attDone` (`deliver` has it from `await`);
  `aeReplyResp` names `k` (`min lci (prev+|ents|)` for a success, from raft's bound through `tieCF`); `aeFlightStep` takes `attS`.
- **The wire** (`antWaAe`, `antWaReq` over the protocol's names: `antWa γ γg j`): an append carries its sender's leader
  token and `leaderIs`, `aePrev` (under `noSnap`) and `snd ≠ j` (rb's `lateCommit_or_covered` reads them at the reply); hj's
  leader token and `snd ≠ j` are in it; a vote request carries `li < 2^63` (the reply's event).
- **`RxRep.lean`**: `ant_viewImg` (I1/I2: the view's stores are the frozen record's image), `ant_repRec` (a follower commit's
  `done`: this flight's, or a closed entry with D3's record and FC2's bound), `ae_reply_facts`, `dur_facts`, `vote_facts`,
  `ant_repCommit` (the commit's case: `0`, a reported `c' ≥ c`, a leader commit with its acks, this flight's follower
  commit), the acceptances by case (`RWhy`, `SWhy`, `accOk_replyAppendOkW`, `accOk_replyAppendFailW`, `accOk_replyVoteW`),
  `antV_reportLF` (the view's flight pin lent), **`ant_aeRep`** (`aeRepH`) and **`ant_rvRep`** (`rvRepH`).

**`AntOpenAt.rxRep` deleted**, replaced by three narrower fields:
- `rxHb : antLawCtx ⊢ AeHbAckH ac i`: a heartbeat-shaped append (`prev = 0`, no entries, `lci = 0`) answered with success
  acknowledges index `0` (`gprot.ackIs i T 0`). Raft's `aeResp` allows `⌜isHb⌝` instead of `ackIs` (`processHeartbeat`'s
  disjunct); the tracer passes heartbeats through the consumer (`SetHeartbeatHandler` not passed on), where `appendEntries`
  does ack. Fix: raft's consumer path (`aeRpcP`) gives `ackIs` always (hook class), or a lemma that `appendEntries` acks.
- `rxFailMoved : sim_replyAppendFailMoved.law`: `Sim`'s law of an append's failure reply whose commit moved (a leader
  commit of the replier not yet reported: a stale leader's append reaching a leader of a later term that has committed and
  not yet sent or applied it). The binding accepts it (`LateCommit`, B 406-407); `sim_replyAppendFail.law` states only the
  unmoved case. A `Sim/Commit.lean`-level proof, as `sim_replyVoteMoved`'s (a `Sim` contract: not mine to add).
- `rxPv : antLawCtx ⊢ pvRepH …`: the pre-vote's reply report. `sim_replyPrevote.law` needs `c ∈ σ.srvs` (no fact of a
  pre-vote request reaches the replier: the wire's pre-vote annotation is `True`), and for a grant `upToDate li lt` against
  the log and the pre-grant token (`PvTok`), which neither `respFreshImg (.pv …)` nor the wire give (raft's `respFresh`
  for a pre-vote says nothing of the log).

### Helper hm (2026-12-01): row R9 proved, `AntOpenAt.rxFailMoved` deleted

Branch `hraft-antithesis-h2b-hm/2026-12-01` (from the lead's `8781ffdcc7`). Plan: `/shared/tmp/zeldovich-proving-3/h2b/hm/`.
`sim_replyAppendFailMoved.law` (hh's statement in `RxRep.lean`, unchanged) checked against the binding first (B 388-390:
the refused vote's arm, `commitMove`, then `Replied`; §12.6 "R9 checked against the binding") and proved as
`HraftSim.sim_replyAppendFailMoved_ok` (new `Sim/FailMoved.lean`, defs tier, ~150 lines): `C.sim_replyVoteMoved`'s
refused case (`ledCommit_true`, `track_commit` at `σ.C.take cm`, `commit_post`) at `V' = upd V i {flight := none}`, the
nodes from `sim_pend` on the replied state (`C.sim_replyAppendFail`'s `Replied`). `RxRep.lean`'s
`sim_replyAppendFailMoved_holds` restates it; `SrvLawsLinked.lean` passes it to `ant_aeRep`; the field
`AntOpenAt.rxFailMoved` is deleted. No existing `Sim/` statement, axiom, `sorry`, premise, `TopLevel*` text, raft or kit
change. Left in `AntOpenAt`: `rxHb` (R7), `rxPv` (R11), `rxTn`, `stWrite`.

### Helper ib (2026-12-01): XV's mirror built, `XferH` proved, `AntOpenAt` empty; `hraft_antithesis_robust_nocrash` with no hypothesis

Branch `hraft-antithesis-h2b-ib/2026-12-01` (from ia's `22ee5f90ba`). §12.8.h has the amended rows (written before the
build's last fixes) and the row table over `XvRel`. Built (client-side only, `examples/antithesis/`: no raft, tracer,
Go, `Code/`, `Sim/`, trusted or statement change; the spec file untouched):
- the mirror `xvH γ i (xfer, tnIn)` (`AntNames.xm`, allocated with the epoch names: `epX = epXR ∗` the report state's
  half, `ant_chInit` puts it in `antRV`); the generic report steps keep it (`hxt` by `rfl`), the moving sites use the
  `X` variants (`antV_reportKeepLX`/`KeepX`, `RepAccVX`, `ant_wrStepX`) and update both halves (`roleSI_xm*`);
- the token's half moved from `pvPart` to `tnPart` (`xvP`, `XvRel`); `pv_close3` loses its side condition;
- the received TimeoutNow `rd` (`AntNames.rd`) with the obligation's idle token deposited (`ant_tnRcvG`,
  `roleSI_tnRcv`, `roleSI_taEnd`; `ant_endRepG` takes a frame `Z`);
- `XferH` restated (the token, the mirror, the deposit receipt lent) and proved, `ant_xferH`; `RepAccVF` lends the
  receipt (`dep`);
- `AntOpenAt`, `antOpenLaws`, `hraft_antithesis_robust_nocrash_of'` removed; `antSrvLaws_holds : antSrvLaws.law`;
  `TopLevelRobustness.lean`: `theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`, axioms
  `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

Open: the TCB collection (the lead's). Builds: TopLevelRobustness (`b3`), the five targets (`final`).

## 9. Open items (lead, 2026-11-30), for whoever continues

- (helper hm, 2026-12-01) Row R9 proved: `sim_replyAppendFailMoved.law` (`Sim/FailMoved.lean`'s `sim_replyAppendFailMoved_ok`), `AntOpenAt.rxFailMoved` deleted (§8 "Helper hm", §12.6). Open of hh's three: `rxHb` (R7), `rxPv` (R11).
### Helper hl (2026-12-01): R7 closed by a raft hook (`NetHooks.hb`, `ChanAnn.hb`); R11's design, not built (needs a `Sim` law and an election hook)

Branch `hraft-antithesis-h2b-hl/2026-12-01` (from the lead's `8781ffdcc7`). Packet:
`/shared/tmp/zeldovich-proving-3/h2b/hl/PACKET.md` (Today/With/Why/Risk). Case table: §12.6.1. No axiom, `sorry`,
premise, `TopLevel*` text, `Sim`, kit or trusted change. Built on the VM: raft's `Link`, snapstore's `Link`, hraftnet's
`Link` and `TopLevelRobustness`, antithesis `TopLevelRobustness`; `hraft_robust`, `hraft_nocrash_robust` and
`hraft_antithesis_robust_nocrash_of'` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

**R7 (`rxHb`) built.** The `isHb` disjunct of an AppendEntries success is the heartbeat handler's (`processHeartbeat`), never
`appendEntries`' (its only success `Respond` gives `ackIs`). Raft hook class (kits `True`):
- `NetHooks.hb : Prop := True`; `ChanAnn.hb : Prop := True` (7th field): `raftAnn` `hk.net.hb`, `hbAnn` `True` (so
  `hbAnn_trivial` stays `rfl`), `antWa` `True`;
- `aeRespQ`'s `aeResp` at `ca.hb ∧ isHb …` (`aeFail` unchanged); `aeRespP_intro`'s premise likewise; `processHeartbeat`
  gives `True ∧ isHb`; `appendEntries` unchanged; `aeResp_hb_mono` (weakening), used by hraftnet's `RaftRPC.AppendEntries`;
- the antithesis's hooks `hb := False` (the tracer registers no heartbeat handler); `aeReplyResp` takes raft's answer at
  `(raftAnn …).hb ∧ isHb` and gives back the wire's `aeResp` (the flight step stays generic in `wa`); `ant_aeRep` takes
  `hhb : tc.rc.hk.net.hb = False` and refutes the disjunct. **`AeHbAckH` and `AntOpenAt.rxHb` deleted.**

**R11 (`rxPv`) not built** (§12.6.1, P1-P5): a grant's reply must give the wire's pre-grant token, which
`sim_replyPrevote` mints only given `PvTok` (the request's fact, or the candidate past `T`); the binding adds the
pre-vote's fact at its send only for a sender reported `candidate` at `T = currentTerm + 1` with its log's last entry, and
`sim_sendPrevote.law` exports no token. Closing it needs (a) a `Sim` law `sim_sendPrevote` with the token, (b) a raft
election hook giving `preElectSelf`'s sending goroutine the candidacy facts or the term moved (as `ElectHooks.led` for
TimeoutNow), (c) the tracer's `ant_pvSend` minting the fact and the wire carrying it, and the raft side P1-P4
(`NetMsg.pv c T li lt`, `pvReq` with the fields, `respFreshS`/`respFreshImg (.pv …)` with `s.term ≤ T ∧ upToDate li lt
s.log` on a grant, `isTransport`'s pre-vote premise `isSrv γ c ∗ ⌜c ≠ j⌝`). P1-P4 alone close only the refusals; hl
left them unbuilt (a ~25-file `NetMsg` change overlapping hk's `respLaw`/`requestPreVote` edits).
Left in `AntOpenAt`: `rxFailMoved` (hm), `rxPv`, `rxTn`, `stWrite`.

### Helper hn (2026-12-01): R11's P5, the pre-vote send's token (client and `Sim` side; no raft change)

Branch `hraft-antithesis-h2b-hn/2026-12-01` (from the lead's `5e99903b43`). Packet:
`/shared/tmp/zeldovich-proving-3/h2b/hn/PACKET.md`. Table and statement: §12.6.1, "R11's P5". No axiom, `sorry`, premise,
`TopLevel*` text, raft (`core/`, `iface/`), kit or trusted change; no existing `Sim/` statement changed. Built on the VM:
antithesis `TopLevelRobustness`, `Sim.SendPrevote`, `TracerPv`; `hraft_antithesis_robust_nocrash_of'` prints `propext,
Classical.choice, Quot.sound, net.http.wp_initialize'`.
- `TokOk`'s `prevote` arm (was `False`): `m ∈ msgs ∨ m.term ≤ currentTerm[m.src]` (= `PvTok`); `tokOk_step`/`tokOk_gc`
  extended (`isGarbage_prevote_true` moved from `Sim/Commit.lean` to `Sim/Step.lean`), so `tok_stable` holds unchanged.
- `Sim/SendPrevote.lean` (defs): `PvSendOk`, `sim_sendPrevoteF.law` and its proof `sim_sendPrevoteF_ok` (the send mints
  `TokOk (.fact (pvFactOf i T li lt))` at a view `PvSendOk`), `tokOk_pv` (that token is `PvTok`).
- `TracerPv.lean` (linking: imports `TracerTx`; `etc/tier-linking.txt`): `accOk_sendPrevoteF`, `PvSendH` (what raft must
  give the sending goroutine), `ant_pvSendF` (`ant_pvSend` over `PvSendH`, minting the token for the sender).
Not built: the wire (`antWaReq (.pv …)`) cannot carry the token while the kit's `NetMsg.pv c T` has no `li lt` (P4), and
`pvLaw`'s send premise has no `PvSendH`; an abandoned round's late send (S4/S5) has no token. `AntOpenAt.rxPv` stays.

### Helper ho (2026-12-01): R11's P1-P4 built on raft (raft hook class; kits trivial); P5's raft hook designed

Branch `hraft-antithesis-h2b-ho/2026-12-01` (from `ff63133ab1`, hn's `506653e73c` merged). Packet (Today/With/Why/Risk):
`/shared/tmp/zeldovich-proving-3/h2b/ho/PACKET.md`. Rows: §12.6.1 "R11's P1-P4, built; P5's raft hook, designed". No
axiom, `sorry`, `TopLevel*` text, trusted, `Sim/` or Go change; `hraft_robust`, `hraft_nocrash_robust`,
`hraft_antithesis_robust_nocrash_of'` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`. Built on
the VM: raft's `Link`, snapstore's `Link`, hraftnet's `Link` and `TopLevelRobustness`, antithesis `TopLevelRobustness`.
- Raft: `NetMsg.pv c T li lt`; `pvReq` pins the fields; `respFreshS`/`respFreshImg`'s `.pv` grant `term ≤ T ∧ upToDate li
  lt log` (`requestPreVote` carries its checks to the grant); `isTransport`'s pre-vote premise `⌜c = i ∧ j ≠ i⌝ ∗ isSrv γ c`
  (`preElectSelf`); `pvP`/`pgAnn` annotate `∃ li lt`.
- Kits: `pvReqW v c T li lt`, `raftSvc`'s pre-vote `∃ li lt`; the transports ignore the new premise.
- Antithesis: the tracer's `RequestPreVote`/`pvLaw` pass P1/P2 to the wire (`antWaReq (.pv c T li lt) := isSrv γg c ∗ ⌜c ≠
  j⌝`, `ant_pvSend`, `ant_pvSendF`); `pvRepH` takes the received request's wire annotation. `respTok`'s `.pv` arity.
Not built: P5's raft hook (§12.6.1's P5a-e: a pre-election epoch token `pvSt` in `mainOwnAt`, opened at `preElectSelf`,
closed at `roleLaw`/term windows, the epoch at the send and the tally; est. raft 0.5-0.8k, client 0.3-0.5k), so `pvRepH`'s
grant case and `AntOpenAt.rxPv` stay open.

### Helper ib (2026-12-01): XV's mirror built, `XferH` proved, `AntOpenAt` empty; `hraft_antithesis_robust_nocrash` with no hypothesis

Branch `hraft-antithesis-h2b-ib/2026-12-01` (from ia's `22ee5f90ba`). §12.8.h has the amended rows (written before the
build's last fixes) and the row table over `XvRel`. Built (client-side only, `examples/antithesis/`: no raft, tracer,
Go, `Code/`, `Sim/`, trusted or statement change; the spec file untouched):
- the mirror `xvH γ i (xfer, tnIn)` (`AntNames.xm`, allocated with the epoch names: `epX = epXR ∗` the report state's
  half, `ant_chInit` puts it in `antRV`); the generic report steps keep it (`hxt` by `rfl`), the moving sites use the
  `X` variants (`antV_reportKeepLX`/`KeepX`, `RepAccVX`, `ant_wrStepX`) and update both halves (`roleSI_xm*`);
- the token's half moved from `pvPart` to `tnPart` (`xvP`, `XvRel`); `pv_close3` loses its side condition;
- the received TimeoutNow `rd` (`AntNames.rd`) with the obligation's idle token deposited (`ant_tnRcvG`,
  `roleSI_tnRcv`, `roleSI_taEnd`; `ant_endRepG` takes a frame `Z`);
- `XferH` restated (the token, the mirror, the deposit receipt lent) and proved, `ant_xferH`; `RepAccVF` lends the
  receipt (`dep`);
- `AntOpenAt`, `antOpenLaws`, `hraft_antithesis_robust_nocrash_of'` removed; `antSrvLaws_holds : antSrvLaws.law`;
  `TopLevelRobustness.lean`: `theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`, axioms
  `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

Open: the TCB collection (the lead's). Builds: TopLevelRobustness (`b3`), the five targets (`final`).

## 9. Open items (lead, 2026-11-30), for whoever continues

- (helper ho, 2026-12-01) R11's P1-P4 built on raft (§8 "Helper ho", §12.6.1): `NetMsg.pv c T li lt`, the grant's freshness `term ≤ T ∧ upToDate`, the sender premise `c = i`, `isSrv c`, `j ≠ i` carried by the wire to `pvRepH`. Open: P5's raft hook (pre-election epochs, §12.6.1 P5a-e: `PvSendH` is unprovable at a late send, so the wire needs `token ∨ dead e`), then `pvRepH`'s grant and `rxPv`.
- (helper hn, 2026-12-01) R11's P5 client/`Sim` side built (§8 "Helper hn", §12.6.1 "R11's P5"): `TokOk`'s pre-vote arm (`PvTok`), `sim_sendPrevoteF_ok`, `accOk_sendPrevoteF`, `ant_pvSendF` over `PvSendH` (raft's hypothesis, stated). Open for raft: `PvSendH` at `preElectSelf`'s sends (current round only), `NetMsg.pv c T li lt` (P4) so `antWaReq` carries the token, the abandoned-round case (S4/S5) in the wire's annotation; then `rxPv`.

- (helper hl, 2026-12-01) R7 built (§8 "Helper hl", §12.6.1): `NetHooks.hb`/`ChanAnn.hb` (kits `True`, antithesis `False`); `AntOpenAt.rxHb` and `AeHbAckH` deleted, axioms unchanged. R11 (`rxPv`) designed, not built: needs a `Sim` law exporting the pre-vote request's fact token at the send, an election hook for `preElectSelf`'s sender, and the raft-side `NetMsg.pv c T li lt` freshness (P1-P5 of §12.6.1).

- (helper hh, 2026-12-01) FC2's reply read built (the read's bound through `replyStep`); `AntOpenAt.rxRep` deleted: the append's and the vote's reply reports proved (`RxRep.lean`, §8 "Helper hh", §12.6). Open: `rxHb` (a heartbeat-shaped success's `ackIs`: raft's `aeResp` `isHb` disjunct), `rxFailMoved` (`sim_replyAppendFailMoved.law`, a `Sim` law), `rxPv` (the pre-vote reply: no request fact, the grant's up-to-date check).
- (helper hf, 2026-12-01) X1 stopped at the design (§12.3.A): S2, a binding gap (a TimeoutNow received before raft's own candidacy is credited to it; the later transfer election is REJECTED, `check/testdata/races/gen-s2.py`), makes the transfer's election and X1's client grant false as things stand: coordinator-E decides the fix (candidate: `role candidate` never consumes `tn`); then X1 by design G (`respLaw(.tn)` returns `tnSt true`, the flag's mirror, relational `processRPC`/`timeoutNow`, ~0.7-0.9k) and X2.
- (helper hc, 2026-12-01) Raft's hook items F1, N1, FC1, FC2 of §12.0 built (`5782e4f7c7`, `a0d19cb5e7`, `7869b899fe`, `5ad94b60e6`; §8 "Helper hc"; kits `True`, axioms unchanged). Left for the client: `AntNames.tieC` set by the per-context step, and the reply's commit read under raft's bound (`replyStep`/obligations, `reportReply` passes `k` to `commitIndex`); `done` as `ha`'s persistent fragment.
- (helper fg, 2026-11-30) `rx`: ff's fix built (`49554ffc40`, `flushSent`); the interface audit, (d), (b), (e), (f) left (§8 "Helper fg"; handed off).
- (helper ff, 2026-11-30) `rx`: fe's fix built (`K` lent `cellR none`, `9ae89ed3b4`). Open: `flushArg`'s sent case can be taken twice per flight (gap and fix in "Helper ff": the sent case keeps `cellR (some γi)` until the producer's token is back), then (d), (b), (e), (f).

Raft side (proof-internal, the approved hook class; no statement text change):
- hook R9 call sites (helper im2, branch `hraft-antithesis-h2b-im/2026-11-30`: raft does not build there until done);
- ~~requests read-only in `rpcP`/`aeRpcP`/`isRpcP` (`p ↦□ rq`)~~ done (helper rx);
- ~~`runFSM`'s non-`ConfigurationStore` branch~~ done (helper rx: `batchLe`, `tfsm_fsmNotBatching`);
- ~~the role readable at any report point~~ done (helper rx: mirror `rc.hk.elect.role`, `roleLaw`, `State()`'s third form; helper ty: `syncLaw` over the peek);
- ~~`durLb` on every reported commit, in `cidxProv`~~ done (helper rx);
- ~~the follower's ack before `setCommitIndex` (sd finding 1)~~ done (helper rx: `cidxWhy` carries `ackIs`); `lci < c` in `replyAppendOk`'s leader-commit case (sd finding 2): stated as the needed fact, a replication invariant ("Helper rx" 5b), not proved; sized by helper rn (below): 2-3k lines in general (the follower's failure analysis needs a compaction-frontier/`lastSnapshotIndex` coupling raft lacks, the leader's snapshot branch `ErrLogNotFound`, `aeReq` the receiver), ~1-1.5k with a `noSnap` hook (proposal B): **lead's decision**. Lead chose A; helper rr (below) worked A out and stopped over the bound: rn's `ownLC` is not stable (needs a snapshot time-stamp, `lcW`, and `cidxWhy`'s leader case a snapshot), and A has a second missing coupling (the replicator's `lastIndex ≤ |llog T|` for the snapshot branch: `getLastLog` gives the replicator no facts); A ≈ 3.3-4.2k, B (with `lcW`) ≈ 1.3-1.6k: **lead's decision again**. **Done by route B (coordinator's decision), helper rb (below)**: raft proves `lci < c ∨ (c ≤ lci ∧ c ≤ prev + |ents|)` under the hook `noSnap` (`Proto/LateCommit.lean`'s `lateCommit_or_covered`); the Report proof still has to carry the request's `aePrev` from the sender's `aeLaw` through the wire annotation to the reply and apply it.
Pure/protocol: `tok_stable.law` with the corrected ack meaning, `Tok.cidx`/`Tok.rec`, `NodeV.xfer`/`tnIn`, the copy count's Iris part, the fixed-configuration invariant (helper sf, in progress).

- ~~the follower's ack before `setCommitIndex` (sd finding 1)~~ done (helper rx: `cidxWhy` carries `ackIs`); `lci < c` in `replyAppendOk`'s leader-commit case (sd finding 2): stated as the needed fact, a replication invariant ("Helper rx" 5b), not proved.
Pure/protocol: ~~`tok_stable.law`, `Tok.cidx`/`Tok.recd`~~ (helper sf); ~~`Tok.cidx` minted, the committing `accOk`s, `NodeV.xfer`/`tnIn`~~ (helper sg); left: the copy count's Iris part and its step law `cp_step.law` (helper sg: pure interface only), ~~the fixed-configuration invariant and the leader's self-ack as raft-side invariants on `σ`~~ done (helper fx: `gprot.GX`, `AccOk`'s `RunInv`; the deployment's start must allocate with `cfgFixed = true` and give `AntCtx.fixed`), sd's finding 2 (rx's 5b).
Tracer: `deliver`/`deliverOne`/`Transport` (unblocked: requests are read-only, helper rx), the store wrappers and `beforeWrite` (after R9), the laws `txLaws`/`syncLaw`/`applyLaw`/`obsLaw`/`bootLaw` discharged from `Proto/` once the σ link is complete; `repFits` of every report and the sink counter's bound.

Tracer: ~~`deliver`/`deliverOne`/`Transport`~~, ~~the store wrappers and `beforeWrite`~~ done (helper ty), ~~the log store's `DeleteRange`, `isLogStoreH` of the traced log store~~ done (helper ls: the three `isLogStoreH` gaps closed raft-side; the copy ticket needs no tracer change); the laws `rxLaws`/`stWriteLaw`/`logWriteLaw`/`logDelLaw`, the laws `txLaws`/`syncLaw`/`applyLaw`/`obsLaw`/`bootLaw` discharged from `Proto/` once the σ link is complete; `repFits` of every report and the sink counter's bound.
Tracer laws (helper tv): the per-node invariant `antRV` (role reported, no write announced, arm slot, view tokens), the
write step `antV_write` (arm slot fixed: `slotQ`/`armRec`), `ant_roleLaw`, `ant_syncLaw` but its leader case; left: raft's
state at the report point (window against the image, `roleW` against the mirror, the election's state at `Leader`,
no `Shutdown` in `obsLaw`), the stores' own-ghost (replies, boot), the FSM position ghost: "Helper tv".
Tracer laws (helper rw): `obsArg` excludes `Shutdown` (raft), `ant_obsLaw` (but its leader case), the window's state
against the view client-side (`ant_winView`, the deployment keeps raft's crash token); left: the role protocol (raft's
exclusive role piece in the windows, a client sync record), then `LeadAcc` and the store laws; terms/indices below
`2^63` for the value-carrying reports (gprot from receipts): "Helper rw". Helper rp: the role protocol done (deposit of the
window's role quarter between its sync and its report, `roleSI`; raft lends the cell's half at the peek; `NewRaft`
non-nil), the window's state below `2^62`; left: the role facts per write kind in `winRole`, `LeadAcc` (raft must say no
role change since the candidacy's election write), an adopted term's bound: "Helper rp". Helper rl: ~~the role facts per write kind~~ (`winRoleOk`, `ant_syncWin`/`ant_winWithdraw`), ~~an adopted term's
bound~~ (`termOk_lt`); `LeadAcc` sized, a decision (three routes): "Helper rl".
Tracer laws (helper dl): ~~the sink counter's bound~~ (receipts, `antR`), the generic report step (`ant_emitStep(S)`),
`repFits_of` (sizes), the `rpc.fail` laws (over `repFits`) done; left: the view-raft coupling in the report state (every
other law), the boot path, and `repFits`' three inputs (peer `id = j`, the batch bound in `aeReq`/log windows, a command
data bound): "Helper dl". **repFits' inputs done (helper rf)**: the fail and role reports fit (`AntSizes`); the
other reports' fit from rf's lemmas when their laws are discharged (a receive's sender name needs the wire `wa` to
say `snd` is a server).
Then: the server program (`Server`/`server`), the deployment's start (the kits' `HK` with `n0 = n`, `antInv`'s allocation from `sim_init`), `Proof/.../antithesis/TopLevelRobustness.lean`.
  The start's protocols' part is done (helper mg, below: `antPre_start` at the start, `ant_draw_deploy` with `⧗ 2`); open: who draws (the start has no receipt: `collShare`'s `P.G` cannot come from the start), the admin's context over a fixed configuration (`γsOk`'s `cfgFixed = false`), the traced world's `RaftRPC` service in the clients' `kitSS` ("Helper mg", items 1-4).

Tracer laws (helper sr): the deployment's wire `antWa` (`LawCh.wa`), `rvLaw`/`pvLaw`/`tnLaw` whole over `antSCV`
(`ant_rvLaw`, `ant_pvLaw`, `ant_tnLaw`; the four fail laws `ant_failLawsV`), the TimeoutNow and pre-vote returns with no
hypothesis, the rest over `RvSendH`/`RvRetH`/`PvSendH`/`TnSendH` (own requests `c = i`, fields below `2^63`, the
election's vote fact and the leader's `Tok.leader` recorded, pre-vote on iff the checker's); left: `aeLaw` (its return
needs the kit transport to carry `aeFail`: finding; its send the commit record `Tok.recd`), `rxLaws` (the flight
design), `applyLaw`/`bootLaw` (`srvLaws` must fix `rc.fsmOwn`/`ownL`/`ownS` to `rcOf`'s, with client ghosts):
"Helper sr". Helper fs: `applyLaw` needs raft's `Restore` row under `noSnap = false` and a monotone commit-index bound
(`idx ≤ c`) besides the flight/`LeadAcc`/`aeLaw` tokens; `bootLaw` needs `InmemStore.FirstIndex` exact at the bootstrap
(`first = 1`), a boot ticket, a `bootDep` registration path (`readyNew` for `Sim/Mono`'s steps): "Helper fs" (stopped over
the bound, nothing built but `server.lean`'s fix).

Then: ~~the server program (`Server`/`server`)~~ done (helper sv, below: over hypotheses `srvLaws`, the arm `srvArm`, the draw claim), the deployment's start (the kits' `HK` with `n0 = n`, `antInv`'s allocation from `sim_init`, the draw invariant `antDraw` and the machines' claims, `srvArm` and `srvLaws` discharged), `Proof/.../antithesis/TopLevelRobustness.lean`.
  ~~The deployment's start, `srvArm`, `TopLevelRobustness.lean`'s composition~~ done (helper tp, below): `hraft_antithesis_robust_nocrash_of (HL : antSrvLaws.law)`; **left: `antSrvLaws.law`** (the tracer's caller laws but raft's image law, at the start's choices `antT`; helpers rw, rf), then the one-line theorem and its TCB collection. **Helper lw (below): `antSrvLaws.law` from `antOpenLaws`** (`antSrvLaws_of`; left: `LeadAcc`, `RvSendH`/`RvRetH`/`PvSendH`/`TnSendH`, `aeLaw`, `rxLaws`, `applyLaw`, ~~`bootLaw`~~ (done, helper bt, below), the store laws (helper sl, below: done but at `stWinRest`, the election's and the own vote's writes, and `logWinRest`, the follower's append; `logDel` open)), `hraft_antithesis_robust_nocrash_of'`.
  The start's protocols' part is done (helper mg, below: `antPre_start` at the start, `ant_draw_deploy` with `⧗ 2`); ~~open: who draws, the admin's context over a fixed configuration, the traced world's `RaftRPC` service in the clients' `kitSS` ("Helper mg", items 1-4)~~ done (helper sv, below).

Helper fl: `rx` and the follower windows stopped at the design: the reply's freshness needs three raft contract changes
(the response channel spsc, `respLaw` lent the whole main view, the answer made inside the send) and a Perennial namespace
change or redesign for the third: "Helper fl", packet `/shared/tmp/i68h2/fl/PACKET.md`; **lead decision**.

Helper ci: the monotone commit-index bound done (`cidxLb`, `isFSM`'s `cLb`, `CommitIndex()`'s `k ≤ c`, `applyLaw`
takes `k ≤ c`): "Helper ci".
Helper ae: `aeLaw` proved over one hypothesis (`ant_aeLaw` over `AeSendH`: the tracer's `Tok.leader i T`, `Tok.term i T`
and `Tok.recd T lci` for a request raft sends); the kit transport carries `aeFail`; `isTransport`'s AppendEntries carries
the sender's premise (own request, `j ≠ i`, `leaderIs`, `lci`'s `cidxProv`); `AntOpenAt.ae` → `aeSend`; `rx`, `apply` not
started (sized): "Helper ae". Helper ap: `isFSM`'s `Restore` row under `noSnap = false` done (raft's two callers show it from `snapNone`); the
monotone commit-index bound sized at 0.9-1.3k raft-side (the leader's commit step needs the commitment's index monotone
with a main-goroutine lower bound tied to `s.cidx`, and a `commitCh` predicate), so stopped; `applyLaw` waits on it
("Helper ap").

Helper la: ~~`PvSendH`~~ (raft's `pvOwn` transport premise, `rc.pvd = !preVote` in the per-context premise); `LeadAcc`,
`TnSendH`, `RvSendH` analysed: each needs a raft export (routes and sizes in "Helper la").
Helper mx: `AeSendH`'s `Tok.recd` proved from `lci`'s provenance but the follower case (`ant_aeWhy`: `0`, a leader commit
of `T' ≤ T` by its quorum's acks, boot refuted); `AeSendH` keeps `Tok.leader`/`Tok.term` (lb's); the follower case is the
open field `aeFol` (`AeFolH`, "Helper mx").
Helper fo: `aeFol` narrowed, not discharged: the Sim side is done (sf's `cidxRec`; a new token `Tok.reci`, minted by
the follower's success reply, `accOk_replyAppendOk`), raft bounds the follower request's term (`Tf ≤ T`); left is
carrying the reply's `Tok.reci Tf c'` to the send, which is `rx`'s flight invariant ("Helper fo").
Helper fa: ~~`applyLaw`~~ discharged (`ant_applyLaw`) but the follower case, `AntOpenAt.appFol` (`AppFolH`, the
flight design's); the FSM position ghost `appH` built ("Helper fa").
Helper ev: ~~`RvSendH`~~ (raft carries the election's tokens: the window given back, `stWinB`); the store law's election
and own-vote windows proved (`ant_stElect`, pre-vote off or a pre-election won); `stWinRest` is now only the
leadership transfer's election (needs the view's `xfer`: `rxLaws`/the flight design) ("Helper ev").

- (helper lc, 2026-11-30) `lead`: the raft side is built (§8 "Helper lc"); the client's `LeadAcc` is open (plan
  `/shared/tmp/i68h2/lc/PROGRESS.md`; the registration window relies on the first boot, H4 must revisit).
- (helper lcc, 2026-11-30) `lead`: the crash-state read is built (`ant_ldrPeek`, raft's `ran` hook and quorum in
  `ldrFacts`, §8 "Helper lcc"); the registration window is now closed by `ran`, not the first boot; left: the
  client's role protocol and `LeadAcc` over it (plan `/shared/tmp/i68h2/lcc/PROGRESS.md`), then `tnSend`.
- (helper rxa, 2026-11-30) `rx`: the deployment's tie is real (`γt`, set to raft's `rc.dur.pw` by the per-context
  step) and the flusher's receive lemma with the producer's token is built; the flight invariant, the deposit, the
  idle cell and the reports are not (§8 "Helper rxa", plan `/shared/tmp/i68h2/rxa/PROGRESS.md`).
- (helper rxb, 2026-11-30) `rx`: the idle cell (step 6) is built: the delivery laws take the idle token
  `flightR null`, the deliverer holds it across deliveries in its token `dlTok` (a tracer ghost records whether the idle
  cell's token was taken), `flushReply` takes `dl`. Steps 3b, 2, 4, 5, 7 left (§8 "Helper rxb", plan
  `/shared/tmp/i68h2/rxb/PROGRESS.md`).
- (helper rxc, 2026-11-30) `rx`: step 3b is built (`flushReply` takes the flusher's step `flushArg tc P'`); a gap
  found: a writer flushing at the idle cell the deliverer has taken holds nothing that refutes a sent answer, so the
  set needs a deployment step before step 2 (§8 "Helper rxc", plan `/shared/tmp/i68h2/rxc/PROGRESS.md`).
- (helper lcd, 2026-11-30) ~~`lead`~~: proved (`ant_leadObs`, `ant_leadSync`), out of `antOpenLaws` (§8 "Helper lcd");
  the registration window closed by `ran` (no H4 item). Left: `tnSend` (routes in §8 "Helper lcd").
- (helper tn, 2026-11-30) ~~`tnSend`~~: discharged by raft's hook `led` (§8 "Helper tn"); `TnSendH` deleted, out of
  `antOpenLaws`. Left in `antOpenLaws`: `aeSend`, `aeFol`, `rx`, `appFol`, the store laws' windows.
- (helper af, 2026-11-30) ~~`aeSend`~~: discharged by design F (§8 "Helper af"): raft's `led i s.term` exact (the role
  law's second part lent `srvV`), `isTransport`'s `AppendEntries` takes `led i T`; the term token minted at the send's
  report; `AeSendH` deleted, out of `antOpenLaws`. Left in `antOpenLaws`: `aeFol`, `rx`, `appFol`, the store laws' windows.
- (helper rxd, 2026-11-30) `rx`: rxc's gap is fixed (the null cell's token `cellR`, the delivery laws' set step
  `rxSet`); a second gap found: `done` names no channel, so raft may carry a stale `done` (kept after an error answer)
  on a later channel of a request with the same contents; proposed: `done` (and `ChanAnn.resp`) take the channel's spsc names
  (**lead's decision**; §8 "Helper rxd", plan `/shared/tmp/i68h2/rxd/PROGRESS.md`). Steps 2, 4, 5, 7 left.
- (helper mz, 2026-11-30) lcd and rxd merged (`872630f8be`, built). `respLaw`'s wand now takes the `done` back at an error
  (option (b), `cf7e230906`). Found: (b) alone leaves a stale `done`. Through a stale `chan` (an error answered before
  `respLaw`), raft can fire two `respLaw`s and swap the `done`s. Under (b) the client needs epoch history and a
  frozen-forever flag; under (a) (`done` names `γc`) a per-channel invariant suffices. Recommended: (a)
  (**decided: (a)**, not yet built; §8 "Helper mz"). Then steps 2, 4, 5, 7.
- (helper da, 2026-11-30) Hook class (a) built (`8de70db2aa`): `done` and `ChanAnn.resp` name the response channel's
  spsc names; option (b) reverted. All hraft and antithesis targets built, same axioms (§8 "Helper da"). Steps 2, 4, 5,
  7 left (the flight invariant can now be per channel).
- (helper fv, 2026-11-30) Steps 2, 4-5, 7 not built: found that the deposit through `beforeWrite` (`flushArg tc dep`)
  leaves `[report, commit]` uncovered (the store law gives the window's `pw½` back with `Wl op` at the report; the image
  step is at the inner store's commit), and that the freeze's witness must sit in `lkC`, not `antRV`. Proposed (A) the inner
  store's window family a deposit receipt, swapped back at the commit by the wrapper's AU, and (P) a dur pin in `lkC`
  carried by `ar`/`cl` (**lead's decision**; §8 "Helper fv", plan `/shared/tmp/i68h2/fv/PROGRESS.md`).
- (helper fw, 2026-11-30) (A) built (`e243c6decd`: the stores' inner family and `commitLaw`, the identity at the deployment).
  (P) not built: the commit law must give raft its window back at its update's opening, before the image step, so a
  `respLaw` between the two is not refutable by any client resource (§8 "Helper fw"). Proposed: raft lends its `pw` half to
  the image law at a write's step (`imgPre`/`imgPost`, R9 class, ~0.1-0.15k), the flight state in `lkC`; (A), (P) and the
  deposit then unneeded (**lead's decision**).
- (helper fz, 2026-11-30) R9's lend built: raft lends `rc.dur.pw` whole at all eight `.w` image steps (`LastVoteCand`,
  `NewRaft`'s pre write included). Residual: a `respLaw` and its wand both between a writer's flush and its image step leave
  nothing the step sees (the reply then reported stale); proposed: the window's `pw` half deposited at the flush and given
  back to raft through `imgPost`, raft lending its own half at the step (**lead's decision**; §8 "Helper fz").
- (helper fy, 2026-11-30) The deposit design checked window by window (§8 "Helper fy", a table): closed for the
  `winRes` windows and `NewRaft`'s pre write, **not for `LastVoteCand`** (no `pw` half at `some`: an answer made and sent
  between the flush and the step leaves no trace, the step moves `sc`). Proposed: raft sets `pw := some (.vote c li lt)` for
  that write too and its window lends the half (R9 class, ~60-100 lines); kits stay mechanical with a hook `img.wb` for the
  window's `pw` half given back. Nothing built (**lead's decision**). Then built (`777699b6f9`, the lead's go): the
  raft side in a quarter form (`pwW`, hook `wb`), `LastVoteCand` lending `pw` at `some (.vote …)`; the table's rows all
  closed. Client side left: the deposit slot and receipt (`antWb`), the wrappers' deposit, the flight state, step 7.
- (helper fc, 2026-11-30) The deposit slot and receipt built (`3c702e9659`: `AntNames.dep`, `depSlot` in `lkC`, `antWb`,
  `ant_imgLaw` redeems it, `ant_deposit`). Stopped at a gap: `flushArg`'s flight conjunct (`∀ γi`) gives no evidence that
  `γi` is the channel of the client's outstanding answer, so a sent answer on another channel can be neither handed out nor
  refuted. Proposed: the in-flight cell holds the client's channel token (`cellR : Option SpscNames → IProp`), lent to
  `flushArg`; and the tie's name in `AntNames` so `lkC` can name it (**lead's decision**; §8 "Helper fc").
- (helper fd, 2026-11-30) fc's fixes built (`adbea4915d`: `cellR : Option SpscNames → IProp`, lent to `flushArg`'s flight
  conjunct; `13f4c89f05`: `AntNames.tie`, owned through `antSrvPkg` → `chInit` → `rcInit`, `γt` gone). Stopped at a gap: the
  set step's channel is not known fresh, so a stale `chan` of an error-answered flight can answer a later flight on the
  same names. Proposed: `rxSet` lent `spscConsumer γc []`, the flight's end gives the client `spscConsumer γi [v]`, `lkC`
  keeps the used channels' (**lead's decision**; §8 "Helper fd"). (b), (d), (e), (f) left.
- (helper ha, 2026-12-01) (d) and (b) built (`4e2d00e6b2`; §8 "Helper ha"): `srvSlot` with the freeze, `ant_respLaw`,
  `ant_flushDep`, the arm reading its receipt; §11 rows K2, K7, D3, E5/F amended; §12 D1-D3 and (e)'s set/end lemmas left.
- (helper he, 2026-12-01) D1, D2 (as a pin in `antRV`), D3, FC2's tie and (e)'s deliveries built (`b67bc382f6`; §8
  "Helper he"); `rx` narrowed to `rxRep` (the append's, vote's and pre-vote's reply reports) and `rxTn` (`TnRoleH`, the
  TimeoutNow reply's `tnIn → candidate`, waiting on S and X2); FC2's reply read not built (plan in §8); §11 C2, §12.0 D2
  amended.
- (helper hj, 2026-12-01) §12.2 built (§8 "Helper hj"): `AeFolH`, `AppFolH` proved (`FolRec.lean`), `aeFol`/`appFol` out of
  `AntOpenAt`; the open entry's `vfP` (pin quarter, sender's leader token, `snd ≠ i`; §12.2 rows P-1..P-9); `aeRepH`'s
  pin is a quarter, `ant_endRep` returns the other (hh).

### Helper sf (2026-11-30): the tokens' stability, the commit tokens

Branch `hraft-antithesis-h2b-sf/2026-11-30` (`290c3c0c00`, `20b4012b26`); `Sim/Mono.lean` new; `Sim/Defs`, `Step`, `Eval`,
`Commit`, `Logs`, `Role`, `Rpc`, `Stores`, `Sync`, `Laws`, `Proto/Countable`, `Proto/Laws` changed. Defs tier, VM-built with
the antithesis `Link`, no axiom, no `sorry`.

**`tok_stable.law` was false** (the ack token). An ack's meaning was "in `msgs`, or its leader's commit index past it and
every leadership of the leader at the ack's term or later over". When `GC` drops the ack and its leader is later
re-elected, `BecomeLeader` records a leadership at the leader's own term, which is never over, so the meaning fails.
The new meaning is: the ack's leadership `⟨dst, T⟩` is recorded, and either the ack is in `msgs` or `D` holds. `D` is:
the leader is past `T`, its commit index is past the ack, the commit is recorded at a term within the leader's term
(`RecI`), and each of its leaderships at `T` or later is over or has the commit recorded at that term. `D` is stable
under every step that is not a `boot`. `GC` gives it from two new `SimC` invariants:
- `cidxRec`: every node's commit index is recorded (`RecI`) at a term within its term. Each commit step records its
  commit at the commit's term: the leader commit's entry term or the follower's request term. That term is at most
  the node's term (`commit_post`'s new premise; `leader_le_cur`).
- `curTerm`: an announced write does not lower the term.

The leadership clause is minted at `sim_replyAppendOk`. That law has a **new premise, `⟨nameOf src, T⟩ ∈ S.leaders`**:
the sender's `Tok.leader`, carried by the request's annotation (`/shared/tmp/i68h2/sf/SHARED.md`). `sendAppend`'s
`LedOk` case used to get a contradiction from the old meaning's "over". It now gets `RecOk` from `D`.

**Proved.**
- `tok_stable_holds` (`Sim/Mono.lean`). `BMono` is the monotonicity of `State.bind` on a report that is not a `boot`:
  facts, votes, leaders and ready nodes grow; terms and commit indexes rise; a new leader record is at least at its
  node's term. It is proved per operation, through a computation without unfolding its join points (`OkP`,
  `extract_lets` for `logDelete`'s `let mut`). `StepMono` adds `chain` and `termLen` (`TLGrows`, `termFn_with_grows`).
  `tokOk_step` and `tokOk_gc` complete it.
- `simLaws : SimLaws` with no hypothesis (`Proto/Laws.lean`).
- `Tok.cidx n c` (`commitIndex[n] ≥ c`) and `Tok.recd T c` (`over T ∨ RecI S T c`). Both are stable and kept by `GC`.
  (`Tok.rec` would clash with the recursor's name.)
- `accOk_replyVote`, `accOk_replyAppendFail`, `accOk_replyPrevote`: the law's `cm ≤ S.commitIndex[k]!` is discharged
  from `Tok.cidx`.
- `accOk_sendAppend`: takes and mints `Tok.recd T lci`. `sim_sendAppend.law` now also accepts `S.over T` as its
  commit premise, which is the token's other half.

**Not done (left for the next helper).**
1. Minting `Tok.cidx` after a moved commit. The laws `replyVoteMoved`, `replyAppendOk` (moved) and `fsmApply` should
   conclude `TokOk S' (.cidx (nameOf i) c)`. Each leaves the commit index at `c` or above: `commit_post`'s `hciK`.
   After an unmoved report the token already held stays, by `tok_stable`.
2. `accOk` for `replyAppendOk`, `fsmApply` and `replyVoteMoved`. Their commit premise has three cases (seen /
   follower / `LedOk`), so they need a case parameter and the ack tokens of a quorum. Also not written: `AStable`
   lemmas for the new `accOk`s' protocol premises.
3. The view fields `NodeV.xfer` and `NodeV.tnIn` (item 3): not started. They change every law's view update.
4. The copy count's Iris part (item 4): not started. `accOk_recvAppend` still takes `hcp`.
5. sd's finding 3, the fixed-configuration invariant (item 5): not started.

### Helper rn (2026-11-30): sd's finding 2, sized, not proved

Branch `hraft-antithesis-h2b-rn/2026-11-30`, notes only; `/shared/tmp/i68h2/rn/SHARED.md` has the proposal in full.
**The fact** (gprot vocabulary): `ownLC γ j T c := durLb γ j c ∗ ∃ T' k p, ⌜T' < T ∧ c ≤ k⌝ ∗ leaderIs γ T' j ∗
commitIs γ T' k p`, and the delivered append's `prevLb γ j T prev ents lci := □ ∀ c, ownLC γ j T c -∗ |={↑gprotN}=>
⌜c ≤ lci → c ≤ prev + |ents|⌝` with `⌜j ≠ snd⌝` (`aeReq` gains the receiver, as `isReq` has). **Discharge**: the
Report proof splits `cidxProv`'s leader case at `T'` on `lci < c` (third disjunct, as today) or `c ≤ lci`: `T' ≠ T`
(`leaderIs` agreement and `j ≠ snd`), so `ownLC` holds and `prevLb` gives the second disjunct; `sim_replyAppendOk`
is unchanged.
**Why not 0.5-1k.** (1) The replicator invariant `nextOk v := □ ∀ c, ownLC γ j T c -∗ |={…}=> ⌜c < v⌝` in `nextHalf`
(init from a new law `ownLC → c ≤ len0 T`, ICommits+ILC+ILeaders; kept by `updateLastAppended`, the pipeline, the
failure branch, the snapshot branch). (2) The failure response must carry `c < prev ∧ c ≤ LastLog` for every
`ownLC` `c`: every failing branch of the follower's prev check must be refuted at `prev ≤ dur.1`; the store-miss
branch (`prev >` the `lastSnapshotIndex` cell, entry absent) needs "compaction frontier ≤ the cell", which
`lastLockInv` does not have (and an install can lower the cell). (3) The leader's snapshot branch needs
`setupAppendEntries` to say `ErrLogNotFound` and the compaction window's `latLb` to bound `meta.Index`. (4) `aeReq`
(receiver, `prevLb`) and `aeResp` (`prev`, failure fact) change in both kits' transports and the tracer's. Total
2-3k over ~20 files. **Proposal B**: a client hook `noSnap` (the snapshot store's latest index stays 0) makes (2)'s
coupling and (3) unnecessary (~1-1.5k); H2's `InmemSnapshotStore` already has "no snapshot" as its invariant.

### Helper sg (2026-11-30): the moved commit's token, the committing `accOk`s, the TimeoutNow view, the copy count's interface

Branch `hraft-antithesis-h2b-sg/2026-11-30`; `Sim/Defs`, `Step`, `Eval`, `Rpc`, `Stores`, `Role`, `Logs`, `Commit`, `Sync`,
`Laws`, `Proto/Countable`, `Proto/Defs`, `Proto/Laws` changed. Defs tier, VM-built with the antithesis `Link`, no axiom, no
`sorry`.

**Item 1 (sf's 1): `Tok.cidx` minted.** `sim_replyAppendOk`, `sim_fsmApply` and `sim_replyVoteMoved` conclude
`TokOk S' (.cidx (nameOf i) c)` (`tokCidx_of`: the commit index after the step is `c` when it moved, its old value
`≥ c` when not).

**Item 2 (sf's 2): the committing `accOk`s** (`Proto/Laws.lean`). The commit's case is a parameter, `CommitWhy`:
`seen` (the node's `Tok.cidx`), `follower` (pure facts of the flight), `leader T Q` (`Tok.leader` of `T` and the ack
tokens of a quorum `Q : List (SID × Nat)`, each with the index it acknowledged; `ledToks`, `LedA`, `ledOk_of`).
`accOk_replyAppendOk` (mints the ack and `Tok.cidx`; the leader case takes `lci < c`, sd's finding 2, and `T ≤` the
node's term as pure premises), `accOk_fsmApply` (mints `Tok.cidx`; the follower case also takes `hLC`, the binding's
`LedCommit` false: item 5), `accOk_replyVoteLed`, `accOk_replyPrevoteLed` (a vote or pre-vote reply with a leader
commit: the proof splits on the commit having moved, `sim_replyVoteMoved` or the unmoved law, and gets `Tok.cidx`
from `tok_stable` when not; a reply with a seen commit is `accOk_replyVote`/`accOk_replyPrevote`). Their protocol
premises are `AStableT` (`aStable_replyOk`, `aStable_apply`, `aStable_replyLed`; `LedA.growsH`).

**Item 3: the view's TimeoutNow state.** `NodeV.xfer` (the binding's `transfer`) and `NodeV.tnIn` (membership in
`tn`), defaults `false`; `Sim.own : OwnOk S σ V` ties them (`OwnOk.keep`, `OwnOk.views`, `OwnOk.set`). The laws whose
step moves them now update the view: `sim_roleOther` (`roleV v r`: follower clears `xfer`; candidate sets it to
`xfer || tnIn` and clears `tnIn`), `sim_roleLeader` and `sim_stableSetAdopt` (`xfer := false`), `sim_stableSetElect`
(`xfer := false`; its premise `S.transfer[k]! = true` is now `(V i).xfer = true`), `sim_noStep` (an `rpc.recv` of a
TimeoutNow sets `tnIn`), `sim_replyTimeoutNow` (`xfer := xfer || tnIn`, `tnIn := false`; premise `(V i).tnIn = true →
role = candidate` in place of `nameOf i ∈ S.tn → …`). `sim_boot` takes `(V i).tnIn = false` (a node reports no
TimeoutNow before its boot). The proofs: `Sim.retn` (`Sim` at the state with the old `transfer`/`tn`, then the views'
TimeoutNow state moved) and `sim_postV`; every other law keeps `own` (`NodeEq`/`NodeEqP`/`NodeEqC`/`LogStep` gained
`transfer`). `Proto`: `accOk_roleOther`, `accOk_stableSetAdopt`, `accOk_roleLeader`, `accOk_fail` re-stated; new
`accOk_stableSetElect` (with `aStable_elect`), `accOk_recvTimeoutNow`, `accOk_replyTimeoutNow`.

**Item 4: the copy count, its pure interface only** (`Proto/Laws.lean`). Tickets `(j, m, id)` of a ghost map `Cm`;
`cpN`, `CopyOk S Cm` (the tickets of `m` to `j` at most `Count(done[j], m)` with `m` a fact, or `j` past `m`'s term);
`copy_hcp` (a ticket gives `sim_recvAppend.law`'s premise) and `accOkC_recvAppend` (the receive's acceptance with
the ticket in place of `hcp`). **Not done:** the Iris part (the invariant's `Cm` with `CopyOk`, deposits carrying a
ticket: shown at a receive, surrendered at a reply; the send's answer minting one, an exclusive part of `ansDep`)
and the step law `cp_step.law` (stated, not proved: `done` is written only by `Replied`'s bump and decrement and by
`GC`, which drops a counted copy only of a term its node left, `gc_keeps_counted`; it needs `BMono` extended with
`ns.done = s.done` and `repliedDone` evaluated).

**Item 5: sd's finding 3, not a consequence of `PInv`/`IKinds`.** In `fsmApply`'s follower arm with the binding's
`LedCommit(n, c)` true, the binding records the commit at the entry's term `te` (`ledRec`), which `Sim.termLen`,
`commit_post` and `lc_ok` need covered by a recorded commit `σ.commits T0 k p` with `T0 ≤ te`; there may be none (the
leader of `te` never counted the quorum). What makes it true is that the entry is `committed σ te c 1` with `cfgAdm σ te
c 1` (then `ILC` gives `LeaderCompleteness`), which needs two facts about `σ` (`Sim/Defs.lean`, stated):
- `FixedCfg σ`: every server a voter of the bootstrap configuration (`∀ j ∈ σ.srvs, j ∈ σ.cv σ.g.data`), and no
  configuration entry past index 1 in any leader log. The model allows `leaderAppendCfg`; the deployment never calls
  `appendConfigurationEntry`, so it is a raft-side invariant of the run.
- `LeaderSelfAck σ`: a leader that has left its term acknowledged its whole leader log (`σ.leader T = some ℓ → T <
  σ.term ℓ → σ.len0 T < |llog T| → σ.acked ℓ T |llog T|`). The binding's quorum counts the leader itself, and
  `committed` needs `σ.acked` of every member; raft's `ackLeader` after each store gives it, but the model allows
  `setTerm` between `leaderAppend` and the leader's `ack` (a code invariant: dispatch and term steps are on the same
  goroutine).
With both, the arm also needs `Sim.termLen` (and `commit_post`'s `hcom`, `lc_ok`) to admit `committed σ T0 k p ∧ cfgAdm
σ T0 k p` in place of `σ.commits T0 k p` (`ICommits` gives the former from the latter; `ILC` reads only it). Until
then `accOk_fsmApply`'s follower case takes `hLC`.

### Helper rr (2026-11-30): sd's finding 2, option A worked out, stopped over the bound

Branch `hraft-antithesis-h2b-rr/2026-11-30`, notes only; the full design is in `/shared/tmp/i68h2/rr/SHARED.md`.
**rn's `ownLC` is not stable.** The leader's invariant over it must hold for facts made later: `durLb γ j c` can be
gained after the failure that lowered `nextIndex`, and a stale replicator of `T'` can record a commit of `T'` late. A
failure at `prev ≤ c` then says nothing about `c`. The fix is to time-stamp it with a snapshot:
`lcW γ j T c := ∃ s T' k p, histLb γ s ∗ ⌜s.term j < T ∧ c ≤ s.dur j ∧ T' < T ∧ c ≤ k⌝ ∗ commitIs γ T' k p`. A failed
response carries `failW` (a snapshot `sf`, `sf.term j = T`, `sf.dur j < prev ≤ ...`, `sf.dur j ≤ LastLog`), and the
leader's failure update is a pure snapshot comparison. The Report then needs `cidxWhy`'s leader case to carry the
snapshot of its setting.
**A second missing coupling (gap 1).** After `sendLatestSnapshot` succeeds, `nextIndex := meta.Index + 1` keeps the
invariant only if the index `setupAppendEntries` missed was compacted, so the latest snapshot covers it. In
`setNewLogs` that index is `≤ lastIndex`, which the replicator reads with `getLastLog`'s second form, without facts.
A value above the leader's log gives nothing, and that is exactly sd's bad case. Raft knows `li ≤ |llog T|` only in
the main goroutine (the `lastLog` ghost halves); the replicator can read a value set before the election of `T`.
Closing this needs a new shared coupling: 500-900 lines.
**Gap 2** (rn's compaction frontier vs `lastSnapshotIndex`): a `DurNames` mono_nat whose authority is in
`lastLockInv`, with `durBody`'s post-boot `snapcLb (lo − 1)`: 600-800 lines.
**Size**: A ≈ 3.3-4.2k over ~35 files. B (rn's `noSnap` hook, with `lcW`) ≈ 1.3-1.6k: no snapshot means `lo ≤ 1`, so
gap 2 disappears, and `List` is empty, so gap 1 disappears. Recommendation: B for H2; gaps 1-2 when snapshots enter (H4).

### Helper cp (2026-11-30): the copy count, proved

Branch `hraft-antithesis-h2b-cp/2026-11-30`; `Sim/Copy.lean` new; `Sim/Mono.lean`, `Proto/Defs`, `Laws`, `Hooks`, `Link`
changed. Defs tier, VM-built with the antithesis `Link`, no axiom, no `sorry`; `etc/tier-check.py --check` ok.

**`cp_step.law` is proved** (`Proto/Laws.lean`'s `cp_step_holds`, now `SimLaws.cpStep`).
- `BMono` (sf's monotonicity of a binding step but `boot`) now also says the step leaves `done`: it `extends`
  `BMonoW` (the old fields, which `StepMono` keeps, since `Replied` writes `done`) with `done : ns.done = s.done`.
  No binding operation writes `done`; only `Replied` and `GC` do.
- `Sim/Copy.lean`: `Track` leaves `done`; `Replied`'s `done'` on a report that is no snapshot's (`repliedDone_reply`:
  the reply's decrement; `repliedDone_send`: the send's bump; `repliedDone_other`: nothing else); `Count` after
  `Bump` (`count_bump`) and after `GC`'s filter; `send_adds` (a send's fact is added, unless its term is over: the
  binding's `Send` adds nothing then, while `Replied` still bumps the count).
- `CopyOk` changed from sg's statement: (1) over every request, not only the ticketed ones, because a send's
  ticket needs its count nonnegative (the count can be any integer otherwise); (2) the ticketed request is an
  append to `j` (`GC`'s `isGarbage` reads its type and receiver); (3) a disjunct for a name that is no server,
  and the lengths of `done` and `currentTerm` (a server's position is within both). `copy_hcp` and
  `accOkC_recvAppend` are as before.
- `gc_copyOk`: a request `GC` drops is past its receiver's term or has no count (sd/se's `gc_keeps_counted`); the
  filter keeps every other count. `step_copyOk`: per server and request, the count moves by the send's `+1` and
  the reply's `-1` (`count_step`), which the tickets follow by the law's premise.

**The Iris part** (`Proto/Defs.lean`):
- `antInv` holds the ticket map (`AntNames.cp`, `AntSt.Cm`, exclusive `cpTk γ (j, m, id)`) and `CopyOk S Cm`.
- A registered report carries its tickets `c : CpIO` (deposited ticket, kept or spent, ticket to mint), with
  `CpOk ev c` (no snapshot; a ticket minted exactly for the send's request; a reply spends its request's). The
  acceptance is `AccOkC`, `AccOk` with the copy count and the deposited ticket in the map (every `AccOk` is one).
- A take (`node_take`, `cp_take`): the deposited ticket is looked up (its acceptance needs it), spent unless kept,
  the send's ticket minted fresh (`cp_fresh`), the answer carries `cpOut` (the kept and the minted ticket);
  `cp_count` gives `cp_step.law`'s premises, and `CopyOk` holds after. `take_step`/`antProto_accept`/
  `antProto_laws` take `cp_step.law`.
- Tracer side: `ant_registerC`, `ant_register_syncC`, `ant_claimC`, `waitTokC`; the old `ant_register(_sync)`,
  `ant_claim`, `waitTok` are their ticket-free cases, with one new premise `CpOk ev cpNone` (`cpOk_none`).
- `Proto/Laws.lean`: `accOkC_recvAppendDep` (the receive's acceptance with its ticket, no `hcp`), `cpOk_recv`,
  `cpOk_reply`, `cpOk_send`, `sendsAE_send`, `repliesAE_reply`, `appendFact_aeReq`.

**The ticket does not go in raft's `req` hook** (the plan said it would). Raft's handler consumes `reqAnn` and no
law gives it back, so the receiver's tracer, which must spend the ticket at its `rpc.reply` report, would lose it.
The route instead (`Proto/Hooks.lean`'s `cpAnn`, `/shared/tmp/i68h2/cp/SHARED.md`): the send's answer gives
`cpAnn γ j msg`, which travels in the kit transport's request annotation `(wa j).req` (tx's `aeLaw`). The
receiver deposits it at `rpc.recv` and gets it back. It keeps it with its request in flight, beside the
`inFlight` record (or routes it through raft's `flight`/`done`, R5), and spends it at `rpc.reply`.
`tracerHooks`' `req` stays a parameter. An alternative that frees the tracer from keeping it: spend it at the
receive and count the receiver's `pending` request in `CopyOk` (`cpN + [pending[j] = m] ≤ Count`). A reply
then needs the view's `flight = m` (which the reply laws already take) instead of a ticket. Not built.

**Not done:** the tracer's use (ty/tx): the ticket in `(wa j).req` and in the in-flight record; the boot report is
outside `cp_step.law` (as `tok_stable.law`), and H2's one boot per node leaves `done`, `msgs` and the terms.


### Helper fx (2026-11-30): `FixedCfg` and `LeaderSelfAck` as raft invariants; `accOk_fsmApply` without `hLC`

Branch `hraft-antithesis-h2b-fx/2026-11-30`. No axiom, premise of a top-level statement or `sorry`;
`hraft_robust`/`hraft_nocrash_robust`'s printed axioms unchanged; no `TopLevel*` text changed.

**Raft side** (`proto/RunInv.lean` new, `gprot/`):
- `proto.FixedCfg`, `proto.LeaderSelfAck` (sg's statements, moved down from `Sim/Defs.lean`), `SelfAcked σ i`,
  and their preservation (`lsa_frame`/`_term`/`_becomeLeader`/`_leaderAppend`, `fixed_frame`/`_becomeLeader`
  (log matching of the candidate's log)/`_leaderAppend`, `_init`).
- `GNames.cfgFixed : Bool` (a pure parameter of the run, chosen at `alloc_names`, default `false`);
  `GInv` gains `GX γ σ := (γ.cfgFixed = true → FixedCfg σ) ∧ LeaderSelfAck σ`; `GInv_step` takes it, each
  law gives it (`GX_frame`, `GX_term`, `GX_becomeLeader`, `GX_leaderAppend`, `GX_leaderAppendCfg`).
- **`LeaderSelfAck` is a ghost choice, not a code invariant**: `setTerm_upd` and `electTerm_upd` first take the
  leader's own `ack` of its whole log when it leads its current term (`InvBody_selfAck`; `ackPre` holds: the
  leader's log is the leader log, `ICurrent`). No caller changes. (A code-level invariant would have been false
  with crashes: a leader can crash between its store and `ackLeader`, then move on to a later term.)
- **The capability**: `leaderAppendCfg_upd`'s premise and `core.pendPre (.cfg …)` gain `γ.cfgFixed = false`,
  which comes from `core.cfgReqOk` (one more conjunct), carried to the leader loop by `ccfP`. `Raft.AddVoter`/
  `AddNonvoter`/`DemoteVoter`/`RemoveServer`'s pure premise gains `∧ γ.cfgFixed = false` (the caller's
  permission); `requestConfigChange`'s spec text is unchanged (`cfgReqOk`). `alloc_init`/`alloc_core` take
  `γ.cfgFixed = true → ∀ j ∈ γ.srvs, j ∈ γ.cv γ.g.data`; `alloc_names` takes `fx` (default `false`) and says
  `γ.cfgFixed = fx`.
- Kits (mechanical): `γsOk` gains `(K.γs n).cfgFixed = false` (from `alloc_family`), `addReqW`/`srvReqW` and the
  `API.*` admin specs gain the conjunct (passed through), `kit_draw` gives `alloc_init` its premise, three
  destructurings of `γsOk` take four components.

**Antithesis side**: `Sim/Defs`: `RunInv σ := FixedCfg σ ∧ LeaderSelfAck σ`; `CommitW σ T k p := committed ∧
cfgAdm ∧ agree C (llog T) k` (`CommitW.of_commits`, `.growsH`); `Sim.termLen`, `commit_post`'s `hcom`, `lc_ok`
(`commitW_later`) take `CommitW`. `sim_fsmApply.law` takes `RunInv σ` and its follower arm no longer has
`S.ledCommit k c = .ok false`: when `LedCommit` holds the step is the binding's leader arm, and `ledCommitW`
(`Sim/Commit.lean`) gives `CommitW σ te c 1` for the entry's term `te`: the binding's `Acked` quorum is a quorum
of the bootstrap configuration (`FixedCfg`, `quorum_srvs`), its acks raft's (`ack_fact_acked`), the node's own
by `LeaderSelfAck` (`te < σ.term i`) or the flight's ack (`te` = the request's term), admissible at index 1
(`lastCfgIdx_fixed`). `Proto`: `AccOk` takes `RunInv σ`; `antPure` holds `RunInv X.σ`, given at each sync/made
by `runInv_of_ginv` from `GInv` and the new `AntCtx.fixed : γg.cfgFixed = true`; `node_take` passes it;
`accOk_fsmApply`'s `hLC` is gone.

**For the deployment's start**: allocate the traced protocol with `alloc_names … (fx := true)` and give
`alloc_init` "every server a bootstrap voter"; the kits' `HK`/`γsOk` say `cfgFixed = false`, so the traced
deployment cannot reuse `alloc_family`/`γsOk` as they stand (a variant with `fx := true`).

### Helper ls (2026-11-30): `isLogStoreH`'s three gaps closed, the traced log store's `DeleteRange`, the copy ticket's route

Branch `hraft-antithesis-h2b-ls/2026-11-30`. No axiom, premise, `sorry` or top-level statement change; all hraft targets,
the antithesis tree and `Link` built on the VM; `hraft_robust`/`hraft_nocrash_robust`'s printed axioms unchanged.

**Raft side** (`iface/StoresH.lean`, the approved hook class, proof-internal): "Helper ty"'s three gaps.
1. `DeleteRange` lends the caller's reader token `rtok tid` (given back with `Φ`: `rtok tid -∗ Φ #nil`) and a
   persistent peek at the store, `□ logPeek own` (`logPeek own := |NC={⊤∖storeN,∅}=> ▷ ∃ A, own A ∗ (own A
   ={∅,⊤∖storeN}=∗ True)`: an atomic read whose only result is the value read; `logPeek_read` turns it into any
   read's atomic update). Raft makes it from its **raw** durable invariant (`core/CrashLaws.lean`'s `logPeek_raw`:
   `durBody` always holds `rc.ownL`; `logPeek_dur` after the boot), so the boot's discard (`NewRaft`, under
   `bootV`, where `srvDurInv` is not yet available) lends it too. Callers updated: `NewRaft` (the boot's discard),
   `appendEntries` (the truncation), `installSnapshot` (both discards), `compactLogsWithTrailing`.
2. `StoreLogs` takes `es ≠ []`. **Every caller through the contract stores a non-empty batch** (checked in the Go and
   in the proofs): `dispatchLogs` (Go: `logs := make([]*Log, n)`, `n = len(applyLogs)`; its three call sites pass
   `[noop]` in `runLeader`, `ready` in `leaderLoop`, which starts with the received `newLog`, and `[future]` in
   `appendConfigurationEntry`; Lean: `dispatchLogs.spec` and `leader.dispatch_gen` already take `fs ≠ []`, and the
   batch is `ds.map DItem.e` with `ds.map DItem.f = fs`) and `appendEntries` (Go: `if n := len(newEntries); n > 0`;
   Lean: the batch is `ents.drop j` with `Hj : j < ents.length`). No other `StoreLogs`/`StoreLog` call goes through
   `isLogStoreH`: `BootstrapCluster`'s `StoreLog` uses the kit's store (`isLogStore`; in the traced deployment the
   inner store, `server.go`), and `NewRaft`'s restore paths only read and `DeleteRange`.
3. `StoreLog` asks `first + 1 < 2^64`, as `StoreLogs` (raft never calls it through the contract).

Every existing store still meets the contract, mechanically: `isLogStore_H` (hence `isLogStore_triv`, the kits)
takes the new premises and drops them (`ncau_wand_post` gives the token back to `Φ`).

**Tracer** (`tracer/`):
- `StoreDefs.lean`: the delete's report `delEvV mn mx first c` (`evLogDelete`, with `FCommit` and `int(c)` when
  `c = some c`; `eventRel_commit`, `has_or_commit`), the caller's law **`logDelLaw tc Wl Ar Cl`** (with raft's window
  for `DeleteRange(mn, mx)` and, for `c = some c0`, `cidxProv` of `c0`: the report's step giving back the window,
  `Ar` and the step from `Cl` to the report state; as `logWriteLaw`), now in `isTLogs` and `Tracer.Logs`' premise;
  `ncau_arm_del`.
- `tracedLogs.DeleteRange` specified and proved (`beforeWrite`, the store's `FirstIndex` with the lent token,
  `raftOrNil`; attached: `LastIndex` through the peek and, when `max ≥ last`, `ev.Has |= FCommit` and raft's
  `CommitIndex()`; `Begin` with `logDelLaw`; the store's delete committed with the armed token; `End`).
- `tracedLogs.StoreLogs`: the empty branch is now unreachable (`es ≠ []`), so its premise `⌜es = []⌝ -∗ Ar …` is
  gone; `StoreLog` passes `[e] ≠ []`.
- **`tl_isLogStoreH`** (`StoresIface.lean`, beside `tst_isStableStoreH`): the traced log store meets `isLogStoreH`
  at any `Ar`/`Cl` (not a `CommitTrackingLogStore`: `go_type_set`).
- Antithesis `Link` regenerated (`tracedLogs.wp_DeleteRange`, over raft's `Raft.wp_CommitIndex`).

**The copy ticket** (helper cp's route): no spec or proof of the tracer changes. The tracer's transport laws are
generic in the wire's annotations `wa` and the reply obligations are propositions their prover establishes, so:
the deployment's `wa j` holds `cpAnn γ j` in its `req` (its `aeLaw` send step gets it from `ant_claimC`'s
`cpOut`, `cpOut_send`); `aeRxLaw`'s prover receives it with `(wa tc.i).req`, deposits it at `rpc.recv`
(`ant_register_syncC`, `cpOk_recv`, `accOkC_recvAppendDep`), gets it back (`cpOut_recv`), and keeps it inside the
`aeReplyObl` it returns, which `deliverOne` keeps in the flight cell (`aeFlightStep`); the obligation's response
case spends it at `rpc.reply` (`cpOk_reply`), its error case drops it. `RxDefs.lean`'s header and `aeLaw`'s
docstring say so. (The tracer never calls `ant_register` itself: the premise `CpOk ev cpNone` is the laws'
provers', in `Proto/`.)

Left for the laws' discharge from `Proto/`: `logDelLaw` (the `log.delete` report: `Sim`'s delete law with the
`FCommit` commit index; the peek's `last` is not passed to the law, which only needs `c`'s provenance), and the
deployment's `wa` with `cpAnn`.

### Helper mg (2026-11-30): fx merged with cp; the deployment's start, the protocols' part

Branch `hraft-antithesis-h2b-mg/2026-11-30`. No axiom, no `sorry`, no top-level text changed.

**The merge** of fx (`52e209663a`) into the line with cp: `Proto/Defs.lean`, `Proto/Link.lean` conflicted only
where both extended `antPure` and the take. Both kept: `antPure` holds `CopyOk X.S X.Cm ∧ RunInv X.σ` (in that
order); `node_take` takes `hcm` and `hR`; cp's `AccOkC` also takes `RunInv σ` (as fx's `AccOk`), so `AccOk.c`
passes it through and `accOkC_recvAppendDep` ignores it; every destructuring of `antPure` has eight components.

**The start** (`antithesis/Start.lean`, listed in `etc/tier-linking.txt`: it imports `Proto/Link.lean`, linking by
its name; `gprot/Lb.lean`: `allocPre_psLb`, the bootstrapped state's `psLb` from `allocPre`):
- `antPre_start D` (at the start, no receipt): `alloc_names … (fx := true)` at `RunNames D γg` (servers
  `sidsUpTo n`, genesis `genesisOf (bootSrvs n)`, `cfgFixed = true`), `opsAuth γg ∅`, `allocPre γg`, and
  `antPre γ γa …`: every name of the report protocol fully owned at its first value (collector's table
  `(replicate n (0,0), init0 (checkCfg D))`, empty token/ticket maps, per server view `bootV g`, slot `(0,false)`,
  taken counter 0, no registration, arm slot `none`).
- `ant_draw` / `ant_draw_deploy` (with `receipt 2`): `Inv γg` (`alloc_init`), **`antInv ac` from `sim_init`**
  (`antSt0`: nodes `(0,0)`, checker `init0 cfg`, raft `init`, views `bootV g`, `Tm = Cm = ∅`; `antPure` from
  `sim_init`, `init_inv`, `copyOk_init0`, `fixed_init`/`lsa_init`; the σ link at `psLb γg init` with the client
  quarter of every image, `imgOk_init`/`imgD_boot`), the collector's `(antProto ac).G (replicate n (0,0))
  { state := init0 cfg }` (`collShare`'s ghost), and per server `antSrvPkg ac γa i` (raft's `alloc_init` bundle
  with raft's image quarter; the tracer's halves: `viewH … (bootV g)`, `slotH … 0 false`, `armH γa i none`).
  `ac = antCtxOf γ cfg γg γa fired linkMask hfx` (`ids = γg.srvs`, `lk = lkC …`, `fired`/`linkMask` parameters:
  the server program's choices).

**Not done, and why** (a record of what `hraft_ant_start` needs; none is a top-level change):
1. **Who draws.** `alloc_init` needs `⧗ 2`, which only a program's counted steps issue; the deployment's start has
   none. So neither `Inv γg` nor `antInv` (its σ link needs `psLb γg` and the image quarters, both after
   `alloc_init`) nor the collector's `P.G` (it holds `antInv`) exists at the start, and **`collShare`'s `P.G …`
   (`Collect.spec`'s premise) cannot be given by the start**. mc's `antithesis/OrchDefs.lean` header ("the first
   configuration is drawn once, before the start") has the same problem. Proposal: a draw invariant, as the kit's
   `drawInv`, holding `antPre_start`'s output (undrawn) or the drawn state (`Inv γg`, `antInv`, per server its
   `antSrvPkg` or its token, the collector's `G` or its token); the first of the servers and the collector to have
   `⧗ 2` (any counted step gives them, `wp_GoInstruction_receipt`) draws with `ant_draw_deploy`, each takes its
   share. `collShare` then holds the draw invariant and a token instead of `P.G`, and `Collect`'s proof draws or
   takes before `collector.New` (needs a counted step before it). Lead's decision (it changes `Collect`'s spec).
2. **The admin's context.** fx's kit `γsOk K` says `(K.γs n).cfgFixed = false` for every size, and mc's
   `adminShare K` (so `orchShare`) and the antithesis `admin.spec` take it (through the kit's `adminCtx K`); the
   traced run's protocol has `cfgFixed = true`, so `orchShare` cannot hold. The kit's `admin_dep` uses `cfgFixed =
   false` only for the membership-change kinds `0..3`; the antithesis admin asks only kind 4 (a transfer).
   Proposal (proof-internal, kit-trivial): a transfer-and-status context `adminCtxT K` (`kitSS`, the server
   addresses, the draw and the drawn servers, no `γsOk`), `adminCtx K ⊢ adminCtxT K`, `admin_depT` (kind 4) and
   `status_dep` over it, `AdminTarget`/`adminTarget`'s specs over `adminCtxT`; the antithesis `admin.spec` and
   `adminShare` over `adminCtxT` with a `cfgFixed = true` variant of `γsOk`.
3. **The world's services.** The kit's `kitSS K` (in `cliShare`, the antithesis `Client.spec`'s premise, and
   `adminShare`) fixes the servers' `RaftRPC` service to `raftSvc … (raftAnn RaftHooks.trivial)`; the traced
   servers' transport carries the tracer's annotations (`tracerHooks`, cp's `cpAnn` in `(wa j).req`), so the
   traced world's `SS` differs at `RaftRPC`. The clients use only `API`: their premise should be the `API` half
   of `kitSS` (what `RaftRPC` serves is the server program's spec, still missing).
4. **The server's share** beyond `antSrvPkg`: its `AntCtx` (with `fired`/`linkMask` and the hooks' laws, the
   kit's `frInv`/`linStep` over `opsAuth γg ∅`, which `antPre_start` keeps for the drawer: `frInv_init`), the
   report sequence `R 0`, `tracerHooks` with its `req`/`flight`/`done`: all set by the server program's spec.

### Helper rb (2026-11-30): sd's finding 2 proved, route B (the hook `noSnap`)

Branch `hraft-antithesis-h2b-rb/2026-11-30`; shared-definition changes listed in `/shared/tmp/i68h2/rb/SHARED.md`. No
axiom, premise or `sorry`; no `TopLevel*` text change.
**The hook.** `RaftHooks.noSnap : Bool := false`; the snapshot store's contract gains the clause `snapNone own ns`
(`iface/Stores.lean`: with `ns`, its view of the latest snapshot is always `none`), which `NewRaft` takes at
`rc.hk.noSnap` and `isRaft` keeps (`isRaft_snapNone`). The kits pass `snapNone_false`; H2's `NoSnapshots` gives
`snapNone noSnapsOwn true` (`noSnapshots_isSnapStore`), `tracerHooks … .noSnap = true`. Docstrings say that when H4
restores snapshots, `noSnap` must go or be set false everywhere (route A's gaps, the plan note's H4 section).
**The fact** (`gprot/Lc.lean`, rr's design): `lcW γ j T c` (at a snapshot, `j`'s term `< T` and `c` within its durable
prefix; a recorded commit of a term `< T` covers `c`), `lcBelow γ j T v`, `failW`. Laws: `lcBelow_init` (leader
completeness: `c ≤ len0 T`), `lcBelow_of_failW` (snapshot comparison), `lcBelow_mono`, `lead_lcW`.
**Raft.** `replShared`'s `nextIndex` invariant carries `nextOk` (`⌜ns = false⌝ ∨ lcBelow`): at
`startStopReplication` (now reading `lastIndex = |log|`, `len0_le_log_R`), the failure back-off
(`ReplBase.nextOk_fail`), `updateLastAppended` (raised from the request's `aePrev`, bounded by `ackIs_lt`), the
pipeline's local `nxt` (`pipelineSend`), `sendLatestSnapshot` (a snapshot exists, so `ns = false`). Requests carry
`aePrev` (`isTransport`/`isPipeline`/`pipeFut`); answers `aeFail` (`aeRespQ`, `isTransport`'s success answer; the
follower: `prevFail_dur` refutes every previous-entry failure within the durable prefix, and with the hook the store
holds the whole log, `logRead_main_ns`, so neither store miss can fire). `cidxWhy`'s leader case is `cidxLead`, with the
snapshot of its setting (minted in `leaderLoop`). `cidxLead_lci` / `Proto/LateCommit.lean`'s `lateCommit_or_covered`
discharge `sim_replyAppendOk`'s premise.
**Kits/tracer** mechanical: the kits drop `aePrev`, give `aeFail_false`/`aePrev_false`; the tracer's `aeLaw` send step
takes `aePrev`, its return step gives `aeFail`; `aeReplyObl` takes raft's `aeFail` and gives the wire's (`(wa i).ns`).

### Helper sv (2026-11-30): mg's items 1-3 (the lead's decisions), the server program

Branch `hraft-antithesis-h2b-sv/2026-11-30`. No axiom, no `sorry`, no top-level text changed (the kit's statements
unchanged; `hraft_robust`/`hraft_nocrash_robust` print `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`, as before; `antithesis.wp_server`, `wp_Server`, `wp_Collect`, `wp_OrchRun` print the
three standard axioms).

**1. Who draws** (`antithesis/DrawDefs.lean`). The draw's invariant `antDraw Ps Q γt ks` (namespace
`hraftantdraw`): the draw itself (`£ 1 ∗ ⧗ 2 -∗ |={⊤∖antDrawN}=> drawnSt`, built at the start from what it
allocated) or the drawn state `drawnSt` (`□ Ps`, per claimant `k` its piece `Q k` or its token `drawTk γt k`).
`antDraw_take`/`antDraw_pers`: two credits and two receipts give a claimant its piece (drawing first if no one
has). The machines' specs see a one-shot **claim** `drawClaim R := £ 1 ∗ £ 1 ∗ ⧗ 2 -∗ |={⊤}=> R`
(`antDraw_claim`, `antDraw_claimP`, `drawClaim_mono`): so `Collect.spec` stays generic in the report protocol.
- `collShare P W D` holds `drawClaim (P.G …)` instead of `P.G …`; `Collect`'s proof takes two receipts and credits
  from two counted steps (`wp_go_step_receipt'` at `len`'s and `CheckConfig`'s `FuncResolve`) before `collector.New`.
- `adminShare K` (so `orchShare`) holds `⌜kitAPI K⌝`, the server addresses and `drawClaim (chosen K.γc n ∗ srvsOf K
  n)`; `adminShare_ctx` (with `£ 1 ∗ £ 1 ∗ ⧗ 2`) gives `adminCtxT K`; `OrchRun` takes them at the `StructFieldRef`
  and `FuncResolve admin` steps before the fork (explicit steps: a `repeat`/`fail_if_success` stepping loop made
  the theorem time out at `whnf`).

**2. The admin's context** (kit, `hraftnet/OrchDefs.lean`): `adminCtxT K` (`kitAPI`, the addresses, `∃ n, N0Ok ∗
chosen ∗ srvsOf`; no `γsOk`), `adminCtx_T : adminCtx K ⊢ adminCtxT K`, `admin_depT` (kind 4), `status_dep` over
`adminCtxT`; `AdminTarget`/`adminTarget`'s specs over `adminCtxT` (the kit's `admin` passes `adminCtx_T`); the
antithesis `admin.spec` over `adminCtxT` (`admin_depT`).

**3. The clients' services** (kit, `hraftnet/ServerShare.lean`): `kitAPI K` (the `API` half of `kitSS`, all the
clients and the admin use), `kitSS_api`; `Client.spec`, `client.spec`, `cliEnv`, `readCall.law` and the antithesis
`Client.spec` over `kitAPI` (the kit's `ProgsLinked` passes `kitSS_api`; `cliShare` unchanged).

**4. The server program** (`antithesis/ServerDefs.lean`; specs `Spec/…/antithesis/{Server,server}.lean`; proofs
`Proof/…/antithesis/{Server,server}.lean`, in the Link). `SrvT GF`: the start's choices (the kit's `K`, the report
protocol's `ac` with `ac.γg = K.γs n`, raft's hooks `hk`, the wire's annotations `wa`, per server the sink's report
state `R`, `roleR`, `flightR`). `antSrvShare T D j`: `antSS T` (the world: `RaftRPC` the traced transport's
`raftSvc γ snapP wa`, `API` the kit's; `antSS_api` gives the clients' `kitAPI`), `runOk T` (`RunNames` and `ac.γg =
K.γs n`), the collector's `collSS`, the addresses, the listening protocol, **`srvLaws T j`** and the claim
`drawClaim (□ srvPs T ∗ srvPiece T j)` (`srvPs`: `Inv`, `chosen K.γc n`, the FSMs' `frInv`/`linStep`;
`srvPiece`: raft's `alloc_init` bundle with raft's image quarter, `srvArm T j`, `R 0`, `roleR "follower"`,
`flightR null`, `hk.elect.role i stFollower`).
- **The hypotheses** (`srvLaws T j`, persistent; to be discharged by the start / helper dl): `imgLaw γ hk noSnapsOwn
  i`, and for every raft context `rc` with `rc.hk = hk`, `rc.ownSS = noSnapsOwn`, `rc.snapP = snapP γ fc`: `respLaw rc
  i`, `roleLaw γ rc i`, and at the tracer's context `tcOf T j rc`: `syncLaw`, `obsLaw`, `bootLaw tc rc.ownL
  rc.ownS`, `applyLaw tc rc.fsmOwn`, `txLaws tc wa`, `rxLaws tc wa`, `stWriteLaw tc (stWin γ rc i) ar cl`,
  `logWriteLaw tc (logWin γ rc i) ar cl`, `logDelLaw tc (logWin γ rc i) ar cl` (`ar`/`cl` the image hooks).
- **The arm** `srvArm T j` (one-shot, in the piece): `∀ rc0 dn, ⌜rc0.hk = hk⌝ -∗ srvVacant γ rc0 i (freshDur … sstBoot)
  -∗ durNamesOwn dn ={⊤}=∗ armedRes γ {rc0 with dur := dn} i (freshDur … sstBoot)` (`core.raft_arm_at`'s post
  without the client's image quarter): raft's arm moves the client's quarter, which `antInv`'s σ link holds, so
  the start makes it where that invariant is known. For a bootstrap voter the stores' term and vote (`sstBoot`) set
  the image to `img0` again; the start needs `raft_arm_at` with the image's value (it returns `∃ m'`) — a
  proof-internal strengthening of `core/Crash.lean`.
- **The order of ghost steps**: the tracer's raft context is fixed when the tracer is made (`tracer.New`, before
  `NewStore`, the arm and `NewRaft`), so the server allocates the FSM's state name (`alb`) and the generation's
  crash-state names (`durNames_alloc`) right after the bootstrap; the boot report (`Tracer.Boot`) runs with the
  stores owned (trivial windows), then the arm takes them.
- Two changes this needed (proof-internal): (a) **the tracer's `attP` and `raftOrNil` at raft's context with
  `NewRaft`'s names** (`∃ nm, isRaft r tc.γ {tc.rc with names := nm} tc.i`: they are allocated by `NewRaft`, after the
  tracer is made); `Tracer.Attach` takes `nm`; `cidxProv_names`, `obsRole_names` (`TracerDefs.lean`) convert the five
  uses (`commitIndex`, `tracedLogs.DeleteRange`, `tracedFSM.Apply`, `syncRole`, `Attach`'s observer); (b) **the kit's
  `service.NewStore` takes the caller's ghost name** (`monoNatAuthOwn alb 1 0`; the kit's servers allocate it
  before the call).

**What remains for the top level** (none a statement change): the start (`Start.lean`, linking): allocate
`antDraw` with `Ps` = `Inv γg ∗ chosen K.γc n ∗ srvsOf K n ∗ frInv ∗ linStep` and the pieces (the collector's
`(antProto ac).G …`, each server's `srvPiece`), its draw wand from `antPre_start`'s output, the kit's `drawInv K` at
`m = ∅` (moved to `n` by the draw, its `drawTok`/`shareTok`s held), `frInv_init` (`opsAuth γg ∅`, `kitPre K.g`, the
frontier list), `kitQ_linStep`, `ant_draw_deploy`; give each machine its claim (`antDraw_claim`/`antDraw_claimP`,
`drawClaim_mono`); the world `W.SS` (`antSS`, `collSS`); choose `T.R`/`roleR`/`flightR` (from `antSrvPkg`'s
`viewH`/`slotH`/`armH`) and `T.hk` (`tracerHooks`; its `elect`/`img` are the trivial ones today: if helper dl's
`syncLaw`/`obsLaw`/`imgLaw` need a role mirror or image hooks, `T.hk` changes, the server proof is generic in it);
prove `srvArm` (`raft_arm_at` with the image's value, `antInv`'s link opened) and `srvLaws` (helper dl).

### Helper tp (2026-11-30): the deployment's start, the arm, the top-level composition

Branch `hraft-antithesis-h2b-tp/2026-11-30` (rf's `c0a0d0dd81` and rp's `13ae622e83` merged). No axiom, no `sorry`, no
premise of a top-level statement, no `TopLevel*` statement text changed (the Spec file untouched; the Proof file new).
`hraft_antithesis_robust_nocrash_of` prints `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`.

- **`srvArm` proved** (`Deploy.lean`, `ant_srvArm`, generic in `T`): raft's arm inside the report protocol's invariant (the σ
  link holds the client's quarter of the image). Proof-internal raft change (the approved class, kits unaffected):
  `core/Crash.lean`'s `raft_arm_at_img` over `srvVacantI` (raft's quarter at a known image `m`) returns the image's value;
  `raft_arm_at` is it with the value hidden. `srvArm`'s premise is now `srvVacantI … (img0 …)`, so for a bootstrap voter
  (stores at `sstBoot`) the image is `img0` before and after (`img0_boot`) and the link is unchanged.
- **The shares are converted from the start's heap to each machine's** (`with_unfolding_all exact .rfl`, as the kit's), which is
  impossible for what mentions the heap: the receive laws (`rxLaws`) take request points-to, and `srvArm`'s resources are
  heap-local (a conversion of `srvPiece` with the arm timed out). So **`srvArm` and `srvLaws` are out of the share's resources**:
  `antSrvShare`'s pure part holds `srvArmP T j` and `srvLawsP T j` (`ServerDefs.lean`): the arm, the laws, at every heap
  `heapAt Lexts Lheap Lgs Lthr Lcr` (the share's global ghost state and Go local context, any local ghost state), from raft's
  invariant and the report protocol's (`srvPs` now holds `antInv T.ac` and the prover's `T.ext`); `server.lean` instantiates
  them at its own heap's components. The claim gives `□ srvPs ∗ srvPiece` (no arm, no laws).
- **The start's choices** (`Deploy.lean`): `antT K D N ch h : SrvT`: the kit's names with every size the run's protocol
  (`antK`, `cpLe` from `antCp`), `antAC`, **the hooks `antHooks`**: `tracerHooks` with the role mirror `antMirror ch.LF` and the
  image hooks of `ant_imgLaw` (`antN`, `antAr`, `antCl`); everything else **the laws' prover's** (`LawCh`: `LF`, `req`, `flight`,
  `done`, `wa`, `flightR`, `R`, `roleR` (after rp's role protocol, `antRV`/`antRoleR` and its `roleSI` are the prover's to set up),
  `fired`, `linkMask`, `ext`).
- **The remaining hypothesis**, one `Prop`, `antSrvLaws.law` (`Deploy.lean`): for every instance context (the start's heap `hG`),
  kit names `K`, well-formed `D`, start names `N` with `RunNames D N.γg`, `D.kit = K.D`, `N.γg = K.γs K.D.ns`:
  `⊢ |={⊤}=> ∃ ch : LawCh GF, ([∗list] i ∈ N.γg.srvs, chInit N ch i) ∗ □ ch.ext ∗ ⌜∀ Lexts Lheap Lgs Lthr Lcr j, 1 ≤ j → j ≤
  K.D.ns → (antInv ∗ gprot.Inv ∗ □ ch.ext ⊢ antRcLaws (antT K D N ch _) (W64 j)) at heapAt …⌝`; `chInit` turns each server's
  tracer halves at the draw (`viewH … bootV`, `slotH … 0 false`, `armH … none`) into `R i 0 ∗ roleR i "follower" ∗ flightR i
  null`; `antRcLaws` is `srvLaws` but raft's image law (`ant_srvLaws` adds it from `ant_imgLaw`). **Open for its provers**: rp's
  `roleSI` is per raft context `rc`, whose names the server allocates (`durNames_alloc`, `NewRaft`), so it cannot be allocated
  at the start; the laws' shape (`srvLaws`'s `∀ rc`) must give the server a way to allocate it (e.g. `∀ rc, roleSI-allocation
  ={⊤}=∗ laws`, or a one-shot `roleSI` piece), a change of `srvLaws`/`srvLawsP` and of `server.lean`.
- **The start** (`hraft_ant_start`): remote's and the kit's client state (as the kit's), `antPre_start`, the kit's draw names, the
  rpc world `antSSOf` (the traced `RaftRPC` and the kit's `API` at the server addresses, `collSvc` at the collector's), listeners
  at the server and collector addresses, the kit's `drawInv` (undrawn), and **the traced draw's invariant** `antDraw (drawPs T)
  (drawQ T D) γt (0 :: range' 1 n)`: its draw (`ant_drawn`, by the first machine with a credit and two receipts) runs
  `ant_draw_deploy`, moves the kit's draw to the whole cluster (its tokens kept in it), `frInv_initE` (`KitQ.lean`: `frInv_init`
  at any mask), `kitQ_linStep`, and makes every piece (`ant_piece`). Claims: the collector `0` (its `G`), server `j` (`srvPs`,
  `srvPiece`), the orchestrator (`chosen`, `srvsOf`).
- **The programs** (`ProgsLinked.lean`): `antithesis`'s first-run boot (`boot_antithesis` through `boot_rpctransport`: its first
  import, net/rpc's first run inside it), the deployment's literal, the four machines over their specs (`Client`'s malformed
  case by its check).
- **The composition** (`Proof/.../antithesis/TopLevelRobustness.lean`): `hraft_antithesis_robust_nocrash_of (HL :
  antSrvLaws.law) : hraft_antithesis_robust_nocrash.spec`, the kit's bridge over `d.kit.addrs ++ [d.collector]`, the shares by
  machine (`antPs`, `machines_getElem?`), converted to each machine's heap; a malformed deployment at no address. Once
  `antSrvLaws.law` is proved, `theorem hraft_antithesis_robust_nocrash := hraft_antithesis_robust_nocrash_of
  antSrvLaws_holds` and the collection `etc/tcb-collections/hraft-antithesis-nocrash.txt` (roots: that file).
- Fixed on the way (the lead's merge of origin/lean broke it): `server.lean`'s `noSnapshots_isSnapStore` gives `isSnapStore ∗
  snapNone` since helper rb; `BootstrapCluster` takes the first, `NewRaft` both (`snapNone … T.hk.noSnap`, by cases).

Helper fm: C2'/C3'' raft side built (`respLaw γ rc i` with the image, the channel token `NetHooks.chan` and the
kept `pw` half; the wand after `Respond`), the compaction disjunct's `noSnap = false`; left: the client's flight
invariant, `rx`, the follower windows, `aeFol` ("Helper fm").

### Helper lw (2026-11-30): `antSrvLaws.law` from the proved laws; the open laws `antOpenLaws`

Branch `hraft-antithesis-h2b-lw/2026-11-30` (shared changes: `/shared/tmp/i68h2/lw/SHARED.md`). New
`antithesis/SrvLawsLinked.lean` (linking by name). No axiom, `sorry`, premise of a top-level statement or `TopLevel*`
statement text changed; `hraft_antithesis_robust_nocrash_of'` prints `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'` (as `_of`); raft and the kits untouched.

**The per-raft-context step** (tp's open item): `srvLaws T j` (and `antRcLaws`) is now `imgLaw ∗ □ ∀ rc, ⌜hk, ownSS,
snapP⌝ -∗ ∃ Qb, bootLaw tc rc.ownL rc.ownS Qb ∗ (Qb -∗ T.rcInit i -∗ srvCrashTok rc -∗ |={⊤}=> rcLaws T j rc)`, where
`rcLaws` is the former list but the boot's. Why each piece:
- **`Qb`, the node's readiness.** Every proved law (`ant_syncLaw`, `ant_obsLaw`, `ant_rv/pv/tnLaw`) needs
  `tokF ac.γ (.ready (nameOf i))`, which only the boot report mints (`sim_boot`); the laws were asked for before the boot.
  `bootLaw tc ownL ownS Q` now gives `Q` back (`Tracer.Boot.spec` passes it through `Sink.Emit`); the deployment's `Q` is
  the ready token, and `server.lean` opens the other laws after `Boot` (the wrappers are made after it anyway).
- **`SrvT.rcInit`/`LawCh.rcInit`**, a one-shot per-server piece in `srvPiece` (`chInit` makes it): helper rp's role
  invariant `roleSI γr γo γd rc i` names raft's context (its deposits are `roleW rc st`), so it is allocated at the step,
  from `rcInit` = the invariant's quarter of the role reported (`follower`), its half of the sync record `(false, 0)`, its
  empty deposit map (`roleSI_init`); `γr`, `γo`, `γd` are per-server names allocated with `LawCh` (`antRole_alloc`).
- **raft's crash token**: `srvArm` now also returns `srvCrashTok {rc0 with dur := dn}` (`ant_srvArm` dropped it); the step
  puts it in the invariant `inv antCrN (srvCrashTok rc)` that helper rw's `ant_winView` reads (the store laws' route).
- `antSrvLaws.law` also takes `N.γg.cp = antCp` (the start has it): `AntSizes` needs commands of at most 1000 bytes.

**The concrete `LawCh`** (`antCh`): `LF i := ∃ s, obsArg γg (antNetHooks N) i s leaderObs` (all raft's
`setState(Leader)` gives; `antNetHooks` is `tracerHooks` with no per-request hook, whose `obsArg` is the deployment's
hooks' by conversion); `req`/`flight`/`done`/`flightR := True` (`respLaw` is then trivial; the flight design of `rxLaws`
may change them, and then `respLaw` is its obligation); `wa := antWa` (sr); `R := antRV` (tv) at `antCtxOf … (fired :=
True) (linkMask := gprotN)`; `roleR i := antRoleR γr (γo i) i` (rp); `ext := True`. `ant_chInit`: each server's first
state from its halves and its role names.

**Proved** (`ant_rcLawsC`, at every server and raft context): `respLaw`, `roleLaw` (`ant_roleLaw`), `syncLaw`
(`ant_syncLaw`), `obsLaw` (`ant_obsLaw`; its `hfit` restated at the three roles, `∀ role` was false), `rvLaw`, `pvLaw`,
`tnLaw` (sr's, with their fail laws), and with tp's `ant_imgLaw`/`ant_srvArm` the whole `srvLawsP`; the start's heap and
a machine's give the same choices (`antTc_heap`, by conversion). `antSrvLaws_of : antOpenLaws → antSrvLaws.law`;
`hraft_antithesis_robust_nocrash_of' (HO : antOpenLaws)` in `TopLevelRobustness.lean`.

**`antOpenLaws`** (one `Prop`; for every deployment, kit names, per-server names, server `k + 1` and raft context `rc` with
the deployment's hooks, no snapshot and the kit's `snapP`, the structure `AntOpenAt`), each field from the context
`antLawCtx` = `antInv ∗ gprot.Inv ∗ tokF (.ready i) ∗ inv roleRN (roleSI …) ∗ inv antCrN (srvCrashTok rc)`:
- `lead : LeadAcc ac γr (γo i) (γd i) rc i (antLF N)` (rl);
- `rvSend`, `rvRet`, `pvSend`, `tnSend`: `ctx ⊢ RvSendH ac i`, `RvRetH ac i`, `PvSendH ac`, `TnSendH ac i` (rl);
- `ae : ctx ⊢ aeLaw tc (antWa γ)` ("Helper sr" 1-2), `rx : ctx ⊢ rxLaws tc (antWa γ)` ("Helper sr" 3);
- `apply : ctx ⊢ applyLaw tc rc.fsmOwn` (ap; `rc` is still any context with the hooks: ap may need `srvLaws` to fix
  `rc.fsmOwn`, "Helper sr" 4);
- `boot : antInv ∗ gprot.Inv ⊢ bootLaw tc rc.ownL rc.ownS (tokF (.ready i))` ("Helper fs" 5-9: the boot ticket would have
  to enter `R`, the deployment's `antRV`);
- `stWrite`, `logWrite`, `logDel`: the store laws at raft's windows (rp's route over rl's `winRole`; **not proved before
  this helper either**: rp left them to rl).

### Helper bt (2026-11-30): `bootLaw` proved (fs's four pieces); `boot` out of `antOpenLaws`

Branch `hraft-antithesis-h2b-bt/2026-11-30` (on the lead's `d07ddf567a`; shared changes:
`/shared/tmp/i68h2/bt/SHARED.md`). No axiom, premise or `sorry`; no `TopLevel*` statement text changed;
`hraft_robust`/`hraft_nocrash_robust` (and `hraft_antithesis_robust_nocrash_of'`) print `propext, Classical.choice,
Quot.sound, net.http.wp_initialize'`, as before. ~1.38k lines inserted (with moved text), 0.45k deleted.

1. **`first = 1`** (raft, `InmemStore`): the client view of the log store's contents carries `lowIndex`:
   `inmemLogsLo γs A lo` (the store's ghost now holds `(L, lo)`), `inmemLogsR γs Rb A := ∃ lo, inmemLogsLo γs A lo ∗ ⌜Rb A
   lo⌝`, `inmemLogs γs := inmemLogsR γs (fun _ _ => True)` (raft's own uses unchanged). The method specs are over
   `inmemLogsLo` (`StoreLogs`/`StoreLog`: the new `lo` is `loStore`, the Go loop's, with premise `1 ≤ first`;
   `DeleteRange`: any new `lo`; `FirstIndex`: atomically `lo`, or (the old row, no view) some index). `inmem_isLogStoreR`:
   `isLogStore` over `inmemLogsR γs Rb` for any `Rb` the stores keep and the window's deletes keep; at the bootstrap
   `Rb := loFresh` (`0` with no entry, else an entry's index) with `storesOnly` (deletes refused): after
   `BootstrapCluster`, `lowIndex = 1` (`loFresh_genesis`). `InmemStore.StoreLogs`' proof tracks `lowIndex`
   (`loK`); `LogAbs.lookup_ins` moved to `InmemStoreBase`.
2. **The pin**: `bootLaw tc P Pb Q` (was `tc ownL ownS Q`): `□ ∀ A B first r, ⌜P A B first⌝ -∗ Pb -∗ emitStep … (R ∗ Q)`;
   `Tracer.Boot.spec` takes `bootFirstIs xl ownL A fi` (the log store's `FirstIndex()` at `A` is `fi`), `⌜P A B fi⌝` and
   `Pb`. The deployment's `P` is `bootP g` (`ServerDefs.lean`: the log the configuration entry at `1`, `sstBoot`, first
   index `1`); `srvLaws`/`antRcLaws`: `∃ Qb, bootLaw tc (bootP T.γ.g) (T.rcInit i) Qb ∗ (Qb -∗ srvCrashTok rc -∗ …)`
   (the boot consumes `rcInit`, `Qb` gives back the readiness and the role pieces).
3. **The boot ticket**: the taken counter's authority `tk i` split at the start (`Start.lean`): half in node `i`'s part
   (`tkA`: half while unbooted, `n = 0`; whole after), half the server's (`antSrvPkg` → `chInit` → `rcInit`). The boot's
   registration (`ant_registerBoot`) deposits it (`bootDep`); with the node's part it finds the node unbooted (`n = 0`,
   hence idle at `0` at `bootV g`: `nodeInv` keeps `n = 0 → v = bootV`), and a second ticket is refuted
   (`tkA_ticket`). No new ghost name.
4. **The registration path**: `nodeInv`'s pending slot is `pendDep ∨ bootDep`; `antPure` gets `ReadyOk` (a ready node has a
   report taken), kept by `ready_step.law` (`SimLaws.readyStep`, `Sim/Mono.lean`'s `ready_step_holds`: `BMono` is
   indexed by the reporting node, `rnew`: only it becomes ready); `tok_stable.law`/`cp_step.law` hold for a first boot
   too (premise `ev.e ≠ boot ∨ ev.node ∉ S.ready`; `boot_mono`). `node_take`'s boot case is `sim_boot.law` (the node not
   ready: `ReadyOk` at `n = 0`), minting `Tok.ready`. **Non-boot deposits carry the node's `Tok.ready`** (`pendDep`, and
   `node_register`/`ant_register*` take it, with `ev.node = nameOf i`): so a non-boot take finds the node booted
   (`n ≠ 0`), the authority whole. The report wrappers (`antV_report`, `antV_reportKeep`, `antV_write`, `antV_keep*`,
   the tx returns and fail laws, `ant_emitStep(S)`, `ant_failStep`/`ant_failLaws`) take `tokF ac.γ (.ready (nameOf i))`
   (every proved law already had it: `rcLaws` come after `Qb`).
5. **The law** (`TracerBoot.lean`, linking by its imports): `ant_bootLaw` (`bootEv_eq`: the reported event is
   `bootEv i (bootV g)`; `repFits_boot`); `ant_rcLawsC` uses it; `AntOpenAt.boot` removed.

Shared shapes changed (for rl/ci and the lead): `bootLaw`'s arguments, `Tracer.Boot.spec`, `srvLaws`/`antRcLaws`,
`chInit`'s premise (the ticket), `antCh.rcInit` (with the ticket), `pendDep`/`nodeInv`/`antPure`, the register wrappers'
and `antV_*` wrappers' token premise (a new caller of `antV_report`/`antV_reportKeep`/`antV_write`/`antV_keep*` must pass
the node's readiness, as `iframe … Hrd`), `InmemStore`'s specs, `BMono`'s node index, `SimLaws.readyStep`.


### Helper ci (2026-11-30): the monotone commit-index lower bound (ap's item 2), raft side, proved

Branch `hraft-antithesis-h2b-ci/2026-11-30`. No axiom, premise or `sorry`; no `TopLevel*` text change;
`hraft_robust`/`hraft_nocrash_robust` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`, as
before. All hraft targets, the antithesis tree (Link, TopLevelRobustness, SrvLawsLinked) and snapstore built on the
VM. ~0.6k lines changed (ap estimated 0.9-1.3k). Shared shapes: `/shared/tmp/i68h2/ci/SHARED.md`.

**What a client gets.** `cidxLb rc k` (`monoNatLbOwn rc.dur.ci k`, a new `DurNames` field, so the client names it
before `NewRaft`; authority in `cidxCell`). `isFSM … cLb` has a new last parameter and its `Apply` row hands
`cLb k`; raft passes `cidxLb rc`. `Raft.CommitIndex` takes `cidxLb rc k` and returns `⌜k ≤ c⌝`. So the traced
FSM's `Apply` (`tracedFSM.Apply.spec` takes `cidxLb tc.rc k`) knows `k ≤ c` of the commit index it reports, and
`applyLaw` now takes `⌜k ≤ uint.nat c⌝` (fs's item 2 closed).

**Raft's proof.** `setCommitIndex`'s update must show `c0 ≤ c` (and gives `cidxLb rc c`); at each call:
- boot (`restoreFromCommittedLogs`): from `0` (new premise `s.cidx = 0`, `NewRaft`'s);
- follower (`appendEntries`): the fork's guard `idx > getCommitIndex()`;
- leader (`leaderLoop`'s commit step): the commitment's index has a `mono_nat` `γcm` (`commitInv … γcm`,
  `isCommitmentG`; `isCommitment := ∃ γcm, …` so the replication side is unchanged); the commit channel's
  notifications are lower bounds `n0 + 1` (`cmChan`, `recalculate` notifies only past the start index); and the
  main goroutine's commit index is tied to the commitment by **halving `pubOwn`** (ap's first design): `mainOwnAt`'s
  leader arm holds `pubHalf m` and, for a commit index past the election part, `pubLe γ T cidx` (within a
  publication of `T`); the leader state holds the other half with `pm ≤ n0 ∨ monoNatLbOwn γcm pm` (`leaderCm`). At
  the commit step the halves agree, `pubIs_le` bounds the commit index by `m`, and `getCommitIndex` (given
  `max(n0+1, m)`'s lower bound) returns `c ≥` it. Why halving and not a per-term name map: the halves need no
  uniqueness argument (the election already allocates `pubOwn` fresh per term, `electTerm_upd`), and the arm keeps
  only a persistent fact (`pubLe`), so the callees that frame the arm are untouched; the tie survives callees
  that re-quantify `mainOwnAt` because the value is pinned by the other half. The select reads the bag of the
  commitment it later reopens through `leaderOwnMat … n0 γcm` (`leaderOwnM_fieldsCm`; the other branches weaken it
  back, `leaderOwnMat_M`).
- One case needed a protocol fact: `appendEntries` of a server still leading `T` (its own request) may set its
  commit index to `c' ≤ lci`; `lciOk` gives a publication of some `T'' ≤ T`, and `gprot.pubIs_old_len0` (new:
  a publication of an earlier term is within the later leader's election part, from `IPub` and `ILC`) rules out
  `T'' < T` past `n0`.
- `processLogs` takes `cidxLb rc idx`; `fsmBatchP`'s items carry `cidxLb rc it.k`; `runFSM` hands it to the row.

**Not done: item 3 (the FSM position ghost `service.fsmOwn alb k ∗ appH i k`, `antRV`'s half, `applyLaw`
discharged).** Fs's item 3 still stands: `accOk_fsmApply`'s `CommitWhy` needs the flight design's `Tok.cidx`, `LeadAcc`
and `aeLaw`'s return tokens, so `antOpenLaws.apply` cannot be discharged yet; the ghost alone would only reshape
lw's per-`rc` step (`rc.fsmOwn` in `srvLaws`) without closing a law. Left for whoever closes those tokens.

### Helper la (2026-11-30): `pvSend` discharged (raft's `pvOwn`); `LeadAcc`, `tnSend`, `rvSend` analysed, not built

Branch `hraft-antithesis-h2b-la/2026-11-30` (on rl's `cdd7b6a612`, bt's `e4855d2f07` merged; shared changes:
`/shared/tmp/i68h2/la/SHARED.md`). No axiom, `sorry`, premise of a top-level statement or `TopLevel*` text changed.

- **`PvSendH` discharged, field `pvSend` dropped** (rvOwn's precedent, approved hook class; kits mechanical). Raft's
  transport contract `isTransport x γ hk snapP i rpcCh pvd` takes a 7th argument, the server's `rc.pvd` (raft passes
  it: `NewRaft`'s spec, `isRaft`), and its `RequestPreVote` the sender's premise `⌜pvOwn pvd rq⌝` (pre-vote enabled,
  `pvd = false`; term and last entry below `2^63`). `preElectSelf` takes `rc.pvd = false` (`runCandidate` calls it only
  then: its join keeps `b = true → pvd = false`) and proves `pvOwn` (`srvOwn_facts_R`, new gprot `srvOwn_lastTerm` /
  core `srvOwn_lastTerm_R`: the last entry's term is at most the term). The kit transport ignores the premise
  (`Transport_isTransport` for any `pvd`; the kit servers pass `false`); the traced transport passes it to `pvLaw`'s
  send step (`tracedTransport.RequestPreVote.spec`'s premise); `ant_pvSend`/`ant_pvLaw` take `tc.rc.pvd =
  !ac.cfg.preVote` instead of `PvSendH` (deleted). The deployment supplies it: `srvLaws`/`antRcLaws`' per-context
  premise gains `rc.pvd = !T.ac.cfg.preVote`, which `server.lean` proves for `rcOf … (!dv.PreVote')` from
  `antSrvShare`'s new fact `T.ac.cfg.preVote = D.preVote` (the start: `simp`) and `deployRepr`'s `v.PreVote' = D.preVote`.
- **`LeadAcc`: not built; why the client alone cannot do it, and the raft export it needs.** At the first `leader`
  report the acceptance needs the view `(T, T, i, llog T)` (with the view-lending variant of `antV_reportKeep`, that is
  the image `M i` with `ub = vterm = T`, `sc = i`; `ImgOk` and gprot's `ICurrent`/`lastTerm` then give `llog T`), `T`
  the term of `LF`'s `voteQuorum`, and the role reported `candidate`. Every client-side route found needs to know, at
  the report, that the image has not moved since raft's `setState(Leader)` (or since the candidacy's last election
  write). The writes that move it are visible to the client (store laws, `antV_write`, `ant_imgLaw`) and each is
  deposited at the cell's role (rp's protocol), but the client cannot tie a deposit's role quarter to the epoch of the
  role mirror: `roleLaw` runs at `setState` without raft's role ghost, so it cannot see the windows' quarters that are
  out (a window opened at `Candidate`, its quarter not yet deposited, is invisible to `roleLaw(Leader)`); and a sync
  that reports `leader` off the main goroutine (between `setState(Leader)`'s store and its observer) holds none of raft's
  view. Two raft exports would close it, each ~0.3-0.6k raft-side, then ~1-1.5k client: **(A)** `roleLaw` is lent the
  whole of `rc.dur.role` (main's half and the cell's: `raftState.setState`'s callback gets the cell's half) so that the
  client's role invariant can refuse a `setState` while a deposit is out, plus deposits made at the sync's peek (rp's
  protocol changed: pending deposits) and an epoch in the mirror (`γm`, a client name per server in the hooks); or
  **(B)** a role-conditioned fact readable at the peek: a ghost `rc.dur.lt : Option Nat` with halves in `stateCell`
  (`some T ↔ Leader`, with `leaderIs γ T i ∗ voteIs γ i T i`) and in `durBody` (`some T → X.s.term = T ∧ X.tp = none`),
  updated by `setState` (opening `durBody`) and checked `none` by `setCurrentTerm` (premise `st ≠ Leader` for the
  same-value rewrite too), with `Raft.State()`'s third form lending the cell's `lt` half. (B) is the smaller and keeps rp's
  protocol; the "role reported `candidate`" half still needs the client's record of the last election write
  (`roleSI` field set by the elect store law, cleared by `roleLaw`), which is the store laws' (helper sl) to set.
- **`TnSendH`, `RvSendH`: not built; each needs raft to carry a client token** (the brief's route). `RvSendH`: the
  vote fact `voteFactOf i T li lt` and `Tok.term i T` are minted at the election's `CurrentTerm` report (store law), but
  nothing links them to `rvReq`'s `candIs γ i T li lt` client-side (`candIs` is made at the atomic store, after the
  report; the image law sees the write, not `li lt`). Channel: the stable store contract's `SetUint64` post (raft side)
  gives, for a `.term .elect` window, `hk.net.term i (s.term+1) ∗ hk.net.vote i (s.term+1) |s.log| (lastTerm s.log)`
  (the store law produces them from the report's minted tokens; kits `True`), `setCurrentTerm`'s post returns them,
  `electSelf` passes them to `RequestVote` (a transport premise, as `rvOwn`): est. 0.4-0.7k. `TnSendH`: `Tok.leader i T`
  is minted at the leader report; the noop append (`runLeader`'s `dispatchLogs`, before `leaderLoop`) is synced at
  `Leader`, so the log store's `StoreLogs` post for `.app` windows can give a new persistent hook `hk.elect.led i T`
  (store law: `Tok.leader i s.term` from the view, role `leader` by `roleOkV`), carried by `runLeader` → `leaderLoop` →
  `leadershipTransfer` → `TimeoutNow`'s premise: est. 0.4-0.6k (both after sl's store laws, which produce the tokens).

### Helper ae (2026-11-30): `aeLaw` over the tracer's tokens; the kit transport carries `aeFail`; the sender's premise

Branch `hraft-antithesis-h2b-ae/2026-11-30` (on the lead's `910a89501b`; shared changes `/shared/tmp/i68h2/ae/SHARED.md`,
hook-class packet `/shared/tmp/i68h2/ae/PACKET.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*`
text change; `hraft_robust`/`hraft_nocrash_robust` (and `hraft_antithesis_robust_nocrash_of(')`) print `propext,
Classical.choice, Quot.sound, net.http.wp_initialize'`, as before. ~0.75k lines. VM-built: raft `Link`, hraftnet
`TopLevelRobustness`/`TopLevelWitness`, snapstore `Link`, antithesis `Link`/`TopLevelRobustness`/`SrvLawsLinked`;
`etc/tier-check.py --check` ok.

**Done.**
1. **The kit transport carries `aeFail`** ("Helper sr" 1., approved item 1): `rpctransport/Facts.lean`'s `aeFailW` (the
   wire answer's witness, at its `lastLog`), in `raftSvc`'s AppendEntries answer; `RaftRPC.AppendEntries.spec` gives it
   from raft's `aeRespQ`, `Transport.AppendEntries.spec` decodes it into `aeFail γ (wa j).ns rp …`; the pipeline and the
   kits' `isTransport` ignore it. `aeLaw`'s return step takes the wire's `aeFail` (at `(wa j).ns`, the deployment's `true`
   = raft's `noSnap`).
2. **The sender's premise** (approved item 2's raft side, with `rvOwn`'s class): `isTransport x γ hk snapP i rpcCh lciP`
   (new parameter, after la's `pvd`: merged `isTransport x γ hk snapP i rpcCh pvd lciP`; raft's `lciP := cidxProv γ rc i`), whose AppendEntries takes `⌜snd = i ∧ j ≠ i⌝ ∗ leaderIs γ T i ∗
   lciP lci` (`replicateTo`: `setupAppendEntries`' `cidxProv` and `replShared`'s `j ≠ i`; `heartbeat`: `lci = 0`). The
   tracer's `aeOwnP` (TxDefs) carries it to `aeLaw`'s send and return steps. The kit transport proves it for every `lciP`.
3. **gprot `AeBounds.lean`**: a valid request against one lower bound `σ` (`aeValid_get(_send)`: `AEok σ`, `σ.leader T =
   i`, `j` a server, the commit index within `i`'s durable prefix from `cidxProv`'s `durLb`) and its numbers below `2^62`
   (`AEok_bounds`, `llog_term_le`: a leader log's terms are at most its term).
4. **`aeLaw` for the deployment** (`antithesis/TracerAe.lean`, linking): `ant_aeSend` (`sim_sendAppend`; the request as
   the checker reads it, `aeReqV_eq`; the copy ticket minted and put on the wire, `cpOk_send`/`cpOut_send`, with the
   term token), `ant_aeReturn` (refused: `sim_returnFree`; succeeded: `sim_returnAppend` with the wire's ack token and the
   leadership; raft gets `respAnn` and `aeFail`), the fail law (sr's), `ant_aeLaw`. **Over one hypothesis** `AeSendH ac rc
   i` (`□ ∀ T lci, leaderIs γg T i -∗ cidxProv γg rc i lci -∗ |={⊤}=> Tok.leader i T ∗ Tok.term i T ∗ Tok.recd T lci`), now
   `AntOpenAt.aeSend` (the field `ae` is gone). As `TnSendH`, it is false as stated between an election and its leader
   report (no request is sent then): the leadership token must come from helper la's hook (`led i T`, the leader report's
   token carried to the replication), which replaces `leaderIs` there.

**Left, with sizes.**
- *`AeSendH`'s `Tok.leader`/`Tok.term`*: helper la's route (the hook carried from the leader report to `runLeader`'s
  replication and heartbeat, then a transport premise as here): with `TnSendH`, est. 0.4-0.6k (la's).
- *`AeSendH`'s `Tok.recd T lci` from `cidxProv`* (no other source: `sim_sendAppend` takes `over T ∨ RecOk ∨ LedOk`), per
  case of `cidxWhy`: (a) `lci = 0`: `RecOk` directly (an acceptance variant, ~50); (b) boot: unreachable (the deployment's
  `RestoreCommittedLogs` is off): `tracerHooks`' `commit.boot := False` and `NewRaft`'s premise, ~50; (c) leader case
  (`cidxLead … T'`): `LedOk` from `ledCommit`'s quorum (`matchJ`'s ack disjunct is the responders' `respTok`; its install
  disjunct must be refuted: raft adds `⌜hk.noSnap = false⌝` to it, `sendLatestSnapshot` knows it, ~0.1k), the quorum's size
  from `FixedCfg`, `T' ≤ T` raft-side (the commit index was read before `replicateTo`'s term check: `leaderIs γ T' i`
  gives `termLb γ i T'`, the check's read gives `T' ≤ T`, ~0.15-0.3k), client ~0.3k; (d) follower case (`fseen` of a
  request of `T_f ≤ T` with `c ≤ lci_f`): the request's `Tok.recd T_f lci_f` (if the wire and `fseen` carried it) is not
  enough, its `over T_f` disjunct does not give `over T`; it needs the reply's `Tok.cidx i c` and a Sim invariant that a
  commit index is recorded at its node's current term (`RecI S currentTerm[k] commitIndex[k]`, which `TokOk`'s ack case
  suggests): Sim-side, unsized (~0.3-0.6k). In all ~1-1.5k after la.
- *`rx`* (not started): every reply obligation (all four kinds) reports a commit `c` with `cidxProv`, so it needs the same
  commit-reason machinery as (c)/(d) (`accOk_replyAppendOk`, `accOk_replyVoteLed`, …), plus the flight design (the
  deployment's `req`/`flight`/`done` hooks holding the client's ghost of the request in flight, `respLaw` then its
  obligation; the copy ticket kept with the flight): est. 1.5-2.5k.
- *`apply`* (not started): the FSM position ghost needs `antRV` to hold the `applied` half (every report wrapper of
  `TracerInv` keeps it: a ripple through `antV_report`/`antV_reportKeep`/`antV_write`), `applyLaw`'s post to move it,
  `tracedFSM.Apply`/`tfsm_isFSM` reshaped and `srvLaws` fixing `rc.fsmOwn` (server-local `alb`: `LawCh` names the half,
  `rcOf` composes it): ~0.6-0.9k, then its `CommitWhy` from the same machinery (`.seen` needs `Tok.cidx`).

### Helper sl (2026-11-30): the store laws, but the election's, the own vote's and the follower's windows

Branch `hraft-antithesis-h2b-sl/2026-11-30` (shared changes: `/shared/tmp/i68h2/sl/SHARED.md`; packet entry:
`/shared/tmp/i68h2/sl/PACKET.md`). New `antithesis/TracerStores.lean` (linking, in `etc/tier-linking.txt`). No axiom,
premise of a top-level statement, `TopLevel*` text change or `sorry`. ~1.6k lines inserted (1.4k the new file).

**Proved** (`ant_stWriteLaw`, `ant_logWriteLaw`, used in `ant_rcLawsC`): `stWriteLaw` at every `stWin` window but
`stWinRest`'s, `logWriteLaw` at every `logWin` window but `logWinRest`'s:
- the vote's two writes for another server (`ant_stVoteTerm`, `ant_stVoteCand`: the vote fact from the window's
  `pendAnn`, the candidate stored from `winPure`, the view's vote token minted), an adoption and the unchanged term
  (`ant_stTermSet`: `accOk_stableSetAdoptN`, the term token of any name, whose position is a server's other than the
  node's; `accOk_stableSetSame`), `NewRaft`'s rewrite (`ant_stSame`), a leader's append (`ant_logLeader`:
  `accOk_logStoreLeader'`, the leadership from the window's `leaderIs` via `psLb_leaderIs`, stable as a lower bound
  of the term); a configuration entry's append is refuted (`cfgFixed`), a delete's window is no append's;
- the machinery: `antV_writeV` (tv's `antV_write` with the acceptance lent the view half and any `f`, `RepAccV`),
  `winRes_view`/`srvVq_view`/`stVq_view` (rw's `ant_winView`, now generic in what the window lends), `ant_winBack`
  (the window back after the deposit, rl's `ant_winWithdraw`, or with `pre`), `ant_syncPlain`.

**Shared changes** (SHARED.md): raft's `stWin` third disjunct is `CurrentTerm`'s only (hook class; packet); 
`stWriteLaw tc b0 …` (the tracer's `bootTerm`; a write not waiting for `Attach` is `CurrentTerm := b0`, from Go's
`pre`), the deployment's at `W64 1`; the laws' step gets raft's crash invariant `srvDurInvRaw` (`srvLaws`,
`antRcLaws`, `antLawCtx`); `antRV` keeps `1 ≤ term < 2^63` (so a `pre` write is never an adoption); `ant_syncDep`'s
no-deposit branch carries `pre = true`.

**Left** (`AntOpenAt.stWrite`/`logWrite` now at `stWinRest`/`logWinRest`, `logDel` unchanged):
1. the election's term write (`.term .elect`): with pre-vote off (`rc.pvd`, la's `rc.pvd = !preVote`) it is direct;
   with pre-vote on raft gives `pvQuorum` (the pre-grant tokens, a quorum of the fixed configuration: the same
   counting as `LeadAcc`'s `voteQuorum`, la) or `tn` (the TimeoutNow token; the law needs the view's `xfer`, which the
   TimeoutNow reply's report sets: the `rxLaws` design). la's route (B) also wants this window's post to hand raft
   the vote fact and term token for `rvSend`: the remainder's.
2. the own vote's writes (`c = i`): the law needs the election's vote fact (`voteFactOf i T li lt`), minted at the
   election's report; raft's `pendAnn` gives only `c = i`. Needs the token carried from the election's write to
   `persistVote` (la's channel for `rvSend`, the same token).
3. the follower's append (`.fstore`) and truncation (`.trunc`, `logDel`): `sim_logStoreFollower`/`sim_logDelete` need
   the view's `flight` (the request in flight, set by the receive's report): the `rxLaws` flight design.
4. `logDel`'s install discard and compaction: need raft's `noSnap = false` in those windows (hook class: the install's
   `InstallBase` has it, the compaction after a successful snapshot), not built.

### Helper lb (2026-11-30): `LeadAcc` by route B, a gap found; stopped before building

Branch `hraft-antithesis-h2b-lb/2026-11-30` (notes only; full text in `/shared/tmp/i68h2/lb/SHARED.md`).
`LeadAcc` needs (a) raft's durable state at the first `leader` report (term `T`, no pending step, `leaderIs`,
`voteIs`), which route B's `lt` ghost gives, and (b) the role reported is `candidate`. Route B plus a client
record of the last election write does not give (b). The client must learn, at `roleLaw(Candidate→Leader)` or at
the report, that an election write was reported **in the current Candidate stint**, and only raft's program order
says so. Here is a run that every stated raft fact allows, B included: the election write of `T` is reported;
then `setState(Follower)` and a follower report; then `setState(Candidate)`, with no observer report and no sync;
then `setState(Leader)` at `T`. The durable facts hold, but the role reported is `follower`. A persistent client
token can be reused in a later stint. The client cannot revoke an exclusive token that raft holds.

What closes it is a raft-side certificate:
- a ghost `cd` bundled with main's role half (`roleH`, in `mainOwnAt` and `setState`'s spec), so every step-down
  hands it to `roleLaw`;
- the election commit's `imgPost` sets it (from the report's `ar`);
- `runCandidate`'s election phase carries it to `setState(Leader)`.

That is ~1.2-1.6k lines raft-side, plus B (0.6-1k) and the client (0.8-1.2k): over the 2.3k budget.
**Lead's decision.**

Re-derived after the coordinator's review. Raft's Go reports every `setState` after `Attach` synchronously through
the observer, so the stint certificate is not needed. Role-equality is enough: the role last reported equals raft's
role at every `setState` from `Attach` on. The specs do not carry it: `Raft.observe.spec` and
`RegisterObserver.spec` do not say a registered filter runs. The fix is an observation token, `obsDue` from
`roleLaw` through `observe`, turned into `obsDone` by the filter and handed back at the end of `setState`,
~0.3-0.5k raft-side. With B and the client that is 1.7-2.7k. Details: `/shared/tmp/i68h2/lb/PROGRESS.md`.

### Helper mx (2026-11-30): the merge of ae and sl; `Tok.recd` from `cidxProv`, but the follower case

Branch `hraft-antithesis-h2b-mx/2026-11-30`. Merges: ae `ebb3751956` (`04e8bf83bd`: `isTransport x γ hk snapP i rpcCh pvd
lciP`, la's `pvd` then ae's `lciP`) and the lead's `c1fc6215f3` (sl's store laws; `1a62384d53`). Step 2: `33863379d4`
(shared changes `/shared/tmp/i68h2/mx/SHARED.md`, packet `/shared/tmp/i68h2/mx/PACKET.md`). No axiom, premise of a
top-level statement, `sorry` or `TopLevel*` text change; `hraft_robust`/`hraft_nocrash_robust` (and
`hraft_antithesis_robust_nocrash_of(')`) print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`. ~0.45k
lines (495 inserted, 65 deleted). VM-built: raft `Link`, hraftnet `TopLevelRobustness`/`TopLevelWitness`, snapstore
`Link`, antithesis `Link`/`TopLevelRobustness`/`SrvLawsLinked`; `etc/tier-check.py --check` ok.

**Done** (ae's table, cases of `cidxProv` at a send of `T` by its leader `i`; `sim_sendAppend` takes `over T ∨ RecOk ∨
LedOk` at `T' ≤ T`):
- *`lci = 0`*: `RecOk` directly. The acceptance variant is `accOk_sendAeW` over a case `AeWhy` (`recd`, `zeroC`,
  `led T' Q`): per case, its tokens (`Tok.recd`, none, the quorum's acks) and its protocol premise (`lci = 0`, `T' ≤ T ∧
  Q ≠ [] ∧ LedA`).
- *boot*: refuted. `tracerHooks`' `commit.boot := False` (`NewRaft`'s premise takes `RestoreCommittedLogs = false`, as
  before). The kits keep `True`: their `isTransport` ignores `lciP`, so they need nothing.
- *leader*: three steps.
  1. Raft refutes `matchJ`'s install case: it now carries `⌜rc.hk.noSnap = false⌝`, which `sendLatestSnapshot` knows.
  2. Raft shows `T' ≤ T`. The transport's `lciP` takes the term, and raft passes `cidxProvLe γ rc i T lci`, `cidxProv` with
     the leader case bounded. `replicateTo` makes it from `cidxProv_bound`: a leader commit's `leaderIs γ T' i` is a lower
     bound of `i`'s term (gprot `leaderIs_termLb`), so the final term read, at least `max T T'`, returning `T` gives
     `T' ≤ T`.
  3. The client builds `LedOk`. `matchJ_acks` turns the quorum but the leader into the responders' ack tokens
     (`respTok`). gprot `ledCommit_get` gives the leader commit's facts at a state later than the send's: the quorum is
     among the servers, and with `cfgFixed` the configuration entry is the genesis', so `|srvs| < 2|Q|`.
     `|srvs| ≥ 3` (`wellFormed`) makes the quorum but the leader nonempty, and its first ack gives the leadership of `T'`
     reported (`ackTok_leader`).
  `ant_aeWhy` assembles the cases; `ant_aeSend` uses it. `AeSendH` keeps `Tok.leader`/`Tok.term` (lb's; its premise is
  now `cidxProvLe`).

**Left.** The *follower* case is the open `AntOpenAt.aeFol : ctx ⊢ AeFolH` (`□ ∀ T lci, leaderIs γg T i -∗ durLb γg i lci
-∗ cidxFol γg rc i lci -∗ |={⊤}=> Tok.recd T lci`). As ae found, the follower request's own `Tok.recd T_f lci_f` is not
enough: its `over T_f` does not give `over T`. Two things are needed:
- a Sim-side invariant: a node's commit index is recorded at its current term (`RecI S currentTerm[k] commitIndex[k]`);
- the tokens that reach it at the send: the reply's `Tok.cidx i c`, carried by the flight or `fseen`, which is `True`
  now, and `T_f ≤ T` from the same term read (`cidxFol`'s `termLb γ i T_f`, as `cidxProv_bound` does).
Unsized; it overlaps with `rx`'s commit machinery (`CommitWhy.follower`). `ledCommit_get` and `matchJ_acks` serve `rx`'s
`CommitWhy.leader` as they are.

### Helper fl (2026-11-30): the request in flight, stopped at the design (the reply's freshness needs raft contract changes)

Branch `hraft-antithesis-h2b-fl/2026-11-30` (notes only; packet `/shared/tmp/i68h2/fl/PACKET.md`). Nothing built; no
axiom, premise, `sorry` or statement change.

**What `rx` needs.** Every success reply law (`sim_replyAppendOk`: view term = the request's, `agree` of the view's log;
`sim_replyPrevote` granted: view term ≤ `T`, up to date; `sim_replyVote` granted: the vote token at the view;
`sim_replyTimeoutNow`: `tnIn → candidate`) reads the reporting node's view at the `rpc.reply` report, which must be raft's
state at `Respond`. The view is raft's current durable state whenever the report state is idle (rw's `ant_winView`, the
crash token), so what is needed is a **freeze**: no durable write is reported between `Respond` and the reply's report.
Go gives it (every write's `beforeWrite` runs `flushReply` under `replyMu`; raft's main goroutine both answers and writes);
the failure replies need only monotone facts (`rt ≤` the view's term, from a term lower bound) and need no freeze.

**Why no flight/done ghost gives the freeze over the present contracts** (each step checked against the code):
1. At the writer's flush, the default branch (`wp_select_nonblocking_alt`: not-ready witnesses, so the answer channel is
   empty then) must show no answer is pending. Raft's response channel is an `isChanBag` (persistent): modularly raft, or
   anyone holding it, may have received the answer, kept it, and re-sent it later, after a write; "the channel is empty"
   cannot rule that out (separation logic cannot prove a token's absence, and the bag invariant counts nothing). The
   Spsc idiom (exclusive producer and consumer tokens, sent and received lists in the invariant) would: C1.
2. Between the flush and the write's report no answer may come. The writer can deposit its window's `sv` quarter (every
   window but `NewRaft`'s `pre` write lends one) in a client invariant; an answer meeting it must refute it, so `respLaw`
   must be lent raft's whole main view `ghostVar rc.dur.sv 1` (`respFire` holds `srvV` and durCore's half): C2. (`pw`
   does not serve: the vote-candidate window lends none, and halves at equal values do not conflict.)
3. The answer (`done`, made by `respFire`) is made before `Respond`'s send; a flush between the two finds the channel
   empty with the answer already made, past C2's check. The answer must be made inside the send's atomic update: C3. The
   channel idioms' invariants are `inv nroot`, which contains `durN` and `antN`, so `respFire` cannot run inside the send
   AU as it stands: C3 needs the idioms' namespace narrowed (Perennial) or another ghost step.
Sizes: C1 0.3-0.5k (every `RespChan` maker: the kit transport; `Respond`; the handlers' `rpcP`), C2 ~0.1k, C3 unsized
(Perennial namespace change or redesign), the client side 1.5-2.5k (flight invariant with lock slot and write epoch,
`beforeWrite`/`flushReply` specs, every store law's deposit and withdrawal, the rx laws over mx's `CommitWhy` tokens, the
copy ticket in the obligation). **Lead decision.** A Go change to the tracer would change the program, hence the
statement: not proposed.

**The windows** (`logWinRest`'s follower append and truncation, `logDel`'s follower truncation) need only that the
window's flight token names the view's flight (`NodeV.flight`, set at `rpc.recv`), not the freeze; but the token must be
exclusive and come back on every answer: raft's error answers (`rpcRespP`'s `errOk` branch) carry no `done`, so a flight
token dropped on an error leaves the client's half stranded and the next delivery cannot reset it. Needs `done` (or the
token) on the error branch too, a raft contract change of the same class (small), or the flight ghost per delivery with
the freeze's exclusivity above. Not built.

**Revision (same day, after the lead's decision: C1, C2 approved, C3 replaced by "main holds `sv` through Respond").**
That fact is true but unusable: no invariant holds raft's `sv` and a writer's quarter together. The packet's revision
proposes C3'': `respLaw` keeps main's `pw` half (at `none`) in the client's flight invariant until a post-send client
law `sentLaw` takes raft's spsc producer token in exchange; winRes windows (`pw` half at `some p`) then conflict both
ways. Also found: a second gap (raft's state at Respond is never compared with the image, so the freeze alone does not
give the view's facts at the reply): C2' lends `respLaw` durBody's image quarter and the couplings at A. Writes off the
main goroutine: compaction (`logWin`'s `.del false`, snapshot goroutine), refutable only once that disjunct states
`noSnap = false`. Nothing built; the lead's confirmation of C2'/C3'' asked.

**Built (same day, after the lead's confirmation of C1, C2', C3'', the compaction disjunct): C1.** `iface/Net.lean`'s
`respCh γc ch P` (Perennial's `Spsc`, never closed, the producer's token at `[]`) replaces the response channel's
`isChanBag` in `aeRpcP`/`rpcP`/`isRpcP`/`hbRpcP`; `RPC.Respond` returns `respSent` (the token at the value sent); the
kit transport and the tracer's flight cell keep the consumer's token (`TxDefs`'s `spsc_nb_recv_au_alt`). Raft, the
kits and the antithesis tree build; the axioms are unchanged. Left: C2'/C3'' (its concrete statement:
`/shared/tmp/i68h2/fl/PROGRESS.md`; main holds `pw` whole at every `Respond`, so `respLaw` keeping half of it also
stops raft's own windows until `sentLaw` gives it back), the compaction disjunct, the client.


### Helper ev (2026-11-30): the election windows and `rvSend` discharged; the transfer's election left

Branch `hraft-antithesis-h2b-ev/2026-11-30` (on the lead's `2fbcf5ef0c`; shared changes `/shared/tmp/i68h2/ev/SHARED.md`,
hook-class packet `/shared/tmp/i68h2/ev/PACKET.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*`
text change; `hraft_robust`/`hraft_nocrash_robust` (and `hraft_antithesis_robust_nocrash_of(')`) print `propext,
Classical.choice, Quot.sound, net.http.wp_initialize'`, as before. ~0.6k lines (594 inserted, 238 deleted, 39 files).
VM-built: raft `Link`, hraftnet `TopLevelRobustness`/`TopLevelWitness`, snapstore `Link`, antithesis
`Link`/`TopLevelRobustness`/`SrvLawsLinked`; `etc/tier-check.py --check` ok.

**Done.**
1. **The channel (la's §2, as the window given back).** `isStableStoreH x own Ws Wb Ar Cl`: a write lends `Ws op`, the
   store gives back `Wb op`. Raft's `Wb` is `stWinB` (`stWin` whose first disjunct carries `winPost`: for `.term
   .elect`, the client's `hk.net.term i (s.term+1) ∗ hk.net.vote i (s.term+1) |s.log| (lastTerm s.log)`, else `True`).
   `setUint64_term_win` hands `winPost` to its continuation, `setCurrentTerm`'s `.elect` post returns the two tokens,
   `electSelf` passes them to its own vote (`pendAnn`'s vote is now `hk.net.vote c s.term li lt` for every `c`, the
   `⌜c = i⌝` disjunct gone) and to `RequestVote` (a transport premise after `rvOwn`). Kits: `isStableStore_trivW`
   (trivial hooks: `winPost` is `True`); the kit transport ignores the tokens.
2. **`rvSend` discharged**: `rvLaw`'s send step takes the two tokens, the traced `RequestVote` passes them;
   `RvSendH` and `AntOpenAt.rvSend` deleted (`ant_rvSend` proves `sim_sendVote` from the vote fact itself).
3. **The own vote's writes** are the other votes' (`ant_stVoteTerm`, `ant_stVoteCand` without `c ≠ i`).
4. **The election's term write** (`ant_stElect`, `accOk_stableSetElectT`: also mints `Tok.term i (T)`): the role
   reported candidate from the deposit (`winRoleOk`; a `pre` write is the boot term's `1`, never `s.term+1 ≥ 2`), and
   the checker's guard from raft's `electWhy` (`ant_electQ`): pre-vote disabled (`rc.pvd = true`, so `preVote =
   false` by the per-context premise, now `SlHyp.hpvd`), or a pre-election won: raft's `pvQuorum` now carries
   `llogPre γ (lastTerm L) L` of its log (`runCandidate` reads it at its start), so under `cfgFixed` its quorum `G` is
   among the servers and a majority (gprot `fixed_quorum_pre`, `llogPre_fixed_quorum`); `Q = G \ {i}` with each
   pre-grant token from `pgAnn`'s response annotation (`SlHyp.hresp`). The minted vote fact and term token go back to
   raft in the window (`stWinB`). Both values of `preVote` are covered.

**Left.** `AntOpenAt.stWrite` at `stWinRest`, now only the election of a leadership transfer (`electWhy`'s TimeoutNow
token `rc.hk.net.tn i`, pre-vote on): `sim_stableSetElect` needs the view's `xfer` (the binding's `transfer`), which
only the TimeoutNow's `rpc.recv` report (`tnIn`) and the following `role candidate` report set, and nothing ties
raft's `candidateFromLeadershipTransfer` to the stint the view is in: the receive's reports (`rxLaws`, helper fl's
flight design). For lc: the election's acceptance (`ant_stElect`'s `hC`) is where a client record of the last
election write could be set.

### Helper fm (2026-11-30): C2'/C3'' raft side built, the compaction's `noSnap`; the client's flight invariant not started

Branch `hraft-antithesis-h2b-fm/2026-11-30` (`a1f0086708`; shared changes `/shared/tmp/i68h2/fm/SHARED.md`, packet
`/shared/tmp/i68h2/fm/PACKET.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text change;
`hraft_robust`, `hraft_nocrash_robust`, `hraft_antithesis_robust_nocrash_of'` print `propext, Classical.choice,
Quot.sound, net.http.wp_initialize'`. ~0.5k lines (501 inserted, 169 deleted). VM-built: raft `Link`, hraftnet
`TopLevelRobustness`/`TopLevelWitness`, snapstore `Link`, antithesis `Link`/`SrvLawsLinked`/`TopLevelRobustness`;
`etc/tier-check.py --check` ok.

**A gap in fl's statement, closed (hook class).** The wand `∀ r, spscProducer γc [r] ={⊤}=∗ pw ½ none` is over
raft's spsc names `γc`, which `rpcP` hides under `∃`, apart from the flight token: the client could not know they
are the names of the channel it made (two `isSpsc` on one location do not agree). Now `NetHooks.chan j m γc`
(default `True`) and `ChanAnn.ch m γc` (`raftAnn`'s is `hk.net.chan j`) end each kind of `rpcP`, under the same
`γc` as `respCh`; the handlers take it and pass it to `respLaw`; the rx laws take `γc` (deliverOne passes its `in`
channel's names) and return the token. The kit transport is generic in its wire's annotations, so `isTrans` keeps
`⊢ (wa i).ch m γc` and `rpctransport.New` takes it (hraftnet `raftAnn_trivial_ch`; antithesis `LawCh.wa_ch`,
`antWa_ch`, `antSrvShare`'s last conjunct).

**Built.**
- `respFreshImg m ok rt im` (`respFreshS` over the image: `ub`, `log`, `vterm`, `sc`); `respLaw γ rc i` lends the
  image quarter, the channel token and `pw ½ none`, returns the wand (statement in SHARED.md). `respFire` peeks the
  image (`imgQ_peek` on durCore's `imgDur`); `respFire_pw`/`respFire_any_pw` split main's `pw`, `respSent_pw` gives it
  back from `respSent`. The 12 `Respond` sites (appendEntries 4, requestVote 3, requestPreVote 1, timeoutNow 1 with
  `mainOwnAt_split_pw`, installSnapshot 3). A pre-vote grant's up-to-date check is not in `respFreshImg` (`NetMsg.pv`
  has no last entry).
- `logWin`'s compaction disjunct states `⌜rc.hk.noSnap = false⌝` (`latLb_noSnap`: a snapshot index `≥ 1` against
  `snapNone`), proved in `compactLogsWithTrailing`.

**Left.** The client: the flight invariant per server (phases idle / in flight `(m, γc)` / answered (keeps `pw ½
none`, records the image) / sent (keeps the producer token)), the deployment's `chan`/`flight`/`done`/`req`/`flightR`
in `antCh`, the writers' deposit of their window's `pw` half at `beforeWrite`'s flush, `flushReply`'s not-ready case,
then `rx` (`rxLaws tc (antWa γ)`) with mx's commit machinery; the follower windows and `aeFol`. Interface proposed in
SHARED.md. The TimeoutNow reply's `tnIn → candidate` (ev's `stWinRest`) is about the role reported, which this
interface does not give (a role peek at `Respond` would be a further `respLaw` field).

### Helper lc (2026-11-30): `LeadAcc`'s raft side built (route B as a role quarter in the crash state, the observer guarantee); the client not done

Branch `hraft-antithesis-h2b-lc/2026-11-30` (commits 02f078b430, 690e4b6394, becd985b35; lead 8e84368636 merged).
Packet: `/shared/tmp/i68h2/lc/PACKET.md`; shared changes `/shared/tmp/i68h2/lc/SHARED.md`; successor's plan
`/shared/tmp/i68h2/lc/PROGRESS.md`. No axiom, premise of a top-level statement, `TopLevel*` text change or `sorry`;
kits mechanical (`ready_trivial`); `hraft_robust`/`hraft_nocrash_robust` print the same axioms. ~0.8k lines.

- **Route B, simplified**: no `lt` ghost. The role ghost is split main ½, `state` cell ¼, crash state ¼: `durCore`'s
  term view is `tvOwn γ rc i X.s.term X.tp` (the term ghost's half and a role quarter at `st` with `ldrFacts`: at
  `Leader`, `tp = none`, `leaderIs t i`, own vote or non-voter). `setState` moves the crash state's quarter with the
  cell's (NC store); a leader's `setState` lends `srvV` (`ldrArg`, which also says `Leader` is entered from
  `Candidate`); a term step is recorded only by a role ≠ `Leader` (`setCurrentTerm`'s `.set` premise gains
  `st ≠ stLeader`). The term-commit law needs no access to the cell (la's design did). `electSelf` gives the own
  vote (`voteAgain_R`), `candPhase` carries it.
- **The observer guarantee**: hooks `ready`/`due`; `roleLaw` = cell law (consumes `ready`, mints `due st k`, `k = 1`
  only with `obsRegW`) ∧ obsBack; `cellObs` in the cell sequences role changes; `observe` turns `false` into `true`
  through the registration counter `DurNames.reg` (`obsRegW` ⇒ the map is not empty ⇒ a filter ran);
  `RegisterObserver` posts `obsRegW`.
- **The registration window** (lc's finding, the lead's go-ahead): from `RegisterObserver` to the first sync a leader
  report by the observer can follow an unreported `Candidate` (program order excludes it: the election write waits
  for `Attach` and syncs). Closed client-side by the first boot (no write reported since boot, so view = boot view
  with `vterm = 0 < term`, against the leader's facts `vterm = term`). Relies on this deployment's first boot: H4's
  crash/restart must revisit it.
- **Left**: the client (`LeadAcc`), plan in PROGRESS.md: real hooks (mirror/pending ghosts in `roleSI`), the
  role-equality invariant, the boot-view refutation, reading the crash state at the leader report; then drop `lead`.

### Helper fmc (2026-11-30): the client's flight invariant, stopped at a gap in `respLaw`

Branch `hraft-antithesis-h2b-fmc/2026-11-30` (notes only; `/shared/tmp/i68h2/fmc/{PROGRESS,PACKET}.md`). Nothing
built; no axiom, premise, `sorry` or statement change.

**The gap.** `respLaw γ rc i` is a pure `Prop` for any raft context `rc` with the deployment's hooks. It parks
`ghostVar rc.dur.pw ½ none`. The freeze needs that half to conflict with the writer's window half at the tracer's
context `tc.rc`. Nothing ties the two names: the hooks are fixed before `rc` exists, the chan token is minted at
`tc.rc`, and `rc.dur` is allocated by the server program. The parked half therefore blocks no write, and neither the
freeze nor any success reply of `rx` is provable. Proposed (hook class, packet Q1): a persistent hook
`NetHooks.tie i rc.dur`, a premise of `NewRaft` kept by `isRaft` and given to `respLaw`, set once per server by
the deployment.

**Checked for after it** (PROGRESS's DESIGN):
- The flight invariant is per epoch, with a map of pending wands, each holding its `pw` half. This covers the
  flusher receiving between `Respond`'s send and the wand.
- The flusher deposits first, then takes a `sent` phase's producer token. With it in hand, a not-ready select is
  contradictory: the `in` channel has capacity 1, so `SndCommit` is excluded. This needs `0 < chanCap` in
  `flightCell`.
- The image is frozen through `antHooks`' `ar`/`cl`, which carry the deposit token, so `ant_imgLaw`'s write steps
  see no outstanding answer.
- `deliverOne` drops the old flight cell today, so `flushReply` must return the null cell's `flightR`.
- Size with Q1: ~2-2.7k before the follower windows. fa's `AntOpenAt.appFol` is queued with `aeFol`.

### Helper fa (2026-11-30): `applyLaw` discharged over one hypothesis (the follower case), the FSM position ghost

Branch `hraft-antithesis-h2b-fa/2026-11-30` (shared changes `/shared/tmp/i68h2/fa/SHARED.md`). No axiom, premise of a
top-level statement, `sorry` or `TopLevel*` text change; `hraft_robust`/`hraft_nocrash_robust` (and
`hraft_antithesis_robust_nocrash_of(')`) print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`; raft
and the kits untouched. ~0.8k lines (TracerApply.lean 0.62k).

1. **The FSM position ghost** (ap's shape, one change: no need to fix `rc.fsmOwn` in the per-context step). A new
   `AntNames.app i` (allocated at the start with the other per-server names, `antSrvG`), `appH γ i k` its half:
   `antRV` holds it at the view's `applied`, the traced FSM's state the other (`server.lean`'s `rcOf`: `fsmOwn k :=
   service.fsmOwn alb k ∗ appH T.ac.γ i k`; `srvPiece` carries it at `0`). `applyLaw tc appH` is over the position
   (takes `appH k0`, gives `appH k`), `rcLaws` states it at `appH T.ac.γ (sidOf j)`, so it names no `rc`.
   `tracedFSM.Apply` takes the store's `fsmOwn` and `appH` apart; `tfsm_isFSM` gives `isFSM` over their product, its
   `Restore` row vacuous by `noSnap` (ap's row; `antSrvShare` now states `T.hk.noSnap = true`). Every report wrapper
   keeps the position (`antV_reportKeep`/`ant_wrStep`'s autoParam `f v`'s `applied` unchanged).
2. **`ant_applyLaw`** (`TracerApply.lean`, linking by its imports): `antV_apply` (the report moving both halves, the
   view lent to the acceptance); `apply_facts` (in one state of `gprot`: `c` within the durable prefix, the committed
   entry `e` at `k`, no command between `k0` and `k`, `c` and `e.term` below `2^62`); `ant_viewNow` (the view's log
   is raft's at a state later than given ones, the σ link's image quarter and `gprot.psLb_img`), so by `dur_C` the
   view's log has `e` at `k` and no command between; `ant_applyWhy` by `cidxWhy`: `c = 0` and boot refuted; a
   leader commit by mx's `matchJ_acks`/`ledCommit_get` (no `LeadAcc` needed: the leadership token comes from the first
   ack, `ledOk_acks`; `T ≤` the view's term from `leaderIs` at the later state); a follower commit by the hypothesis
   below; `accOk_applyW` (`sim_fsmApply.law` by `ApWhy`: `seen c'`, `led T Q`, `fol …`).
3. **Left: `AntOpenAt.appFol : ctx ⊢ AppFolH`** (replaces `apply`): a follower commit `c` (`cidxFol`) applied finds,
   at the view, either the commit already reported (`Tok.cidx i c'`, `c ≤ c'`: the request's reply was reported) or
   the request in flight in the view covering `c`, with `sim_fsmApply`'s third arm's facts at a lower bound. Helper
   fm's flight design should give it (both disjuncts: after the reply's report the flight is gone).

**Update (same day): Q1 approved and built** (`148b4ddcb6`, ~40 lines, hook class; fa's `c83ce580e3` merged first).
- `NetHooks.tie i g` (default `True`); `srvDurInv` keeps `□ rc.hk.net.tie i rc.dur.pw`. `NewRaft` takes it after
  `imgLaw`, and `respLaw`'s premise gets it.
- Kits: `RaftHooks.tie_trivial`. Antithesis: `rcLaws` gives it to the server's `NewRaft` call. The deployment's tie
  is still the default `True`.
- All hraft targets and the antithesis `Link`/`SrvLawsLinked`/`TopLevelRobustness` build. The three theorems' axioms
  are unchanged.

Steps 1-4 were not started; this session's context ran out. The successor's recipe is in
`/shared/tmp/i68h2/fmc/PROGRESS.md`: first the deployment's tie over a fourth per-server name in `SrvLawsLinked`
(`dghostVar (γt i) discard (some pw)`, set by the per-context step), then the flight invariant.

### Helper fo (2026-11-30): `aeFol` narrowed to the follower reply's record; the Sim side done, the carrying left to `rx`

Branch `hraft-antithesis-h2b-fo/2026-11-30` (on the lead's `c83ce580e3`; shared changes `/shared/tmp/i68h2/fo/SHARED.md`,
raft packet `/shared/tmp/i68h2/fo/PACKET.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text
change; ~0.1k lines.

**The Sim invariant.** Helper mx asked for "a node's commit index is recorded at its current term". It exists and is
proved: helper sf's `SimC.cidxRec` (`RecI S currentTerm[k] commitIndex[k]`). The checker's state keeps it.

**ae's gap is a token-kind gap.** `Tok.recd T c` means `over T ∨ RecI S T c`. Its `over` disjunct keeps no record, so
a follower request's `Tok.recd Tf lci_f` can't give `RecI` at the later leader term `T`. That is also true of the
real run: if the request was sent with `Tf` over, nothing recorded `lci_f`. The request's own token is the wrong
source. The record comes from the follower's success reply. There (`sim_replyAppendOk`) the view's term is the
request's `Tf`, nothing is announced, and the reply mints `Tok.cidx i c`. So `cidxRec` gives `RecI S' Tf c`, which
is stable and monotone in the term. The new token `Tok.reci T c` (meaning `RecI S T c`, no `over`) holds it:
- `reci_of_cidx`;
- `accOk_replyAppendOk` mints `.reci v.dur.term c` as its third token;
- it is stable in `tokOk_step` and `tokOk_gc`.

**Raft** (packet R-fo1). `cidxProvLe`'s follower disjunct is now `∃ Tf, ⌜Tf ≤ T⌝ ∗ cidxFolAt γ rc i Tf c`, where
`cidxFolAt` is `cidxFol` with the request's term named. `cidxProv_bound` proves it from the follower case's
`termLb γ i Tf`, the same term read as the leader case.

**Client.** `AeWhy.recd` is replaced by `AeWhy.fol Tf c'` (token `Tok.reci Tf c'`, premise `Tf ≤ T ∧ lci ≤ c'`;
`RecI.mono_t`/`mono_c` give `RecOk S T lci`). `AeFolH` is now `□ ∀ T Tf lci, leaderIs γg T i -∗ ⌜Tf ≤ T⌝ -∗ durLb -∗
cidxFolAt γg rc i Tf lci -∗ |={⊤}=> ∃ c', ⌜lci ≤ c'⌝ ∗ tokF γ (.reci Tf c')`.

**Left: the carrying** (not built; it is `rx`'s). The reply's `Tok.reci Tf c'` must reach the send. It is true in
the code: `i` leads `T > Tf` only after an election write, and every write's `beforeWrite` runs `flushReply`, so the
reply was reported with `c' ≥ lci` (raft's commit index at `Respond`). The proof needs:
- `fseen i m`, which is `True` today, to name a per-delivery record that the reply's report fills with the token;
- the client's flight invariant to say that a record still unfilled means no write since the delivery.

That second fact is the flush/freeze of helper fmc's design (C1, C2'/C3'', Q1's `tie`), so `aeFol` lands with `rx`,
as `appFol` does. Why the receive can't stand in for the reply: at `rpc.recv` the request's `Tok.recd Tf lci_f` gives
`RecI` only if `Tf` is not over. If it is over, refuting it needs the view's term at the receive to be at most raft's
term at handling, which is the same freeze.


### Helper lcc (2026-11-30): `LeadAcc`'s crash-state read and the raft facts it needs; the client's role protocol not built

Branch `hraft-antithesis-h2b-lcc/2026-11-30` (6119131f95, 0ffc42b538, eaf3997d30, 2423f1cec1; lead's c83ce580e3
merged). Packet `/shared/tmp/i68h2/lcc/PACKET.md`, shared changes `/shared/tmp/i68h2/lcc/SHARED.md`, the plan for
the rest `/shared/tmp/i68h2/lcc/PROGRESS.md`. No axiom, premise of a top-level statement, `TopLevel*` text change or
`sorry`; kits unchanged (defaults); `hraft_robust`/`hraft_nocrash_robust` print the same axioms. ~0.35k lines.

- **Raft (hook class)**: a hook `ElectHooks.ran i T` (persistent, timeless) is given back with the election's term
  write (`winPost`), carried by `electSelf`/`candPhase` to `setState(Leader)`, and kept with the election quorum in
  the crash state's leader facts (`ldrFacts` over `hk`): the quorum at the crash state's term, which `obsArg`'s
  `s.term` does not give at the report. The non-voter disjunct now names its election quorum's log (lc's
  `∃ L, i ∉ cfgOfC L` was unrefutable: `L = []`).
- **Client**: `TracerLead.lean`: `ant_ldrPeek` (with a role quarter at `Leader`: the image is `(t, t, i, llog t)`,
  `σ.leader t = i` in a lower bound, the quorum, `ran i t`); gprot `leader_now` (`ICurrent`, `IVotes`, the non-voter
  refuted by `fixed_mem_cfg`).
- **Design change**: the registration window is closed by `ran` (the deployment's `ran i T` will be "the role
  protocol was synced", minted at the election write's withdraw), not by the first boot: nothing for H4 to revisit.
- **Left**: the client's role protocol (mirror, pending, synced flag in `roleSI`, names packed in `γd`, the sync given
  `isRaft`/`obsRegW` through `attP`), `LeadAcc` restated over it with `ant_ldrPeek`, `lead` out of `antOpenLaws`;
  `tnSend` not started. Plan: PROGRESS.md "Left" (est. 0.7-1k lines).

### Helper rxa (2026-11-30): `rx` started: the deployment's tie, the flusher's receive with the producer's token

Branch `hraft-antithesis-h2b-rxa/2026-11-30` (shared changes `/shared/tmp/i68h2/rxa/SHARED.md`, plan
`/shared/tmp/i68h2/rxa/PROGRESS.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text change;
kits untouched; `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`. ~0.25k lines.

**Built.**
- Step 1, the tie: a fourth per-server name `γt` (allocated with the role names; `antRcInit` holds it unset), `LawCh.chan`
  and `LawCh.tie` passed to `tracerHooks` (two new optional arguments), `antCh.tie i g := dghostVar (γt i) discard (some
  g)`; the per-context step sets it to `some rc.dur.pw` and persists it, so `respLaw` at any context with the
  deployment's hooks learns its `pw` is the tracer's context's (agreement of two ties). `antCh.chan` is still `True`.
- Step 3's lemma: `spsc_nb_recv_au_sent` (TxDefs): with the producer's token at `[r]` and nothing received, a
  nonblocking receive is ready (an empty buffer contradicts the token, a closed channel parks a third half, the
  unbuffered states contradict the capacity); `flightCell` keeps `0 < cap` (`spsc_cap_of`: the spsc's channel is
  `deliverOne`'s capacity-1 channel, both read its `cap` field).

**Found** (for the successor; details in PROGRESS.md):
1. The image `.w` steps' `ar`/`cl` (`antAr`/`antCl`) are the tracer's arm slot armed with the write, which only the
   write's report arms; so the image cannot move between an answer and its reply unless a write is reported, and the
   freeze is about the write reports (the store laws' `beforeWrite` continuation), not about `ar`/`cl`. A freeze
   witness is a ghost pinning the view's `dur` (one half in the flight invariant while an answer is outstanding, the
   other in `antRV`, both needed by `antV_write`).
2. The idle cell (step 6) needs the deliverer to hold the idle flight token across deliveries (its `rxLaw` runs before
   it takes `replyMu`): `deliverOne`'s spec takes and returns `flightR null`, `flushReply` hands it back at `true`, and the
   null cell records whether it was taken; refuting a non-null old cell needs `flightR` exclusive (a law, or the cell
   holding `flightR f`).
3. The writer's flush must take a sent answer's producer token out of the flight invariant before the select, so
   `flushReply`'s spec needs a deployment step at a non-null cell with its `γi`.

**Left**: steps 2, 4-7 (the flight invariant, the deposit through `beforeWrite` to the store laws, the idle cell, the
reports over `accOk_recv*`/`accOk_reply*`); fo's `aeFol` and fa's `appFol` after it. Estimate ~2k.

### Helper rxb (2026-11-30): `rx` continued: the deliverer's idle token

Branch `hraft-antithesis-h2b-rxb/2026-11-30` (from the lead's `3abb74909e`; shared changes `/shared/tmp/i68h2/rxb/SHARED.md`,
plan `/shared/tmp/i68h2/rxb/PROGRESS.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text
change; kits untouched; `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`. ~0.2k lines net.

**Built** (step 6, tracer specs, proof-internal):
- The delivery laws (`aeRxLaw`, `rvRxLaw`, `pvRxLaw`, `tnRxLaw`) take the idle token `tc.flightR null`; the reply's
  obligation already gives it back.
- The record of "taken" is a tracer ghost Bool `γd`, not a law on `flightR` (the lead's sketch, the non-null cell holding
  `flightR f`, cannot refute the deliverer's flush at an idle cell it took itself: in its flush loop the deliverer holds
  nothing of `flightR`). `nullCell tc γd := ∃ b, γd ½ b ∗ (⌜b⌝ ∨ flightR null)`; the cell in flight holds `γd ½ false`;
  `replyInv t tc γd`, `isTracer`'s mutex `∃ γd, isMutex fm (replyInv t tc γd)`.
- `dlTok t tc b` (the deliverer's: `replyMu`, its mutex at `γd`, the other half at `b`, at `true` the idle token): `New`
  returns it at `true` (the cell idle and taken), `Transport`/`deliver` take it, `deliverOne` takes and returns it (gives the
  token to the delivery law; at the set, its half at `true` refutes a request in flight, `flightCell_set`).
- `flushReply`'s spec `∀ dl`, pre `⌜dl = false⌝ ∨ dlTok t tc false`, post `⌜dl = false⌝ ∨ dlTok t tc b`; writers
  (`beforeWrite`, `observe`) at `false`.

**Left**: steps 3b (the writer's flush takes a sent answer's producer token before the select: a deployment step in
`flushReply`'s spec at a non-null cell), 2 (the flight invariant, the `dur` pin in `antRV`/`antV_write`), 4-5 (the deposit
through `beforeWrite` to the store laws), 7 (the reports over `accOk_recv*`/`accOk_reply*`). The deployment's `flightR`
is still `True`; step 2 makes `flightR null` its idle token. Estimate ~1.8k.

### Helper rxc (2026-11-30): `rx` continued: the flusher's step (3b); a gap at the taken idle cell

Branch `hraft-antithesis-h2b-rxc/2026-11-30` (from the lead's `e4ae3832eb`; shared changes `/shared/tmp/i68h2/rxc/SHARED.md`,
plan `/shared/tmp/i68h2/rxc/PROGRESS.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text
change; kits untouched; `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`. ~0.11k lines net.

**Built** (step 3b, tracer specs, proof-internal):
- `flushArg tc P'` (TracerDefs), the flusher's step ending in `P'`: at the idle cell, lent the cell's idle part (`⌜b⌝ ∨
  flightR null`); at a request in flight with `in` names `γi`, before the select, `P'` or the producer's token
  `spscProducer γi [r]` of an answer sent with the way back to `P'` once the reply is reported. TxDefs
  `spsc_nb_recv_au_flush`: with the token the select is ready (rxa's `spsc_nb_recv_au_sent`), else the alternative.
- `flushReply`'s spec `∀ … dl P'`, pre `… ∗ flushArg tc P'`, post `… ∗ P'`; its callers (`beforeWrite`, `observe`,
  `deliverOne`) pass `True` (`flushArg_true`) until steps 4-5 give the writers their deposit.

**Found: the taken idle cell gives a writer nothing.** A writer's flush at a null cell must show that no answer is
outstanding. With the cell's idle token (`b = false`) the deployment sees phase idle. With `b = true` the deliverer
has taken the token and is between its take and its set (`syncRole`, the `rpc.recv` report, `Lock`). It spent the
token at its delivery law, which already minted raft's flight token (`reqAnn`'s `hk.net.flight`). The writer's window
half of `pw` (at `some p`) does not refute a sent answer, since raft took its `pw` half back with the producer's
token. In the code raft cannot have answered, because the request is handed to it after the set (`deliverOne`,
`tt.consumer <- handed`), but no ghost records the set. Proposed fix: make the set a deployment step. The null cell
always holds a second deployment token, "the cell is null" (a new `TracerCtx`/`SrvT`/`LawCh` field `cellR`, or a
second fraction of `flightR null`). A new delivery-law member `setLaw` consumes it at the set and mints raft's flight
token, so the delivery laws return `reqAnn` without `hk.net.flight`. The reply obligation gives it back. Then phase
answered/sent ⇒ the token is in the invariant, and a writer holding the cell's copy refutes them. Estimate 0.2-0.3k
lines (`deliverOne`'s four branches, the four delivery laws, `New`, the deployment's piece).

**Left**: the gap's fix, then 2 (the flight invariant, the `dur` pin in `antRV`/`antV_writeV`), 4-5 (the deposit
through `beforeWrite`: `flushArg tc (deposit)` from the store laws' window), 7 (the reports), then `aeFol`/`appFol`.

### Helper lcd (2026-11-30): `LeadAcc` proved, `lead` out of `antOpenLaws`; `tnSend` not started

Branch `hraft-antithesis-h2b-lcd/2026-11-30` (6dabc5a390, on the lead's 100249cb46). Packet `/shared/tmp/i68h2/lcd/PACKET.md`,
shared changes `/shared/tmp/i68h2/lcd/SHARED.md`. No axiom, premise of a top-level statement, `TopLevel*` text change or
`sorry`; kits mechanical; `hraft_robust`/`hraft_nocrash_robust` print the same axioms. ~1.1k lines net.

- **Raft (hook class)**: `roleLaw` is a persistent `IProp` kept in `isRaft` (a pure law cannot open the client's role
  invariant, which names raft's context: the hooks are fixed before it exists); `voteQuorum` carries its election
  log's `llogPre` (under a fixed configuration the quorum is one of every server: `gprot.quorum_fixed`).
- **The role protocol** (`TracerInv.lean`): the election hooks `antElect γd` over per-server names `RoleD` (deposits,
  raft's role mirror `m`, the pending observation `p`, the synced flag `sy`; `ran` = `sy ≥ 1`); `roleSI` keeps
  `RInv`: a pending change is to the mirror (a leader's from a candidate) and awaits an observer (`k = 1`) only once
  synced; once synced, the role reported is the mirror's or, while an observer must run, the changed-from role
  (`REq`); a sync between its read and its report (`roleMu`'s half of the sync record at `pk = none`, the sync's at
  `pk = some (st, f)`) keeps `PWin` (frozen at `k = 1` if `f`). The sync's read sets the flag (its `syncStep` is given
  `obsRegW` and `isRaft`, through `attP`/`raftOrNil`).
- **`LeadAcc`** (`TracerLead.lean`): the observer (its role quarter at `Leader`, the change's observation) and the sync
  (a frozen read of `Leader`: the mirror, hence the `state` cell's quarter, still at `Leader`) read raft's crash
  state against the view (`ant_ldrView`: the view a candidate's at the term `i` leads, the quorum, `ran`); `ran` ⇒
  synced ⇒ the role reported `candidate`; `sim_roleLeader` with its log premise from the term reached
  (`accOk_roleLeader'`), the grants from the quorum's response tokens. The sync's read of `Leader` before synced is
  refuted by `ran` too (`ant_ldrOr`): the registration window is closed by `ran`, not the first boot.
- **Left: `tnSend`** (`TnSendH`, not started). Raft must carry a leadership fact from after `setState(Leader)` to the
  transfer goroutine's `TimeoutNow` (the send may follow a step-down): e.g. a hook `led i` returned by the role law's
  observation step (`roleLaw`'s second part at `Leader`, the client having recorded the minted `Tok.leader` once the
  observer's or a frozen sync's leader report is acknowledged), through `setState`'s post, the main goroutine's
  leader facts, `runLeader`/`leaderLoop`, `replShared`/`leadershipTransfer`, to `isTransport`'s `TimeoutNow` premise;
  or la's route (the noop append's window given back, which needs a log-store `Wb` family as the stable store's).

### Helper rxd (2026-11-30): `rx` continued: the null cell's token (rxc's gap fixed); a second gap, a stale `done`

Branch `hraft-antithesis-h2b-rxd/2026-11-30` (from the lead's `3387d51571`; shared changes `/shared/tmp/i68h2/rxd/SHARED.md`,
plan `/shared/tmp/i68h2/rxd/PROGRESS.md`). No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text
change; kits untouched; `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound,
net.http.wp_initialize'`. ~0.08k lines net.

**Built** (rxc's fix (a), tracer specs and the deployment's plumbing, proof-internal):
- `TracerCtx.cellR` (and `SrvT`/`LawCh.cellR`, per server; the concrete `antCh.cellR` is `True` until step 2): **the null
  cell's token**. The idle cell (`nullCell`) always holds it; the deliverer takes it at its set (`flightCell_set` returns
  it) and gives it to the delivery law's **set step** `rxSet tc m γc := cellR ={⊤}=∗ reqAnn … ∗ chan …`, which the four
  delivery laws now return instead of `reqAnn ∗ chan` (raft's flight token exists only once the cell holds the request);
  the obligations' both cases end in `flightR null ∗ cellR` (the flight cell's step too), so `flushReply` refills the idle
  cell. `flushArg`'s idle conjunct lends `cellR`, so a writer at the idle cell can refute a request with raft. `New` takes
  `cellR`; the start's piece carries it beside `flightR null`.
- (A set step returned by the delivery law, rather than a separate `setLaw` member: the same step, and the law's
  prover can carry what it recorded at the delivery to the set.)

**Found: a stale `done` (blocks step 7 as designed; checked against raft's interface).** A reply's report needs the
answer it receives on the request's channel `γc` to be the one raft made, through `respLaw`, for this request: the
freeze (the view's `dur` pinned from `respLaw` to the report) is about that `respLaw`. But `done j m ok rt` names no
channel, and nothing in raft's interface ties the `done` an answer carries to the channel it is sent on. Raft may answer
a request with an error after its `respLaw` (`rpcRespP`'s `errOk` branch; the real `appendEntries` does, at
`processConfigurationLogEntry`'s error, after `StoreLogs`), keeping the `done` (Iris is affine), and carry it later in a
success answer to a later request with the same contents `m` (repeated heartbeats have them) on a later channel. The
client then gets a `done` whose freshness is over an older image, with writes since, and cannot fit the report. The
deployment's flight invariant cannot refute it: the stale `done` is raft's, and its channel names are unknown to the
consumer (the spsc's predicate is raft's `rpcRespP … (raftAnn …)`, the same for every channel). Proposed fix (raft-side
hook signature, proof-internal like R5/C2'/C3''): **`done` names the channel**, `NetHooks.done : SID → NetMsg →
SpscNames → Bool → Nat → IProp`, made by `respLaw` at its `γc`, and raft's channel predicate asks for it at the channel's
names: `ChanAnn.resp` takes the spsc names (`rpcP` has them, `respCh γc …`; the wire's `wa`, and every other channel,
ignore them). Mechanical but wide: `iface/Net.lean` (`ChanAnn`, `aeRespQ`…`isRespQ`, `rpcP`, `raftAnn`, `respAnn`),
`core` (`respLaw`, `respFire*`), raft's handlers' `Respond`s, the kit transports' specs (`hraftnet/rpctransport`), the
tracer's (`tracedTransport__*`, `TxDefs`, `RxDefs`, `TracerTx`, `TracerAe`): ~25 files, ~0.2-0.4k lines. Alternative,
narrower but raft-semantic: `respLaw`'s wand takes `done` back when the value sent is an error (raft does not keep it).
Either is the lead's call; with it, the flight invariant keys its phase on `γc` (`chan i m γc` the epoch's exclusive
token, minted by `rxSet`; `flight` `True`; `done` the record of `γc`'s answer with its pinned `dur`).

**Left**: the stale-`done` fix (above), then 2 (the flight invariant: phase per channel `γc`, `flightR null`/`cellR` its
idle tokens, `respLaw` parking `pw ½ none`; the `dur` pin in `antRV`/`antV_writeV`), 4-5 (the deposit through
`beforeWrite`: `flushArg tc (deposit)`), 7 (the reports), then `aeFol`/`appFol`. Estimate unchanged, ~1.8-2k.

### Helper mz (2026-11-30): lcd and rxd merged; `respLaw` takes the `done` back at an error (option (b)); (b) alone does not close the stale `done`

Branch `hraft-antithesis-h2b-mz/2026-11-30` (from the lead's `3387d51571`): merges of lcd (`5157b31144`) and rxd
(`8bff745b3f`) at `872630f8be`, the hook at `cf7e230906`. Packet `/shared/tmp/i68h2/mz/PACKET.md`, plan
`/shared/tmp/i68h2/mz/PROGRESS.md`. No axiom, premise of a top-level statement, `sorry` or `TopLevel*` text change; kits
untouched; `hraft_robust`, `hraft_nocrash_robust`, `hraft_antithesis_robust_nocrash_of'` print `propext, Classical.choice,
Quot.sound, net.http.wp_initialize'`.

**The merge.** lcd's role names `γd : SID → RoleD` and election hooks with the lead's tie `γt` (rxa): `antRcInit` is lcd's
piece (`antRcInit0`, which `roleSI_init` takes) with the unset tie; `antRoleG` over `GName × GName × RoleD × GName`; `chInit`
ends `(flightR ∗ cellR) ∗ rcInit ∗ elect.role ∗ elect.ready`.

**The hook (option (b), proof-internal, R5's class).** `respLaw`'s returned wand is `∀ r, spscProducer γc [r] ∗
(⌜r.Error' ≠ interface.nil⌝ -∗ done i m ok rt) ={⊤}=∗ pw ½ none`; `respSent_pw` is stated at a nil error
(`RPCResponse.mk resp interface.nil`, the `done` premise refuted), `respSent_err_pw` hands the `done` back at an error.
No handler changed: none answers with an error after `respLaw` (`processConfigurationLogEntry`'s spec always returns nil,
the decode's success is its premise). ~40 lines.

**Found: with (b) alone, raft can still hold a stale `done`** (hook level, checked against `respLaw`, `rxSet`, the
obligations). A request answered with an error *before* `respLaw` leaves raft its `chan i m γ_n` (affine). At a later
epoch with the same contents `m` (heartbeats) raft can fire `respLaw` twice at once, the stale `chan i m γ_n` and the
current `chan i m γ_{n+1}`, one `pw` half each, and swap the `done`s: the current channel's success answer carries the
stale-channel `done`, and the current `done` is retained once its wand fires with the success. The stale wand can then
fire only with `γ_n`'s value. If that value is the error, firing it needs the swapped `done` back, which is gone, so it
never fires and raft never writes again. Then every `done` stays fresh. But if `γ_n`'s value was a success sent without
`γ_n`'s own `respLaw`, the wand fires and the retained `done` goes stale after the next write.
A per-channel invariant cannot see this, so the client would need **epoch history**. Per ended channel, it keeps its
value (the consumer token), whether its own `chan` was consumed, and whether its reply carried its own `done`.
It also needs a global **frozen-forever** flag `F`: a reply that does not carry its channel's own `done` consumes a
`done` whose wand can never fire, so that wand's `pw` half stays in the invariant forever and every write window is
refuted. With this, a stale-`chan` `respLaw` on an error-ended channel is harmless (its wand returns the `done`), and
every other stale case sets `F`. Provable, but it is history and a global flag on top of the flight invariant.
**Option (a)** (`done` names the spsc names `γc`, `ChanAnn.resp` asks for it at the channel's names) makes every success
reply carry its own channel's `done` (one `chan` per channel, one `respLaw` per `chan`), so no history, no `F`, and (b)
is not needed. **Recommendation: (a)** (rxd's estimate: ~25 files, 0.2-0.4k mechanical lines); (b) can stay or be reverted.
**Lead's decision**; step 2 not started on either basis.
**Decision (lead, 2026-11-30): (a)**, approved as hook class (kits trivial). Not started (mz stopped for context);
TODAY/WITH/WHY/RISK and the file list in `/shared/tmp/i68h2/mz/PACKET.md`, "Hook class (a)".

**Left**: the lead's choice above, then 2 (the flight invariant), 4-5 (the deposit), 7 (`rx`), then `aeFol`/`appFol`.

### Helper da (2026-11-30): hook class (a) built: the answer's `done` names its channel

Branch `hraft-antithesis-h2b-da/2026-11-30` (mz's, merged with the lead's `9ea92ec6a8`), commit `8de70db2aa`. Plan
`/shared/tmp/i68h2/da/PROGRESS.md`, shared changes `/shared/tmp/i68h2/da/SHARED.md`. No axiom, premise of a top-level
statement, `sorry` or `TopLevel*` text change; kits trivial; `hraft_robust`, `hraft_nocrash_robust`,
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`. 34 files,
+244/-223 (with (b)'s revert).

**The hook (mz's packet, "Hook class (a)").** `NetHooks.done : SID → NetMsg → SpscNames → Bool → Nat → IProp`
(`respLaw` makes it at the `chan`'s `γc`); `ChanAnn.resp` takes the channel's names; the `*RespQ` take `γc` before `q`,
and `rpcP`/`aeRpcP`/`isRpcP`/`hbRpcP` pass the `γc` of their `respCh γc`. `hbAnn`, `antWa` and the kits' (`trivial`)
ignore it. Option (b) (`cf7e230906`) is reverted: under (a) a `done` kept after an error answer names a channel whose
producer token is spent, so it can go in no other answer.

**What (a) needed beyond the renaming.**
- A response channel's predicate now names the channel, but Perennial's `start_spsc` fixes the predicate before it
  allocates the names: `respCh_start` (`iface/Net.lean`), the same proof with the predicate a function of the names
  (recorded in `notes/perennial-changes.md`). The hraftnet transport's `deliver` and the tracer's `deliverOne` make
  their channels with it.
- hraftnet: `Transport.deliver.spec`'s `Q` takes the channel's names (post `∃ γc`); the net/rpc wire has no spsc
  channel, so a wire answer carries the annotation at some channel (`wAnn`: `failed ∨ ∃ γc, ca.resp m γc …`; the
  `Transport__*` specs' post likewise). The kits use `raftAnn trivial`, so nothing is lost.
- The tracer relays raft's channel `γi` to the wire's `γo`: the reply obligations (`aeReplyObl` …) take `γi γo`
  (`done … γi` in, `(wa tc.i).resp … γo` out), the delivery laws (`rxLaws`) quantify both, the flight steps take both;
  `flightCell` and `replyStep` are unchanged (its `Pin`/`Pout` are abstract: `deliverOne` instantiates them at `γi`/`γo`).
  The send side (`TxDefs`' laws, `ant_*Return`, `antWa_resp`) takes the wire's annotation as `∃ γo, (wa j).resp m γo …`.

**Left**: 2 (the flight invariant, now per channel: no epoch history, no frozen flag), 4-5 (the deposit), 7 (`rx`),
then `aeFol`/`appFol`.

### Helper tn (2026-11-30): `tnSend` discharged, raft's hook `led`

Branch `hraft-antithesis-h2b-tn/2026-11-30` (on the lead's 9ea92ec6a8). Packet `/shared/tmp/i68h2/tn/PACKET.md`, shared
changes `/shared/tmp/i68h2/tn/SHARED.md`. No axiom, premise of a top-level statement, `TopLevel*` text change or `sorry`;
kits mechanical (`led = True`); `hraft_robust`/`hraft_nocrash_robust`/`hraft_antithesis_robust_nocrash_of'` print the
same axioms. ~0.25k lines net (24 files).

- **Raft (hook class, lcd's route)**: `ElectHooks.led : SID → Nat → IProp` (persistent, default `True`). `roleLaw`'s second
  part (the observation's return) gives `ready ∗ ledIf hk i st` (`st ≠ Leader`, or `∃ T, led i T`); `setState`'s post
  carries it in its middle group (only `runCandidate` reads it); `mainOwn`'s leader arm keeps `∃ T, led i T`; `run` hands
  it to `runLeader`, `runLeader` to `leaderLoop`, `leaderLoop` to each `leadershipTransfer` goroutine; `isTransport`'s
  `TimeoutNow` clause takes `⌜c = i ∧ j ≠ i⌝ -∗ (∃ T, hk.elect.led i T) -∗` (`c = i` from `getRPCHeader`, `j ≠ i` from
  `replShared`). The term is existential: raft never learns the client's term, and hashicorp's `TimeoutNowRequest`
  carries none, so the checker's `⟨i, T⟩ ∈ leaders` needs only some `T`.
- **Client**: `led i T := tokF γ (.leader (nameOf i) T)` (`antElect γ γd`; `ElAt rc i γ γd` gains `led`). The leader
  reports (`ant_leadObs`, `ant_leadSync`) keep the token they mint (`ldTok_lead`, from the new view's `viewToks`); it is
  stored in roleMu's content (`antRoleR γ …`: role reported `leader` → `ldTok`) and in the due hook (`antDueS`: settled at
  `Leader`, `k ≠ 1` → `ldTok`). `ant_roleLaw` makes a change to `Leader` at `k = 1` (synced: `obsArg_ran` + `syn_or`), so
  the observer must run: it reports `leader` (minting) or finds it reported already (roleMu's token, the frozen sync's).
  The tokens ride on resources the reporter holds after the acknowledgement, not on `roleSI`, whose report-time steps
  (`roleSI_setObs`/`setSync`) come before the minting.
- `TracerTx`: `ant_tnSend`/`ant_tnLaw` over `hi`, `hld` (raft's premises); `TnSendH` and `AntOpenAt.tnSend` gone.

### Helper fv (2026-11-30): `rx` continued: the deposit leaves `[report, commit]` open; the freeze's witness

Branch `hraft-antithesis-h2b-fv/2026-11-30` (from the lead's `bdeff3dd31`; plan `/shared/tmp/i68h2/fv/PROGRESS.md`). Notes
only: no Lean change, no axiom, premise, `sorry` or statement change.

**Found (checked against `tracedLogs__StoreLogs.lean`, `StoreDefs.lean`, `core/Defs.lean`'s `winRes`/`logWin`/`stWin`/`stWinB`,
`iface/Img.lean`'s `imgLaw`, `Proto/Link.lean`'s `lkC`/`ant_imgLaw`).** Every traced write runs: the store law (holding raft's
window `Ws`/`Wl op`, whose `winRes` lends `pw½ (some p)`), `beforeWrite`'s flush (`flushArg tc P'`), the report (`emitStep`;
the law's continuation gives `Wl op`/`Wb op` back), the inner store's call with that window, its commit (the wrapper's
`ncau_arm`: raft's AU, the image step `ar → cl`, which moves `M i` and the view's `dur` together in `lkC`), then `Cl ={⊤}=∗ R`.
1. **The deposit ends at the report.** A writer that deposits its window's `pw½ (some p)` at the flush must take it back at
   the report to return `Wl op`, which the inner store needs. In `[report, commit]` the flight invariant holds no `some p`
   half, so a `respLaw` there (vacuous in Go: raft's main goroutine is inside the store call) cannot be refuted; its entry
   records the image before the write, and the reply reported after the commit is stale. Nothing else `respLaw` takes (the
   tie, `chan`, `ownL`/`ownS`, `imgQ`) conflicts with an open window, and `imgLaw` cannot open the flight invariant (its mask
   `E` is arbitrary). The flight token in follower windows (`winFlight`) covers only `fstore`/`trunc`.
2. **The freeze's witness cannot be in `antRV`.** `respLaw` must relate the image `im` it is lent to the view's `dur` it
   pins; `lkC` gives `ImgD (M i) (D i)` with `M i = im` (the client's `imgQ`), but `antRV` (the report state) is held by
   the reporter or a write's `Cl` wand, out of reach there; and the `dur` changes at the image step (inside `antInv`), not at
   a report. So the pin's other half must live in `lkC`, updated by the image step.

**Proposed (proof-internal; the lead's call).**
- (A) The traced wrappers give the inner store the window family `Wl_in op := depRcpt op` (the deployment chooses the
  inner store's family at creation; `NewInmemStore` is generic in it) and keep the window's `pw½` deposited in the flight
  invariant from the flush to the commit; the wrapper's AU (where `StoreLogs` already gets the window back, `iintro HW`)
  swaps the receipt for `Wl op` at the commit point (mask `⊤ ∖ storeN`) right before raft's AU. `isTLogs`/`isTStable` take
  two families; the store laws' continuations return the receipt; four wrapper proofs and the stores' creation change.
- (P) A per-server pin `ghostVar (γp i) ½ (D i)` in `lkC`, the other half in the flight invariant (idle) or in the
  current channel's answered/sent entry; `ar := antAr ∗ pin½`, `cl := antCl ∗ pin½` (the commit's AU lends the invariant's
  half and takes it back after raft's AU); `ant_imgLaw`/`LinkMade` update it with `D i`. At `respLaw`: pin = `D i`,
  `ImgD im (D i)`; at the reply's report: the entry's pin = `D i` = `v.dur` (`viewH`).
- Windows without `pw` (the vote's `LastVoteCand` write, `NewRaft`'s `pre`, the compaction) as fmc's design.
Estimate: (A) 0.3-0.5k, (P) 0.2-0.4k, step 2 0.3-0.4k, step 7 0.8-1.2k (over the 2k budget together).

**Left**: the decision above, then 2, (A), (P), 4-5, 7, `aeFol`/`appFol`.

### Helper fw (2026-11-30): `rx` continued: (A) built; (P) stopped at a residual gap, the commit window

Branch `hraft-antithesis-h2b-fw/2026-11-30` (from the lead's `0d78ad3875`; plan `/shared/tmp/i68h2/fw/PROGRESS.md`, shared
changes `/shared/tmp/i68h2/fw/SHARED.md`, (P)'s unfinished edits `/shared/tmp/i68h2/fw/P-wip.patch`). No axiom, premise,
`sorry` or `TopLevel*` text change; kits untouched; `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice,
Quot.sound, net.http.wp_initialize'`. +153/-61 lines (18 files).

**Built: (A), the traced stores' inner window family and commit law** (`e243c6decd`, tracer specs and the deployment,
proof-internal). `isTLogs`/`isTStable` keep their arity and hide the inner store's family `Wi` and the laws' tokens `Aw`/`Cw`;
`logWriteLaw`/`logDelLaw` take the family the report gives back (`Wi`; `stWriteLaw`'s `Wb` already was); `commitLaw Wi Wl Aw Ar
Cl Cw` (StoreDefs) swaps `Wi op ∗ Aw op` for raft's `Wl op ∗ Ar op` at the inner store's commit (the opening of its update,
`ncfupd_fupd_l`) and raft's `Cl op` for `Cw op` after raft's update (`ncau_commit`, `ncau_commit_del`); the four write wrappers
use it. The deployment passes the identity (`commitLaw_id`; `Tracer.Logs`/`Tracer.Stable` take it in `server.lean`).

**Found: (P) leaves a gap at the commit, of the same kind as fv's** (checked against `iface/Stores.lean`'s `isLogStore`,
`iface/Img.lean`'s `imgPre`/`imgLaw`, `core/Defs.lean`'s `respLaw`/`winRes`, `core/CrashLaws.lean`'s `img_open` sites). The
store contract gives raft its window back before its update (`Wl op -∗ AU`), so the commit law must hand the deposited `pw½
(some p)` back to raft at the update's opening; the image step is later, in raft's commit (mask `∅` in between: nothing of the
client's can be opened there). Between the two, the flight invariant holds neither the deposit nor (with (P)) the pin, which
the commit law lent to `ar`. A `respLaw` there (vacuous in Go: raft's main goroutine is in the store call) parks `pw½ none`,
which nothing the client holds contradicts (raft's two `pw` halves are both raft's then), and cannot record the pin; its
answer is then made over the image before the write and the reply's report is stale. The lent state also has no exclusive
token for a second opener. No client-side arrangement of deposits, receipts, pins or a flight state inside `antInv` closes it:
every one needs a client resource present from the swap to the image step, and the window must be raft's in between.

**Proposed (raft-side, hook class R9; the lead's call): raft lends its `pw` half to the image law at a write's step.**
`imgPre (.w op)` adds `∃ g v, hk.net.tie i g ∗ ghostVar g ½ v` (raft has its window's half, at `some p` for every `winRes`
window, when it calls the image law in its commit), and `imgPost` gives it back; the eight `img_open` sites in
`core/CrashLaws.lean` and `NewRaftBoot.lean` pass it, the kits' trivial image law ignores it (~0.1-0.15k lines). Then the
flight state can live in `lkC` (per server, its parked `pw½ none` named through the tie): `respLaw` opens `antInv` (the
`chan` hook carries it) and parks; `ant_imgLaw` refutes a write's step while an answer is parked (two `pw` halves disagree);
the writer's flush only looks (its window's half refutes the answered phase), no deposit. (A)'s commit law, (P)'s pin and
steps 4-5's deposit become unnecessary ((A) is the identity at the deployment and can stay or be reverted). The windows
without a `pw` at `some` (`LastVoteCand`, `NewRaft`'s `pre`) as fmc's design.

**Left**: the decision above; then the flight state in `lkC` (step 2 in that form), `respLaw` over it, the flush's look,
step 7 (`rx` over `accOk_recv*`/`accOk_reply*`), `aeFol`/`appFol`.

### Helper fz (2026-11-30): `rx` continued: raft lends its pending-write record to the image law (built); a residual gap, the answer sent inside a write

Branch `hraft-antithesis-h2b-fz/2026-11-30` (from the lead's `be5f73239b`; plan `/shared/tmp/i68h2/fz/PROGRESS.md`, the raft
change as Today/With/Why/Risk `/shared/tmp/i68h2/fz/PACKET.md`). No axiom, premise, `sorry` or `TopLevel*` text change; kits
mechanical.

**Built: hook R9 extended, raft lends `pw` to the image law** (fw's proposal, the lead's decision). `imgLaw` quantifies the
lent record (`∀ E e g v`); `imgPre … g v (.w op) = hk.img.ar i op ∗ hk.net.tie i g ∗ ghostVar g 1 v`, `imgPost … g v (.w op)
= hk.img.cl i op ∗ ghostVar g 1 v`. Raft lends `rc.dur.pw` **whole**, not ½ at `some p`: at all eight `.w` sites it holds
the record whole (it updates it to `none` at the AU's opening, before the step), and two windows have no `some p` half
(`LastVoteCand`, `NewRaft`'s pre write); whole lending makes the eight uniform and both of those covered (fmc's
separate design for them is not needed): `set_voteCand_win` takes and returns `pw 1 none` (`persistVote` passes its own),
`bootRewrite_S` takes `□ tie` and `pw 1 none` (`NewRaft` passes its own). `Pend`/`TermPend`/`DiscPend` moved, unchanged,
from `core/Defs.lean` to `iface/Img.lean`. `imgLaw_inv` and `ant_imgLaw` pass the record back. A client holding a half of
`pw` (an answer parked by `respLaw`) now refutes any write's image step (½ + 1 > 1).

**Found: the lend closes "parked at the step", not "answered and sent inside a write"** (checked against `respLaw`'s wand,
`flushArg`, `Proto/Laws.lean`'s `accOk_reply*`, the traced writes' order). `respLaw` parks `pw½ none` and its wand (raft's,
after the send, with `spscProducer γc [r]`) takes it back. Between a writer's flush (`beforeWrite`) and its image step the
client holds no piece of `pw` (the window goes writer → inner store → raft at the AU's opening; with (A)+deposit, the
client's custody ends at the AU's opening): a `respLaw` and its wand both there (vacuous in Go: the main goroutine is in
the store call; in the logic only raft's own resources exclude it) leave no trace the image step can see, and the reply
then reported after the write is stale (`accOk_replyPrevote` needs `v.cur.term ≤ T ∧ upToDate li lt v.cur.log` at the
report, `accOk_replyAppendOk` the view's term; both move with a write). So the flight state in `lkC` with the image step's
refutation (steps 1-4 as briefed) is not sound by itself; it needs the client to hold a piece of `pw` continuously from
the flush to the image step. Not built (no Lean beyond the hook).

**Proposed (raft-side, R9 class; the lead's call): the window's `pw` half comes back to raft through the image law.**
The writer deposits its window's `pw½ (some p)` in `lkC` at the flush (`flushArg`'s idle/fl branches; the answered phase is
refuted there, the sent phase reported); the inner store and raft's AU opening get the window without that half (`logWin`/
`stWin`'s `winRes` split: the `pw` half out of the family the store carries, (A)'s `commitLaw` the identity on the rest);
raft keeps its own `pw½ (some p)` (not updated at the AU's opening) and lends it at the step (`imgPre (.w op)`, ½), and
`imgPost` returns `pw 1 (some p)` (the deposit with it); raft then updates to `none`. The client holds `pw½ (some p)` from the
flush to the step, so any `respLaw` there is refuted at once (½ none + ½ some p). Raft side ~0.2-0.3k (the eight AU
proofs: recombine after the step; `winRes_back` without the `pw` half), client: `flushArg` deposit (the four wrappers), the
flight state in `lkC` (step 2), then step 7.

**Left**: the decision above; steps 1-7 of the brief; `aeFol`/`appFol`.

### Helper fy (2026-11-30): the interleaving check of the deposit design (fz's §8 proposal); a gap at `LastVoteCand`, stopped before building

Branch `hraft-antithesis-h2b-fy/2026-11-30` (from the lead's `e31a40108c`; plan `/shared/tmp/i68h2/fy/PROGRESS.md`). Notes only.

**The design checked** (fz's proposal, approved): at the flush the writer deposits its window's `pw` half in `lkC`; the
window given to the inner store and back to raft at its AU's opening has no `pw` half; raft keeps its own half, lends it
at the image step (`imgPre (.w op)`), `imgPost` returns `pw 1 v` (the deposit with it), raft then sets `none`. What
`respLaw` needs and the client can refute with: `tie`, `pw½ none` (raft's). Raft's main goroutine holds `pw 1 none` when no
window is open, so `respLaw` before a window's creation with its wand after it is excluded by raft's own resources (it
cannot set `pw` to `some` while half is parked); everything else must be refuted by what the client holds. The writer's
order: window lent → flush (deposit) → report (`ant_arm`, `antAr`) → inner store → inner commit (AU opening, raft gets the
window) → image step (mask `∅` since the opening; `ant_imgLaw`) → `Cl ⇒ Cw` → return. A harmful interleaving: an answer
made over the image before the step, its reply reported after it (stale `accOk_reply*`).

| window (pw in the window) | `respLaw` (and wand) before the flush | in [flush, step] | after the step |
|---|---|---|---|
| log store, leader append / cfg append (`winRes`, `½ some p`) | parked: the flush's deposit `½ some p` meets `½ none` (refuted); sent: the flush reports it, image not yet moved (fresh) | refuted at `respLaw`: deposit `½ some p` vs `½ none` | over the new image (fresh); the next flush handles it |
| log store, follower store / truncate (`winRes`, `½ some p`) | as above | as above | as above |
| stable, term set (`setCurrentTerm`, `.term .elect`) (`winRes`) | as above | as above | as above |
| stable, vote term `LastVoteTerm` (`winRes`, `.vote`) | as above | as above | as above |
| stable, `LastVoteCand` (stWin 2nd disjunct; since `777699b6f9` `pwW … (some (.vote c li lt))`: raft sets the record to the vote's before the write) | as the `winRes` rows (closed) | refuted at `respLaw` by the deposit (closed; was the gap: no `some` piece anywhere) | fresh |
| `NewRaft`'s pre write (stWin 3rd disjunct, `½ none`) | as the next column | parked: deposit `½ none` + parked `½ none` + raft's lent `½ none` > 1 at the step (refuted); sent: harmless, the step leaves the image unchanged (the value already stored, `ImgStep` `ub := v` with `ub = v` by `ImgD`) | fresh |
| compaction (logWin 2nd disjunct), install (`snapInstW`) | excluded in the antithesis: `noSnap` (the compaction's window needs `noSnap = false`), a snapshot step refuted (`ownSS` empty) | | |

**Found (before the fix): the design was not closed at `LastVoteCand`.** Its window carries no `pw` half and raft holds `pw` at `none`
through the write, so no `some p` is in the client's custody from the flush to the step.

**Proposed (raft-side, R9 class, the lead's call):** raft records the vote's first write in `pw` too: `persistVote` sets
`pw := some (.vote c li lt)` before the `LastVoteCand` write (the pend its second write already has) and its window
(`stWin`/`stWinB`'s 2nd disjunct) lends `pw½ (some (.vote c li lt))`; after the first write's step raft is back at `pw 1
none` (or keeps `some` through both writes). Then every image-moving window is uniform. Est. +60-100 lines
(`set_voteCand_win`, `persistVote`, the two disjuncts, the crash law of the vote's first write if it reads `pw`).

**Implementation requirement found (not a gap):** "kits mechanical" needs the kits' window to keep its `pw` half and raft
to lend it at the step: a hook `hk.img.wb i g v` in the window given back (kits: `ghostVar g ½ v`; the antithesis: `True`),
raft lending `ghostVar g ½ v ∗ hk.img.wb i g v`, `imgPost` `ghostVar g 1 v`; the trivial image law combines. Or a returned
family for `isLogStoreH` (as `isStableStoreH`'s `Wb`) carrying it.

**Built (`777699b6f9`, the lead's go; Today/With/Why/Risk `/shared/tmp/i68h2/fy/PACKET.md`).** Steps 1-3 of the decision,
raft side, in the quarter form (no returned family needed): the window's half of `pw` is two quarters, `pwW hk i g v :=
ghostVar g ¼ v ∗ (ghostVar g ¼ v ∨ hk.img.wb i g)` (`iface/Img.lean`; `ImgHooks.wb`, default `False`); the first quarter
stays in the window, so raft still identifies the window given back (`pwWin_agree`); the second may be swapped by the
store for the client's receipt `wb` (the deposit). `imgPre (.w op) = ar ∗ tie ∗ ghostVar g ½ v ∗ pwW hk i g v`, `imgPost`
the record whole. `winRes`'s piece is `pwWin` (a half for a discard). `winRes_back` gives raft's half and `pwW` back
unrecombined; the six `winRes` AU proofs lend them at `some p` and set `none` after the step; `set_voteCand_win` sets `pw
:= some (.vote c li lt)` and lends its quarters; `NewRaft`'s pre write lends its whole record (`img_open1`). Kits: the
trivial law combines (`pwW_close`). Antithesis: `antWb := False` (`Proto/Link.lean`), `ant_imgLaw` combines; the deposit
is not built. All hraft targets and the antithesis tree build on the VM; `hraft_robust`, `hraft_nocrash_robust`,
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`. +231/-84
lines (11 files). With the fix every image-moving window row of the table is closed.

**Left** (client side, not started): `antWb` as the receipt of a deposit slot in `lkC` (per server, `tie`-named:
`ghostVar g ¼ (some p)`); the four wrappers' deposit at the flush (`flushArg`'s `P'`: the window's second quarter for the
receipt; the answered phase refuted there, the sent phase reported); `ant_imgLaw`'s receipt case (take the deposit back,
return the record whole, slot idle); the flight state in `lkC` with `respLaw` parking `pw½ none` via the `chan` hook
(refuted against a deposit); step 7 (`rx` over `accOk_recv*`/`accOk_reply*`); `aeFol`/`appFol`.

### Helper fc (2026-11-30): the deposit slot built; stopped at a gap in `flushArg`'s flight conjunct

Branch `hraft-antithesis-h2b-fc/2026-11-30` (from the lead's `1b67172a48`), commit `3c702e9659`; plan
`/shared/tmp/i68h2/fc/PROGRESS.md`. No axiom, premise, `sorry` or `TopLevel*` text change; kits untouched;
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'` (hraftnet
not rebuilt: nothing it imports changed). +186/-28 lines (4 files).

**Built (steps (a) and (c)).** `AntNames.dep` (per server, allocated empty in `antPre`, `antDeps_alloc`); `depSlot γ i`
(`Proto/Link.lean`): a ghost map `Nat → GName` of deposits, each entry holding the window's quarter `ghostVar g ¼ (some p)`,
keys below a counter; `antWb γ i g := ∃ k, k ↪[γ.dep i] g` (the receipt; was `False`); `lkC` = the images, the arm slots
and the deposit slots. `depSlot_deposit`/`ant_deposit` (a writer's quarter in, the receipt out: for step (b)),
`depSlot_take`/`depSlot_close` (raft's half, the window's first quarter and the receipt give the record whole);
`ant_imgLaw`'s write step redeems the receipt. A map, not one cell: the client cannot refute two deposits at once (the
quarters it holds sum to ½).

**Found: `flushArg`'s flight conjunct gives the client no evidence of the cell's channel** (checked against
`TracerDefs.lean`'s `flushArg`, `flightCell`, `rxSet`, `RxDefs.lean`'s obligations). At a request in flight the flusher
asks `∀ γi, |={⊤}=> P' ∨ ∃ r, spscProducer γi [r] ∗ …`. The client's flight state knows its outstanding answer's channel
`γc` (minted at `rxSet`, parked at `respLaw`/its wand), but nothing it is lent says `γi = γc`: the in-flight cell holds no
client token (the obligation, which could, is inside the cell's wand). With an answer sent on `γc` and `γi ≠ γc` the client
can neither hand out `γi`'s producer token nor refute; depositing lets the image move under an unreported answer, whose
later report is stale. In Go there is one flight at a time and the cell's channel is the current one.
**Proposed (tracer interface, proof-internal; the lead's call):** the in-flight cell holds the client's token of its
channel: `cellR : Option SpscNames → IProp` (the null cell `cellR none`; `rxSet … γc := cellR none ={⊤}=∗ cellR (some γc) ∗
reqAnn … ∗ chan …`; `flightCell`'s in-flight branch `cellR (some γi)`; `flushArg`'s flight conjunct `∀ γi, cellR (some γi) -∗
|={⊤}=> cellR (some γi) ∗ (P' ∨ …)`; the obligations' ends and the flight step turn it back into `flightR null ∗ cellR
none`). Est. 0.15-0.25k lines (`TracerDefs`, `RxDefs`, `deliverOne`, `flushReply`, `New`, the deployment's piece).
**Also needed (plumbing, proof-internal):** `lkC` cannot name raft's tie (`antCh`'s `γt` is chosen after `antACc`): move
its name into `AntNames` (own 1 through `antSrvPkg` → `chInit` → `rcInit`), so the deposits and the parked halves are
known to be of the tied record. With it, the arm can record its deposit's key so that a step that lends the record whole
(no deposit: the interface allows a store not to deposit) while armed is refuted.

**Left**: the decision above; then (b) (`beforeWrite`'s spec takes `flushArg tc P'`; the store laws build `P'` from the
window's second quarter with `ant_deposit`), (d) (the flight state in `lkC`, `respLaw` parking `pw½ none`), (e) `rx`,
(f) `aeFol`/`appFol`.

### Helper af (2026-11-30): `aeSend` discharged, design F (exact `led`)

Branch `hraft-antithesis-h2b-af/2026-11-30` (on the lead's 0d78ad3875): raft side 1f8f840dd7, client b37e05c32e. Packet
`/shared/tmp/i68h2/af/PACKET.md` (R-af1..4, Today/With/Why/Risk), shared changes `/shared/tmp/i68h2/af/SHARED.md`. No
axiom, premise of a top-level statement, `TopLevel*` text change or `sorry`; kits mechanical (`due`, `led` stay `True`);
`hraft_robust`, `hraft_nocrash_robust`, `hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice,
Quot.sound, net.http.wp_initialize'`. ~0.9k lines added, 0.5k removed (raft ~0.1k net).

- **Raft**: `due j st k T` (the change's term: `roleLaw`'s first part mints it at `s.term`; `obsRole … T`, `filterOk`
  and `observe` at `s.term`); `roleLaw`'s second part `∀ st k s, k ≠ 1 -∗ due i st k s.term -∗ srvVIf rc s st -∗
  |={⊤}=> ready ∗ srvVIf rc s st ∗ ledIf hk i st s.term` (`srvVIf`: at `Leader` raft's `srvV rc s`, lent from
  `setState`'s `ldrArg`, `ldrArg_srvVIf`); `ledIf … T` exact; `mainOwn`'s leader arm, `runLeader`, `leaderLoop`,
  `startStopReplication`, `appendConfigurationEntry` carry `led i s.term`, `leadershipTransfer` `led i T`, `replOwn`
  `led i T`, `heartbeat`/`replicateTo` take it; `isTransport`'s `AppendEntries` takes `hk.elect.led i T`.
- **Client**: the pending observation's ghost holds `(p, pt)` (`PendV`, `pt` the change's term); `roleSI γg …` holds
  `termLb γg i pt` for a pending change to `Leader` (from `obsArg`'s `leaderIs`, `leaderIs_termLb`), a frozen sync's read
  of `pt` (`SyncRec`'s `some (st, true, q)`, `q = pt`) and the last leader report's term `lt` (`SyncRec`'s fourth part,
  roleMu's `antRoleR` holding `ldAt γ γg i lt`: the token and `termLb`), with `LdFresh` (a change to `Leader` awaiting its
  observer, role reported `leader`, no unfrozen sync: `pt ≤ lt`; pure lemmas `ldfresh_peek/close/law`; `PWin`'s unfrozen
  read pinned to `k ≠ 1`). The leader reports (`ant_leadObs`: `roleSI_obsLead`'s `termLb T`; `ant_leadSync`:
  `roleSI_frozen`'s `termLb q`) read the crash state with the lower bound (`ant_ldrPeek`/`ant_ldrView` take `termLb T0`,
  give `T0 ≤ t` and `termLb t`), so the report's term is at least the change's; the observer that reports nothing uses
  `LdFresh`. `antDueS … T` keeps `ldRec γ γg i T` (a token of `T' ≥ T` with `termLb T'`); `ant_roleLaw`'s second part
  opens raft's crash state with the lent `srvV` (`ant_srvVLe`, `srvOwn_termLb_le`: `T' ≤ s.term`), so `T' = s.term`.
- **TracerAe**: `aeOwnP` carries `led tc.i T`; `ant_aeSend`/`ant_aeReturn`/`ant_aeLaw` take `hled` (`ElAt.led`) instead
  of `AeSendH`; the term token is minted by the send's report (`accOk_sendAeW`'s minted list `[.recd T lci, .term i T]`:
  `leader_le_term`, `Sim.term`, `SimC.curTerm`). `AeSendH` and `AntOpenAt.aeSend` are gone.


### Helper fd (2026-11-30): fc's two fixes built; stopped at a gap: the set step's channel is not known fresh

Branch `hraft-antithesis-h2b-fd/2026-11-30` (from the lead's `fc3b026b08`), commits `adbea4915d`, `13f4c89f05`; plan
`/shared/tmp/i68h2/fd/PROGRESS.md`. No axiom, premise, `sorry` or `TopLevel*` text change; kits and raft untouched;
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'` (all hraft
targets built; `hraft_robust`/`hraft_nocrash_robust` not rebuilt: nothing they import changed). +218/-169 lines (10 files).

**Built (fc's fixes, approved).**
- `TracerCtx.cellR : Option SpscNames → IProp` (`adbea4915d`): the idle cell holds `cellR none`; `rxSet tc m γc := cellR
  none ={⊤}=∗ cellR (some γc) ∗ reqAnn … ∗ chan …`; `flightCell`'s in-flight branch holds `cellR (some γi)` and its wand
  takes it (`Pin resp -∗ cellR (some γi) -∗ |={⊤}=> replyStep … (Pout resp ∗ flightR null ∗ cellR none)`); `flushArg`'s
  flight conjunct is lent it (`∀ γi, cellR (some γi) ={⊤}=∗ cellR (some γi) ∗ (P' ∨ …)`); the obligations' error branch
  `cellR (some γi) ={⊤}=∗ flightR null ∗ cellR none`, their response branch takes `cellR (some γi)` after `done` and ends in
  `cellR none`. `deliverOne`, `flushReply`, `New`'s spec, `ServerDefs`/`Deploy`'s field, `antCh` (`True`) follow.
- The tie's name in `AntNames` (`13f4c89f05`): `AntNames.tie` allocated unset with the draw (`antTies_alloc`, `antPre`),
  owned through `antSrvPkg` → `chInit` (a new premise of its wand) → `rcInit` (`antRcInit … N.γ.tie`); `antCh.tie i g :=
  dghostVar (N.γ.tie i) discard (some g)`; the per-server name `γt` is gone from `antCh`, `antRoleG3`/`antRole_alloc` (a
  triple now), `AntOpenAt`, `antOpenLaws`, `antLawCtx`.

**Found: the set step's channel `γc` is not known fresh** (a placement the interface allows, Go does not). The flight
state must be per channel (`done` names `γc`, helper da), so `rxSet` mints an exclusive per-channel `chan i m γc` and the
reply's obligation identifies its answer by `γc`. Nothing in `rxSet`'s premises says `γc` was never used. Interleaving:
(1) flight 1 at server `i` on a channel of names `γ`: `rxSet` mints `chan i m γ`; raft answers with an error (the
interface allows it: `rpcRespP`'s `errOk` disjunct; raft's `processHeartbeat` does, unreachable in the antithesis since the
traced transport drops `SetHeartbeatHandler`) without `respLaw`, keeping `chan i m γ`; the obligation's error branch ends
the flight. (2) Flight 2: the deliverer's new channel has, for all the client can tell, the names `γ` again, same request
`m`. With a per-channel `chan` the client cannot mint it (the key is taken: stuck); with a per-flight key (a counter) it
can, but (3) raft calls `respLaw` with flight 1's `chan` at its image then, moves its image, and answers flight 2 on `γ`
with that stale `done`: flight 2's obligation cannot tell it from its own flight's answer and reports a stale reply. In
Go, `deliverOne` makes a new channel per request (`make(chan raft.RPCResponse, 1)`).
**Proposed (tracer interface, proof-internal; the lead's call):** the set step is lent the new channel's consumer token at
nothing received, `rxSet tc m γc := cellR none -∗ spscConsumer γc [] ={⊤}=∗ spscConsumer γc [] ∗ cellR (some γc) ∗ …`
(`deliverOne` holds it then), and the flight's end gives the client the consumer token at the one value received
(`spscConsumer γi [v]`: the cell's wand and both obligation branches take it; `flushReply` has it after the receive, now
dropped). The client keeps the used channels' consumer halves in `lkC` (each at a one-element list), so a reused `γc` is
refuted at the set (`dghostVar` agreement, `[] ≠ [v]`). Est. +60-100 lines (TracerDefs, RxDefs, `deliverOne`,
`flushReply`); then (d) per channel as designed.

**Left**: the decision above; then (d) (the flight state in `lkC` per channel: `chan` exclusive, `respLaw` parking `pw½
none`, `done` a persistent record of `(ok, rt)` with the image frozen since, the wand's producer token kept for the
flusher, the used channels), (b) (`beforeWrite` takes `flushArg tc P'`, the store laws build `P'` with `ant_deposit`; the
arm records its deposit's key), (e) `rx`, (f) `aeFol`/`appFol`.

### Helper fe (2026-11-30): fd's freshness fix built; stopped at a gap: `flushArg`'s sent-answer wand cannot tell the reply was reported

Branch `hraft-antithesis-h2b-fe/2026-11-30` (from the lead's `48681d34f5`), commit `bcb9f74190`; plan
`/shared/tmp/i68h2/fe/PROGRESS.md`. No axiom, premise, `sorry` or `TopLevel*` text change; kits and raft untouched. All hraft
targets and the antithesis Link/SrvLawsLinked/TopLevelRobustness built on the VM (b2);
`hraft_antithesis_robust_nocrash_of(')` print `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`
(`hraft_robust`/`hraft_nocrash_robust` not rebuilt: nothing they import changed). +44/-17 lines (4 files).

**Built (fd's fix, approved).** `chanUsed γi := ∃ v, spscConsumer γi [v]` (`TracerDefs.lean`) and `chanUsed_fresh`
(`chanUsed γi -∗ spscConsumer γi [] -∗ False`); `rxSet tc m γc := cellR none -∗ spscConsumer γc [] ={⊤}=∗ spscConsumer γc [] ∗
cellR (some γc) ∗ reqAnn … ∗ chan …` (`deliverOne` lends the cell's consumer token); `flightCell`'s wand takes `spscConsumer γi
[resp]` (`flushReply` passes the receive's token, no longer dropped); both branches of the four obligations take `chanUsed γi`
(the flight steps build it). So the client can keep every ended channel's `chanUsed` in `lkC` and refute a reused `γc` at the set.

**Found: the sent answer's wand in `flushArg` gives the client no evidence that the answer was reported** (tracer
interface; checked against `flushArg`, `flushArg_flight`/`flushArg_close`, `Tracer__flushReply.lean`). The flight conjunct's
sent case hands the flusher `spscProducer γi [r]` with `K := spscProducer γi [r] ={⊤}=∗ P'`, `P'` being (step (b)) the
writer's deposit. `flushReply`'s proof calls `K` after the report, but the spec allows calling it at any point. Interleaving:
(1) the flight on `γi` is answered and sent: `respLaw` parked `pw½ none` and its wand unparked it, so the slot holds the
producer's token at `[r]` and the recorded image `im = M i`. (2) Writer W flushes. The client hands over `[r]` and `K`. The
flusher calls `K` with `[r]` straight away, before it receives. (3) `K` must return the deposit, so it deposits. W reports,
arms, and its image step moves `M i`. (4) The flusher, or the next one, receives `r` and reports `rpc.reply` through the
cell's wand. The obligation needs `M i = im` (the view's facts at `Respond`) but finds the image moved, and it cannot refute
anything, since every party acted within its spec. `K` cannot refuse either: it holds nothing that says whether the report
happened.
**Proposed (tracer interface, proof-internal; the lead's call):** `K` is lent the null cell's token, `spscProducer γi [r] -∗
tc.cellR none ={⊤}=∗ tc.cellR none ∗ P'`. `flushReply` holds `cellR none` after the report (the cell's wand returns it; it
passes it before `nullCell_of`). The cell leaves `some γi` only through the obligations' ends, and returns to `some _` only
through `rxSet`, which needs `cellR none`. So `K`, seeing `lkC`'s half of the cell at `none`, knows `γi`'s flight is over and
its freeze released. Est. +15-25 lines (`flushArg`, `flushArg_true`, `flushArg_flight`/`_close`, `flushReply`).

**Left**: the decision above; then (d) (the per-channel flight state in `lkC`: the cell's other half `ghostVar (γ.cell i) ½
o` (new `AntNames` name), `chan` an exclusive pending element of a per-server done map keyed by the channel's
`spscRecvName`, minted at `rxSet` (fresh by the kept `chanUsed`s), `respLaw` (opening `antInv` through `chan`) turning it into
a persistent record `(m, ok, rt, im)` and parking `pw½ none` named through `γ.tie`, its wand taking the producer's token,
`done` the record), (b), (e), (f).

## 10. Handoff (lead i68-h2b → zeldovich-proving-3, 2026-11-30)

Goal: `theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec` (statement approved by Upamanyu,
text frozen: `Dsverify/Spec/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean`). Proved today:
`hraft_antithesis_robust_nocrash_of' (HO : antOpenLaws)` in `Dsverify/Proof/.../antithesis/TopLevelRobustness.lean`
(axioms: propext, Classical.choice, Quot.sound, net.http.wp_initialize'). The landed theorem must close `antOpenLaws`
completely, with no hypothesis or premise (coordinator). Then add the TCB collection
`etc/tcb-collections/hraft-antithesis-nocrash.txt` (axioms ⊆ dsv-hraft's).

## Branch heads
- Lead: `hraft-antithesis-h2b/2026-11-30` @ e70ee3bc4a (pushed; full gates passed there: TCB 355/0/86, 73 collections).
  Worktree /shared/etcd-grove-wt/hraft-antithesis-h2. Landing points 1-24 landed; 25 (48681d34f5) queued.
- Helper `hraft-antithesis-h2b-fg/2026-11-30` @ 845cd75f5c (pushed; NOT gated, only `Tracer__flushReply` built):
  ff's fix (flushArg's sent case keeps `cellR (some γi)` until the producer token is back: `flushSent`,
  `flushSent_recv`, 49554ffc40) + notes. Merge it first, then run the full hraft + antithesis build.
  Worktree /shared/etcd-grove-wt/hraft-antithesis-h2b-fg; state /shared/tmp/i68h2/fg/PROGRESS.md.
No other live helper branches.

## What remains in `antOpenLaws` (`antithesis/SrvLawsLinked.lean`, `AntOpenAt`)
1. `rx` (rxLaws) — the reply freeze. Raft side DONE (C1 spsc RespChan; C2' image + respFreshImg lent to respLaw;
   C3'' respLaw parks `pw½ none`, wand after send; option (a): `done`/`ChanAnn.resp` name the channel; Q1 `tie`;
   fz: image law takes the pending-write record; fy: `pwW` quarters + `ImgHooks.wb`, `LastVoteCand` sets
   `pw := some (.vote …)`; interleaving table in §8 "Helper fy", all rows closed). Client side DONE so far:
   `cellR : Option SpscNames → IProp`, `rxSet`, `dlTok`, `flushArg` (+fe's `cellR none` lend, +ff's fix on fg's
   branch), deposit slot `depSlot`/`antWb` in `lkC` + image law's receipt case (fc), `chanUsed` freshness (fe), tie
   name in `AntNames` (fd). LEFT, in order (plans: /shared/tmp/i68h2/{fe,ff,fg,fc}/PROGRESS.md, §8 "Helper fe"):
   - the full tracer-interface audit table (asked by the coordinator after 3 successive gaps; not started): every
     tracer law/wand × channel state (pending/answered/sent/ended) × cell state, incl. repeated/out-of-order/stale calls;
   - (d) per-channel flight state in `lkC` (fe's sketch: cell's other half under a new AntNames name; `chan` an
     exclusive pending element of a done map keyed by `spscRecvName`; respLaw makes it a persistent (m,ok,rt,im)
     record and parks `pw½ none` via `γ.tie`; ended channels keep `chanUsed`);
   - (b) `beforeWrite` takes `flushArg tc P'`, store laws build `P'` with `ant_deposit`, the arm records the key;
   - (e) `rx` over `accOk_recv*`/`accOk_reply*` (commit reasons: mx's `matchJ_acks`/`ledCommit_get`, fo's `Tok.reci`).
   Estimate ≈ 1.8-2.5k.
2. `aeFol` (follower case of `Tok.recd` at an AE send): needs "no write since delivery" from the flight invariant;
   `fseen` names a per-delivery record the reply fills (fo's notes). ≈0.3-0.5k after rx.
3. `appFol` (follower commit at an apply, `AppFolH`): same fact (fa's notes). ≈0.3-0.5k after rx.
4. `stWrite` narrowed to the leadership-transfer election (pre-vote on, TimeoutNow-triggered): needs the view's
   `xfer` (TimeoutNow receive) + raft's role at Respond (a `respLaw` role peek; approved). After rx.
5. `logWrite` narrowed to `logWinRest` (follower append/truncate) and `logDel`: need an exclusive flight token
   returned on every answer (error answers too) — after rx's flight state.
Done and gone: lead (LeadAcc), tnSend, rvSend, rvRet, pvSend, aeSend, apply (leader case), boot, ae (narrowed).

## Approved hook classes / decisions (all proof-internal, kits trivial/mechanical; coordinator approved)
R1-R9, rx items, isLogStoreH gaps, FixedCfg, LeaderSelfAck, route B `noSnap`, repFits via `opTok`/`GNames.cp`,
peer id, `|ents|≤64`, `rvOwn`, `pvOwn`, AE premise (snd=i, j≠i, leaderIs, `lciP`, `led i T`), `aeFail` on the kit
transport, `cidxLb`, isFSM Restore iff noSnap=false, roleLaw persistent IProp, `ran`, `led` (exact via design F,
`srvV` lent to roleLaw part 2), `voteQuorum` llogPre, C1/C2'/C3''/(a)/Q1/tie, fz/fy pw lends, `respLaw` role peek.
Today/With/Why/Risk per item: /shared/tmp/i68h2/<helper>/PACKET.md (rf, mx, ev, lc, lcc, lcd, tn, af, fm, fl, fz,
fy, sl, ae, ci, ap, da, mz). Escalate only statement text, trusted text, axioms, premises, kit-statement changes.

## Tables
- §8 "Helper fy": raft-window interleaving table (respLaw/wand × flush/report/commit/step/return), all rows closed.
- Tracer-interface audit table: NOT written yet (first task for the successor, before (d)).

## Landing practice
Send the coordinator ("main") a packet per natural point (SHA, gates result, diff stat, Today/With/Why/Risk for any
raft/kit contract change); the coordinator posts `land-queue:` on #8. Never post on GitHub, never push to lean.
Before a packet: merge origin/lean, `etc/gen-link.py --hraft-ant` (regenerate Link), full gates on the VM
(`VM_CMD='etc/gates.sh' /shared/tmp/vm-build.sh`), push the branch only after the previous point landed.

## Open H4 items (plan: notes/hraft-antithesis-plan.md, "H4: required work deferred from H2b")
- `noSnap` (route B) must be removed/false when snapshots return; route A's gaps: gap 1 (lastIndex ≤ |llog T| after a
  snapshot send, ~0.5-0.9k) and the compaction frontier (~0.6-0.8k).
- lc's boot-view fact: no longer needed (closed by `ran`), paragraph updated by lcd.
- `noSnap`-conditioned items: isFSM Restore row, matchJ install case, compaction window.

## Rules
VM-only builds (/shared/tmp/vm-build.sh from your own worktree, never /shared/etcd-grove); never touch /dev in any
form (no /dev/null, /dev/stdout, /dev/stderr, /dev/shm, on the VM too); no `pkill -f`; no `& disown`; ≤3 helpers,
helpers spawn nothing; blocking waits; delete only branches you created; never edit Code/GeneratedProof; don't touch
Proof/go_etcd_io/raft; Lean merge conflicts: resolve by a helper or carefully by hand (never blind marker stripping
outside notes). Commits end with the session's Co-Authored-By/Claude-Session lines. Helper brief:
/shared/tmp/i68h2/BRIEF.md; lead log: /shared/tmp/i68h2/LEAD-HANDOFF.md.

## 11. The tracer-interface audit table (lead zeldovich-proving-3 (h2b), 2026-12-01; before (d), (b), (e))

Written before any further fix, as the coordinator asked after fc, fd, fe and ff each found one gap. Every law or
wand the client proves at the reply freeze, against every state of the response channel and of the flight cell,
with the call repeated, out of order and stale. The states assume the design (d) below. A row is **closed** when
the client either acts within its invariant or derives `False` from what it holds and is lent.

### The design (d) the table checks (client side; no raft, kit, statement or trusted change)

Per server `i`, `lkC` gains, all named in `AntNames`:
- **the cell's other half** `ghostVar (γ.cell i) ½ o`; the tracer's `cellR o := ghostVar (γ.cell i) ½ o`;
- **the flight map** `γ.fl i`, keyed by the response channel's spsc names, each entry `(ph, open)`:
  `ph ∈ {pend m, ans m ok rt im, sent m ok rt im r}`, `open : Bool`.
  - `chan i m γc := γc ↪[γ.fl i] pend m` (exclusive fragment), made only by `rxSet`;
  - `done i m γc ok rt := ∃ im, γc ↪□ (ans/sent m ok rt im)` (persistent: the record is frozen once made; the
    phase `ans → sent` keeps it, so the fragment is of the record, not the phase);
- **per entry**:
  - `ans`: the parked half `ghostVar g ½ none`, where `g` is the tied name (`γ.tie i ↦□ some g`);
  - `sent` and open, "home": the producer's token `spscProducer γc [r]`;
  - `sent` and open, "out": the tracer's half of the cell at `some γc`, which `flushSent`'s first wand takes back;
  - closed: `chanUsed γc`;
- **the freeze**: if an entry is open and its phase is `ans` or `sent`, then
  - the image `M i` agrees with `im` on the fields `respFreshImg` reads (`ub`, `log`, `vterm`, `sc`);
  - the deposit map of `i` is empty, and its arm slot holds no unmade write (an unmade arm has its deposit in the
    slot, (b); a write made and not yet disarmed may stay: it steps nothing more);
- **one open entry at most**: it is the cell's channel (`o = some γc`), and `o = none` means none is open;
- **`flightR null`** becomes exclusive (`ghostVar (γ.fr i) ½ true`, the other half in `lkC`). Today it is `True`, so
  `rxLaw` could be called twice and leave two outstanding obligations (row A2).

The deposits ((b)) are made only for the tied name: `ant_deposit` checks `g` against `γ.tie i` (row C4). The arm
records the key of its deposit, so a write step that lends the record whole while armed is refuted (row K2).

### The rows

Legend: **R** refuted (the client derives `False`); **A** the client acts (the invariant is kept); **L** excluded by
linearity (a wand or a lent token cannot be used twice). "Open" means the cell's channel.

| # | call (caller, what it holds) | state | outcome |
|---|---|---|---|
| A1 | `rxLaw` (deliverer: `flightR null`, the request's facts) | cell idle, no open entry | A: the `rpc.recv` report (for ae and tn), returns `rxSet` and the obligation |
| A2 | `rxLaw` again, before the first flight ends | any | R once `flightR` is exclusive (today `True`: **fix in (d)**) |
| B1 | `rxSet m γc` (deliverer at the set: `cellR none`, `spscConsumer γc []`) | cell idle; `γc` never used | A: entry `(pend m, open)`, cell `some γc`; gives `chan`, `reqAnn` |
| B2 | `rxSet`, `γc` used (closed entry) | any | R: `chanUsed γc` vs `[]` (fe) |
| B3 | `rxSet`, `γc` the open channel | cell `some γc` | R: `cellR none` vs `lkC`'s `some γc` |
| B4 | `rxSet` twice, or stale (another flight's) | any | R: needs `cellR none`, held by the cell's owner only when idle (B3), and one `rxSet` per `rxLaw` (A2) |
| C1 | `respLaw m γc` (raft at `Respond`: `chan`, `flight`, `pw½ none`, `imgQ im`) | `(pend m, open)` | A: `ans`, park `pw½`, make `done`; `im = M i` (two quarters agree), so the freeze holds |
| C2 | `respLaw` on a stale `chan` | `(pend m, closed)` (the flight ended at an error answer raft gave without `respLaw`) | A: `ans`, park; the `done` is never consumed (the obligation is spent); harmless: raft cannot write until its wand returns the half |
| C3 | `respLaw` twice on one channel | `ans`/`sent` | R/L: `chan` is the exclusive `pend` fragment, consumed at C1 |
| C4 | `respLaw` while a deposit is in the slot | any | R: the deposit `¼ some p` and raft's `½ none`, both of `g` (needs the deposit's name = the tie: (b)) |
| C5 | `respLaw` while another entry is parked | the other entry `ans` | A: both halves parked (raft's whole record at `none`); raft cannot write until both wands run; the other entry is closed (one open entry) |
| D1 | `respLaw`'s wand (raft: `spscProducer γc [r]`) | `ans`, open | A: `sent` home (the token kept), the half back to raft |
| D2 | the wand | `ans`, closed | A: `sent`, closed (the token kept); the half back |
| D3 | the wand twice | | L: one wand per `respLaw` |
| D4 | the wand before the flusher's receive, or after its report | | A: D1 or D2 (the report does not need the token: I1, I2) |
| E1 | flight conjunct, `cellR (some γi)` lent | the cell idle | R: `lkC`'s `none` |
| E2 | flight conjunct, any `P'` | `(pend, open)` | A: first disjunct, `cellR (some γi) ∗ P'` (a deposit is allowed: C4 then blocks `respLaw` until the write's step) |
| E3 | flight conjunct, `P'` a deposit | `ans`, open | R: the writer's window quarter `¼ some p` vs the parked `½ none` (raft cannot have opened the window) |
| E4 | flight conjunct, `P' = True` (deliverer, observer) | `ans`, open | A: first disjunct |
| E5 | flight conjunct | `sent` home | A: second disjunct, the producer's token out, the cell's half kept in `lkC` ("out") |
| E6 | flight conjunct, `cellR (some γi)` lent again while "out" | | R: the tracer's half is in `lkC` (ff's gap; fg's `flushSent`) |
| F1 | `flushSent`'s first wand (producer's token back) | "out" | A: "home", the cell's half back to the caller |
| F2 | that wand twice | | L |
| F3 | that wand with `[r']` | "out" | A: the client's record keeps `r`; only `ok`, `rt` matter, which raft's `done` ties to the response itself (`aeRespQ`) |
| G1 | `K` (`cellR none` lent) | the cell idle | A: the flight on `γi` is closed (the cell leaves `some γi` only by an obligation's end); deposit |
| G2 | `K` | the cell `some γ'` | R: `cellR none` vs `some γ'` |
| G3 | `K` late, after later flights | the cell idle, maybe a stale `ans` parked | A, or R through C4's agreement when a half is parked (then no window exists) |
| G4 | `K` twice | | L |
| H1 | idle conjunct (`cellR none` lent) | the cell idle | A: deposit; no open entry; closed `pend` entries can still `respLaw` (C2) only after the step (C4) |
| H2 | idle conjunct | the cell `some γ` | R |
| I1 | the cell's wand, a response, `done` | `ans`, open | A: the reply's report at `im = M i` (the freeze: no window can open with the half parked) |
| I2 | the cell's wand, a response | `sent`, open (home or the receive's token) | A: the caller holds `cellR (some γi)` (lent or kept), so no flusher can deposit (E1, G2, H2); every image step needs a deposit (K2); `M i = im` |
| I3 | the cell's wand, a response | `pend` | R: `done` is a fragment of `ans`/`sent` |
| I4 | the cell's wand, an error | any phase, open | A: closed (`chanUsed` kept), `cellR none`, `flightR null` back; a parked half stays until raft's wand (C2, D2) |
| I5 | the cell's wand twice, or the obligation twice | | L: in `flightCell`, spent at the receive |
| J1 | the obligation's error branch called on a `done` answer | `ans`/`sent`, open | A: as I4: no report, the view keeps its `flight` (the binding keeps `pending` too, B's `GC`) |
| K1 | `imgLaw (.w op)` (raft lends `½ some p`, `pwW`, `antAr`) | no open `ans`/`sent` entry | A: as built (fc: the receipt redeemed) |
| K2 | `imgLaw (.w op)`, the record lent whole (no deposit) | armed | R: the arm records its deposit's key, whose quarter is in the slot (5/4 > 1) |
| K3 | `imgLaw (.w op)` | an open `ans` | R: raft's `½ some p` vs the parked `½ none` |
| K4 | `imgLaw (.w op)` | an open `sent` | R: `antAr` needs an unmade arm, whose deposit the freeze says is not in the slot |
| K5 | `imgLaw (.lead)` | any | A: moves `led` only, which the freeze does not read |
| K6 | `imgLaw (.wsnap/.snap)` | | R (as built: `noSnap`, the empty snapshot store) |
| K7 | `NewRaft`'s pre write (whole record at `none`) | before `Attach`: no flight (the deliverer awaits `Attach`) | A: the image is unchanged (fy) |

### Rows amended by helper ha (2026-12-01, while building (d) and (b))

| # | call | state | outcome |
|---|---|---|---|
| K7' | `ant_arm` of a write with no deposit (`stWin`'s third disjunct: its window holds `pw½ none`, no quarter at `some`) | an open `sent` entry (frozen) | A, not R: nothing the arm holds refutes the frozen state, so the freeze cannot say "no unmade arm"; it says (`SlotOk.arm`) an unmade arm has a deposit in the slot **or** rewrites the stored term (`w = .term v.dur.term`, the report's fact), and the step then keeps `Frz` (K7's outcome) |
| K2' | `ant_arm` of a deposited write | any | A: the arm **reads** its receipt (`antWb`, the deposit is in the slot until its own step: only a step redeems, and it makes the arm); the receipt is in the window, so the writer carries the window with its second quarter apart (`winResX`) and the receipt beside it until the arm, then fills the window (`winRes_fill`). A half-receipt design (the arm keeping half) fails at a stored-term rewrite's step lent another writer's receipt |
| D3' | `respLaw`'s wand twice | | L, by the answered stage's exclusive fragment the wand captures (the producer's token is a half `dghostVar`, not exclusive) |
| E5' | flight conjunct, sent home | | A: the entry goes "out" keeping the tracer's cell half only; the stage's fragment goes with the flusher's first wand, which needs it back (so the first wand finds "out" or two fragments) |
| K3' | `imgLaw (.w op)` with an open answered entry | | A (no refutation needed): the frozen slot has no deposit, so `SlotOk.arm` makes the step a stored-term rewrite |

### Rows amended by helper he (2026-12-01, while building §12.0 D1-D3 and (e))

| # | call | state | outcome |
|---|---|---|---|
| C2' | `respLaw` on a stale `chan` | `(pend m, closed)` | R, not A: an error answer gives raft's flight token and pending fragment back (F1), the closed pending entry keeps the fragment (`stB .pend true`), so a second fragment is refuted; and raft's flight token `ftH (some m)` is of the open pending entry (`FtOk`) |
| B2' | `rxSet`, `γc` used | | R as stated, by the closed entry's `usedC` (`entB_used`) against the consumer's empty token |
| I4' | the error case | `pend`, open | A: the entry closed **pending**, with `chanUsed` and the fragment; the flight token absorbed (both halves at `none`) |
| I1'/I2' | the reply's report | `ans`/`sent`, open | A: closed keeping the parked half or the sent fragment (a sent entry's producer token dropped), the report's record `γ.rp` made with the minted tokens (D3); `out` refuted by three halves of the cell (E6) |

### What the rows ask of (d), (b), (e)
- (d): `flightR` exclusive (A2); `cellR`, `chan`, `done` as above; `lkC`'s flight map with the freeze; `respLaw`
  proved from it (C1-C5, D1-D4); `flushArg`'s client part (E-H) proved in the store laws' and the other flushers'
  callers.
- (b): `ant_deposit` checks the tie (C4); `ant_arm` records the deposit's key (K2); a deposit refuted at `ans` (E3); a
  deposit only through `flushArg`'s idle conjunct, a `pend` flight conjunct, or `K` (the freeze's "slot empty").
- (e): `rx` from I1/I2's freeze: the reply's `accOk_reply*` at the image `im`, the view's stores agreeing with it (`ImgD`).

No row needs a change to raft, the kits, a statement, trusted text or an axiom.

## 12. The open laws after `rx`, on top of (d) (helper hb, 2026-12-01; design on paper, nothing built)

Branch `hraft-antithesis-h2b-hb/2026-12-01` (from the lead's `bd8b5c891b`). Checked against `SrvLawsLinked.lean`'s
`AntOpenAt`, `TracerStores.lean` (`logWinRest`, `stWinRest`), `TracerAe.lean` (`AeFolH`), `TracerApply.lean` (`AppFolH`),
`tracer/RxDefs.lean`, `tracer/StoreDefs.lean`, `iface/Hooks.lean`, `iface/Net.lean`, `core/Defs.lean` (`winRes`, `winFlight`,
`logWin`, `stWin(B)`, `respLaw`, `cidxWhy`/`cidxFol(At)`, `electWhy`), `Sim/Defs.lean`/`Sim/Commit.lean` (the laws), the binding
B (`RaftBinding.tla`: `Storing`/`Deleting` 164-205, `Reply` 343-411, `SeeCommit` 452-466, `Replied`/`Garbage` 580-617, `Role`
211-217), M (`HashicorpRaft.tla`: `TimeoutNow` 154, `StartElection` 171, `AdoptTerm` 180) and the Go (`tracer/*.go`, the fork's
`raft.go`: `appendEntries` 1446-1609, `runCandidate` 267-360, `timeoutNow` 2252, `setState` 2195). Same legend as §11.

### 12.0 First: what (d) must change, and the decisions this needs

**S. A race in the tracer that may make the H2 statement false (Go, by reading; not confirmed by a run). Coordinator-E.**
The C2 fix's note (§0) says the order of a reply and a role report does not matter because no guard of `Reply` reads `role`.
The TimeoutNow reply *writes* it: `Reply`'s `timeoutnow` case is `IF n ∈ tn THEN TimeoutNow(n)` (B 369-371), and M's
`TimeoutNow` sets `role := Candidate`, `transfer := TRUE`. `n` is still in `tn` at the reply only if no `role candidate` was
reported since the receive (B 773-775), i.e. raft was **already a candidate** when the TimeoutNow came (`setState(Candidate)` is
then no change and runs no observer, raft.go 2199). `syncRole` (called by `beforeSend` and the FSM's `Apply`) reports a role
**without flushing the reply first**; only `observe` and `beforeWrite` flush. The run:
1. `n` is a candidate in its election round at `T+1` (term written). A leader of an older term transfers to it: `rpc.recv
   timeoutnow` (`tn ∪ {n}`); raft answers at once (`timeoutNow`: `setState(Candidate)` unchanged, flag set, `Respond`). The
   deliverer found no answer at its first poll and sleeps 200µs (`deliverOne`'s loop).
2. In that window raft's main loop takes a queued vote response with `Term = T+2` (runCandidate 345-349): `setState(Follower)`
   stores the state; before its observer's `flushReply`, another goroutine's `syncRole` (a late vote-request goroutine's
   `beforeSend`, or the FSM goroutine's `Apply`) reads `Follower` and reports `role follower` (B: `BecomeFollower`; `n` stays in
   `tn`).
3. The observer's `flushReply` reports the TimeoutNow reply: `TimeoutNow(n)`, so B has `n` a **candidate** with `transfer`, while
   raft is a follower; the observer's `reportRole("follower")` emits nothing (`lastRole` is already `follower`).
4. `setCurrentTerm(T+2)`: B's `StableSet` sees `role = Candidate` and `value = currentTerm + 1`, so it is `StartElection`
   (accepted by `transfer`), which clears `transfer`. Raft stays a follower; no role is reported while it stays one.
5. A later term change while still a follower (a RequestVote or AppendEntries of `T+3`): `StableSet` again takes `StartElection`
   (`role = Candidate`, `T+3 = currentTerm + 1`), and with pre-vote on `MayStartElection` is false (no `transfer`, no
   pregrants): **REJECTED**, the collector panics.
Each step needs only the scheduler (the deliverer's poll interval, one goroutine's timing); with pre-vote off step 5 is accepted.
Candidate fix (Go, the tracer; a program change, so the statement's program changes: coordinator-E): `syncRole` flushes the
reply first (`t.flushReply()` before taking `roleMu`, as `beforeWrite` does), so that every role report is preceded by the
report of an answered reply. To confirm before deciding: replay the five steps as a stream through `check` (the events are
determined above; a 3-node stream from `boot`). If confirmed it goes in `issues/` (ours, not upstream's: the tracer is this
repository's) and the C2 note in §0 is corrected. **Effect on the proof**: without the fix, `sim_replyTimeoutNow`'s premise
`tnIn → role = candidate` (needed by (e) and by 12.3) is false in a reachable run, and no hook closes it.

#### 12.0.S confirmation (helper hd, 2026-12-01): confirmed; the proposed fix is not enough

**Confirmed** by a stream through the proved checker. `examples/dsverify/hraft/examples/antithesis/check/testdata/races/`
(`gen-races.py` writes both streams, every event annotated with the goroutine that emits it; `races_test.go`,
`TestRaceSyncRoleBeforeTimeoutNowReply`, pins the verdicts; `go run ./cmd/hcheck -notes FILE RaftBinding.cfg`):

| stream | verdict (`check.Check`, RaftBinding.cfg: 3 servers, pre-vote on) |
|---|---|
| `syncrole-before-timeoutnow-reply.ndjson` (83 events, as the tracer at `3ead5e4075` emits the run) | **REJECTED 83**; note `T-transfer-election` at 75 (raft3's step-down adoption taken for a transfer election) |
| `syncrole-before-timeoutnow-reply-fixed.ndjson` (the same run, events 71-73 reordered: the reply first) | ACCEPTED 83 (no transfer note at 75) |

TLC was not run: no java here (the H0 differential ran TLC on the VM, `/shared/tmp/i68/tlc-streams.sh`); the Go checker
agrees with TLC on all 560 differential fixtures (`check/testdata/README.md`), and `gen-races.py`'s streams can go
through `tlc-dir.py` there.

**The run** (servers deployed as `server.go` does: `BootstrapCluster`, `Boot` (term 1, log `[config]`), `NewRaft`'s
pre write of the term). The tracer at `3ead5e4075`: `beforeSend`/`Apply` call `syncRole` without `flushReply`.
1. Events 1-36: raft1 wins term 2 by pre-vote with raft2, stores its noop, replicates it to raft2 and raft3 (raft3
   adopts term 2); LeadershipTransfer to raft3 (caught up): `rpc.send timeoutnow` (raft1's transfer goroutine),
   raft3's deliverer `rpc.recv`, raft3's main `timeoutNow`: `setState(Candidate)` with its observer (`role candidate`:
   B's `TimeoutNow`, `transfer`), `Respond`; the reply reported by the deliverer's poll; `runCandidate` with the
   transfer flag: `electSelf` writes term 3 (B: `StartElection` by `transfer`), starts **G1** (vote request to
   raft1) and **G2** (to raft2), `persistVote`. G2 sends (`rpc.send vote raft2`, term 3; in the network until step
   3). **G1 is not scheduled** (the window below needs it, or raft3's FSM goroutine, to run then).
2. Events 37-66: raft1's heartbeats do not reach raft2 (partition, or raft1's process paused): raft2's
   `runFollower` times out (`role candidate`), pre-votes term 3 (raft1 fails; raft3, a candidate with no leader,
   grants: `requestPreVote`'s checks all pass), elects itself in term 3 (its vote requests fail), times out,
   pre-votes term 4 (raft3 grants again, `resp.Term = req.Term`), elects itself in term 4 (vote requests fail).
3. **The race at raft3** (events 67-75). raft1, still leader of term 2 (G1's request never reached it; the first
   transfer timed out), transfers again: `rpc.send timeoutnow` (67), raft3's deliverer `syncRole` (candidate, no
   change) and `rpc.recv timeoutnow` (68: `tn ∪ {raft3}`), hands it over and polls (no answer yet: sleeps 200µs).
   raft3's main loop takes the RPC first: `timeoutNow`'s `setState(Candidate)` is no change (no observer, raft.go
   2199), flag set, `Respond` (into the tracer's `f.in`). raft2's deliverer answers G2's request (term 3 < 4: refused,
   `resp.Term = 4`; 69), G2 reports the return (70) and queues the result. raft3's main loop (`runCandidate`,
   `vote.Term 4 > 3`): `setState(Follower)` stores the state; **before** its observer's `flushReply`, G1 runs
   `beforeSend` → `syncRole`: reads `Follower` ≠ `lastRole` → **`role follower` (71)** (B: `BecomeFollower`,
   `transfer := FALSE`; `tn` keeps raft3), then `rpc.send vote raft1` (72). The observer's `flushReply` reports the
   **TimeoutNow reply (73)**: `raft3 ∈ tn`, so B runs M's `TimeoutNow`: role **Candidate**, `transfer := TRUE`, while
   raft is a follower; the observer's `reportRole("follower")` emits nothing. raft1's transfer goroutine reports the
   return (74). raft3's main `setCurrentTerm(4)` (75): `beforeWrite` flushes nothing and `syncRole` sees no change;
   B: `role = Candidate`, `4 = currentTerm + 1`: `StartElection`, accepted by `transfer`, which it clears.
4. Events 76-83: raft2's next round (pre-vote term 5, granted by raft3 as a follower with no leader; election in term
   5); raft2's vote request reaches raft3: `requestVote` adopts term 5 (`setState(Follower)` no change, so no
   observer; `beforeWrite`'s `syncRole` no change): `stable.set CurrentTerm 5` (83). B: `role = Candidate`,
   `5 = 4 + 1`: `StartElection`; `MayStartElection` is false (pre-vote on, `transfer` cleared at 75, no `pregrant`
   for raft3 in term 5): **REJECTED**. (Raft is right: it is a follower adopting a term.)
Every step is a scheduling choice of goroutines that exist (and network delay/loss); no crash, no assumption beyond
the model's scheduler. Real-time plausibility: G1 idle through raft2's two election timeouts is long but allowed by
the H2 statement's scheduler; raft3's FSM goroutine applying a batch (`Apply` → `syncRole` per entry) is a wider
window for the same read if raft3 had committed commands.

**The proposed fix (flush, then read) does not close it.** `syncRole` called from a goroutine other than raft's main
one can run `flushReply` before main's `Respond` (nothing to flush) and read the role after main's
`setState(Follower)`: G1 `flushReply` (empty) ‖ main `Respond`, `setState(Follower)` ‖ G1 reads `Follower`, reports
it: the **same stream**, REJECTED. Flush-then-read is atomic only on the main goroutine (which is the only one that
answers or changes the role). What closes it: **read the role, then flush, then report, all under `roleMu`**
(`roleMu.Lock(); role := roleName(r.State()); t.flushReply(); if role != t.lastRole {…Emit…}; roleMu.Unlock()`;
lock order `roleMu` → `replyMu`, never the reverse: the observer and `beforeWrite` take them one after the other,
`flushReply` takes no `roleMu`). A role the reader sees changed was stored after every answer main gave in the old
role (main answers then stores; the state is read after the store), so those answers are flushed before the role; an
answer main gives after the change cannot be a TimeoutNow answered with `n ∈ tn` while the read is pending (a TimeoutNow
to a non-candidate runs `setState(Candidate)` first, whose observer's `reportRole` waits for `roleMu`, before
`Respond`); an answer given in the new role and flushed before that role is reported touches the role only if it is
a TimeoutNow answered as a candidate, and B then makes the node a candidate with `transfer`, which the `candidate`
report that follows keeps (raft: a candidate with the transfer flag). Coordinator-E's program change (the tracer's Go, its spec and proof): §12.3's `sim_replyTimeoutNow`
premise needs exactly this order.

**The other report points.** Of the binding's reply steps (B `Reply`, 343-411) only `timeoutnow` touches the role:
it **writes** it (M's `TimeoutNow`: `role := Candidate`, `transfer := TRUE`) when `n ∈ tn`. `append`, `vote`,
`prevote` (and `snapshot`, H4) neither read nor write `role` (they read terms, logs, votes, commit), and `rpc.return`
reads neither. So the order matters only between a `role` report and an answered TimeoutNow reply.

| report point (tracer) | goroutine | flushes before reading the role? | exposed to S |
|---|---|---|---|
| `beforeWrite` → `syncRole` (stable and log stores) | raft's main (every write in H2: terms, votes, appends, truncations; no snapshot compaction, `Create` fails first) | yes (`flushReply` then `syncRole`) | no: main is the only answerer and role changer, so flush-then-read on it is atomic |
| `observe` (role observer) | main (inside `setState`) | yes | no: reports the role `setState` gives it |
| `deliverOne`'s `syncRole` (before `rpc.recv`) | the deliverer | n/a | no: runs with no request in flight (the previous one flushed before `deliverOne` returned) |
| `beforeSend` → `syncRole` (`AppendEntries`, `RequestVote`, `RequestPreVote`, `TimeoutNow`) | replication, heartbeat, vote/pre-vote and transfer goroutines | **no** | **yes** (the run above: a vote goroutine) |
| `tracedFSM.Apply` → `syncRole` | raft's FSM goroutine (`runFSM`) | **no** | **yes**, same shape |
| `Attach`'s `syncRole` | the server's run goroutine, after `close(attached)` (the deliverer may already be delivering) | **no** | **yes** in principle (window between `close` and the read) |
| `DeleteRange`'s `CommitIndex()`, `reportReply`'s `commitIndex()`, `Apply`'s `CommitIndex()` | — | — | not role reads; commit reads are §12.0's FC2 |

**What (d) needs beyond §11, for `ha` (cheap now, costly to retrofit):**
- **D1. `flight` is the client's exclusive per-server token**, not `True`: `antCh.flight i m := ghostVar (γ.ft i) ½ (some m)`
  (new `AntNames.ft`), the other half in `lkC`; `rxSet` mints it (`ft : none → some m`, both halves, one out), `respLaw` absorbs
  raft's half (C1: the client then holds both and sets `ft := none`), and (with F1 below) an error answer returns it. Invariant in
  `lkC`: `ft = some m` with a half out ⇒ the open entry is `pend m`. 12.1 reads the windows' flight token through it; 12.2's
  error rows refute through it.
- **D2. `lkC` must see the views' flights**: an open entry of an append `m` ⇒ `(V i).flight = some (aeFact m)`. `AntCtx.lk` takes
  `durs V` only (`Proto/Defs.lean` 688, `antLk`); make it `lk : PState → (SID → NodeV) → IProp` (`lkC` reads `durs V` and the
  flights; `LinkSync`, `ant_imgLaw`, `antLk`'s users mechanical, ~50-100 lines). (e) needs the same fact (`accOk_replyAppendOk`'s
  `hfl`) at I1/I2.
  - *(helper he, 2026-12-01, amended: built as a pin, not in `lk`)* The views of the invariant change at the collector's
    takes, which are generic in the event: `lkC` reading the flights would need every take to know which report closes
    which entry. Built instead: `AntNames.vf`, a half of the view's `flight` in the report state `antRV`, the other the
    delivering goroutine's (its idle token, then the reply obligation); every report but the append's `rpc.recv` and
    reply keeps it (`antV_reportKeep`'s `hfl`). 12.1's windows read it through the deliverer's half (to be moved into the
    open entry when 12.1 is built, the writer holding `ftH`).
- **D3. A closed entry keeps how it closed**: the entry's record gains `rep : Option Nat` (closed by the reported reply, with the
  commit `c'` the tracer read), and a closed success reply keeps its minted `tokF (.cidx i c')` and `tokF (.reci T c')`
  (persistent). Set by the cell's wand / the obligation (I1/I2), not by `respLaw`. 12.2 reads it.
- **D4.** If F1 is approved, row C2 (a `respLaw` on a stale `chan`) becomes R (no stale `chan` exists), and I4/J1 receive raft's
  `flight` and `chan` back with the error answer.
Nothing else of (d) changes: the freeze, `done` as a persistent record `(m, ok, rt, im)`, `cellR`, `flightR`, the deposits.

**Raft contract changes (hook class: kits `True`, no statement, trusted text, axiom or client premise; each needs the lead's go):**

| | Today | With | Why | Risk |
|---|---|---|---|---|
| **F1** error answers give back the request's tokens | `rpcRespP`'s error disjunct is `errOk r.Error'` alone (`iface/Net.lean` 611); after an error answer raft keeps `flight i m` and `chan i m γc` (affine) | `rpcRespP ty P E r := (errOk r.Error' ∗ E) ∨ …`; `rpcP`/`aeRpcP`/`isRpcP` pass `E := ca.back m γc`; `ChanAnn.back : NetMsg → SpscNames → IProp := True`, `raftAnn`'s `back m γc := hk.net.flight j m ∗ hk.net.chan j m γc`, `hbAnn`'s `True` | a kept flight token opens a follower write window for a request no longer pending (12.1, L3: B's `Storing` needs the request in `msgs`, kept only while pending); a kept `chan` lets raft answer a later identical request with a stale `respLaw` (§11 C2, and 12.2's F-5) | low: raft holds both at every error `Respond` (header check in `processRPC`, `appendEntries`' `rpcErr`, `requestVote`'s and `installSnapshot`'s error paths); pre-vote and TimeoutNow never answer with an error (`rpcRespOkP`); ~0.2-0.4k (iface, ~8 `Respond` sites, the kits' relay, the tracer's error branch) |
| **FC1** the success answer is decided before the commit moves | `appendEntries` calls `respLaw` at the deferred `Respond` (`core/CrashLaws.respFire`), after `setCommitIndex` | on the success path `respFire` runs just before the commit update (raft.go 1593), the deferred `Respond` sends the `done` made there; `cidxWhy`/`cidxFol`/`cidxFolAt`'s follower case carries `hk.net.done i (.ae snd T prev pt ents lci) γc true T` (with `γc`), and `NetHooks.done_pers` | the follower commit's provenance must name the delivery (`γc`: identical heartbeats share `m`, so `fseen i m` cannot), and from the commit on no write may happen until the reply is reported (else the view's term moves past the request's and the binding's `SeeCommit` rejects the apply: 12.2, F-13); `respLaw` parks `pw½` from then | low-medium: the freshness `respFreshImg` already holds there (every write of the request is made, nothing after it but `setCommitIndex`, `processLogs`, `setLastContact`); `appendEntries`' proof restructured around the `defer`; ~0.15-0.3k raft, ~0.1k for `cidxFol*`'s users (`TracerAe`, `TracerApply`) |
| **FC2** the success answer carries a commit lower bound | the tracer's `commitIndex()` reads `CommitIndex()` with no lower bound (`Tracer.commitIndex.spec`: `cidxProv` only) | `aeRespQ`'s success carries `∃ g, ca.tc g ∗ monoNatLbOwn g (min lci (prev + |ents|))`; `ChanAnn.tc : GName → IProp := True` (`raftAnn`: `hk.net.tieC j`); `NetHooks.tieC` (as `tie`), `srvDurInv` keeps `□ tieC i rc.dur.ci`; the tracer passes the bound to `CommitIndex()` (`Tracer.commitIndex`/`reportReply` specs take `cidxLb tc.rc k`, the obligation gets `⌜k ≤ c⌝`) | the reply's reported commit `c'` must be at least the follower commit set under its request (raft sets it before `Respond`, the tracer reads after the receive): otherwise B's `commitIndex` after the reply stays below it and a later apply, reply or send of that commit is rejected (12.2, F-11); no bound held by anyone orders the two reads, so it must travel with the answer (raft's wand is too late: the reply can be reported before raft calls it, §11 D4) | low: raft holds `cidxLb` of its commit (`setCommitIndex`'s, or the cell's for an unchanged commit); kits ignore it; the deployment's `tieC` as `tie` (`AntNames.tieC`, set by the per-context step); ~0.25-0.4k |
| **X1** the TimeoutNow token is exclusive and two-state | `NetHooks.tn i` persistent (`tn_pers`), given with the request (`reqAnn`); `electWhy`'s second disjunct | `ElectHooks.tnSt : SID → Bool → IProp` (exclusive; `NewRaft`'s caller gives `tnSt i false`; main goroutine owns it, `mainOwn`): `respLaw` at `.tn c` takes `tnSt i b` and returns `∃ b', tnSt i b'`; `roleLaw`'s cell step at a change to a role ≠ `Candidate` takes `tnSt i b` and returns `tnSt i false`; the `.term .elect` window lends `tnSt i b` (`electWhy`'s TimeoutNow disjunct `b = true`) and `winPost` returns `tnSt i false`; `tn` keeps its place in `reqAnn` (or goes) | a persistent token lets raft start any later election by the TimeoutNow disjunct, when B's `transfer` is false (after a role change, an adopt or an earlier election): rejected (12.3, X-4, X-5) | medium: `mainOwn` gains a conjunct (mechanical, wide); `setState`, `timeoutNow`, `runCandidate`/`electSelf`; ~0.3-0.6k raft, kits `True` |
| **X2** `respLaw` parks a role quarter | `respLaw` peeks nothing of the role (the approved "role peek" is not built) | `respLaw` is lent `roleW rc st` (main's quarter) and its wand gives it back (a park, not a peek: the approved peek, extended to the send) | the TimeoutNow reply's `tnIn → role = candidate` needs no role change between the answer and its report (with S's fix, every role report after the send flushes the reply first) | low: every `Respond` site holds main's role half; ~0.1-0.2k |
| **N1** the discard window says `noSnap = false` | `logWin`'s main disjunct at `.discard d` carries no snapshot fact (sl's item 4; fm did the compaction disjunct) | `discLo rc s (.discard _) op` gains `⌜rc.hk.noSnap = false⌝`: the install's discard (`InstallBase` has it) and `NewRaft`'s fix 2 (`lat ≠ none`, `latLb_noSnap`) | `logDel` at a discard is otherwise not refutable before its image step | low: ~0.05-0.1k |

### 12.1 `logWrite` at `logWinRest` (follower append) and `logDel` (follower truncation, discards)

**What the store law needs at the report.** The binding's `Storing`/`Deleting` (B 164-186) take **any** append fact of the
node's current term in `msgs`, not the pending one; an append fact of the node's term is garbage unless it is `pending` or has
copies outstanding (`Garbage`, B 600-603). So the request the write is for must be the one in flight: `sim_logStoreFollower`
/`sim_logDelete` take `(V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci)` (and `Sim.flight_msgs` gives it in
`msgs`), `σ.term i = (V i).dur.term`, `AEok` (the window's `pendHyps`: `aeValid`), `prevMatch`/`matchedUpTo`/the length or the
conflict (`pendPre` against the view's log, `winRes_view`), the role (`winRoleOk`: not leader; only the append needs it).
**Which token carries it.** R5's `flight i (.ae snd s.term …)`, lent in the window (`winFlight`), read through D1 (`ft = some m`)
and D2 (the open entry's `m` is the view's flight). With D1 the token exists only while its entry is `pend` and open; F1 makes a
stale one impossible (an error answer returns it); `respLaw` absorbs it (a success or failure answer); a never-answered flight
keeps it with raft and its entry open, which is consistent (the deliverer spins, no new receive).
**Is "returned on every answer" needed?** Yes (F1): without it raft keeps `flight i m_old` after an error answer, `ft` cannot be
reset (the client lacks raft's half), and a window for `m_old` at a later flight `m2` names a request B may have collected. It does
change raft's contract (the error answer's predicate), in the hook class.
**`logDel`.** Its window is the full `logWin`: `.trunc` as the append (`sim_logDelete`); `.discard` refuted by N1; the compaction
refuted by its `noSnap = false` (built, fm). The report carries the tracer's `FirstIndex()` read `first` and, deleting the end,
a commit `c`: B's `LogDelete` reads neither (the Go checker's `LogDelete` reads only `from`, `to`, `junk`, `base`), but
`sim_logDelete` fixes `first = 1`: restate it over any `first` (pure, the step does not read it) rather than proving the read
exact; `commit` is already free.
**Lean.** `antCh.flight` (D1); `accOk_logStoreFollower`, `accOk_logDelete` (`Proto/Laws.lean`, from the `sim_` laws, as
`accOk_logStoreLeader'`); `ant_logFol`, `ant_logTrunc`, `ant_logDiscard` (refutation) in `TracerStores.lean`, beside
`ant_logLeader` (the same skeleton: `ant_syncDep`, `winRes_view`, `antV_writeV`, `ant_winBack`); `ant_logWriteLaw` takes the
`logWinRest` case, a new `ant_logDelLaw` the whole `logWin`; `AntOpenAt.logWrite`, `.logDel` deleted; `logWinRest` deleted.
**Size**: client 0.45-0.7k (D1's flight part 0.1k, the two `accOk` 0.1k, the laws 0.25-0.45k, the generalized
`sim_logDelete` 0.03k); raft F1 0.2-0.4k, N1 0.05-0.1k.

| # | call (who, holding) | flight token / entry / cell | outcome |
|---|---|---|---|
| L1 | `.fstore` window (main, handling `m`: `flight i m` lent) | `ft = some m` out; entry `pend m` open; cell `some γc` | A: D1+D2 give `(V i).flight = aeFact m`, the store law reports `log.store` (`sim_logStoreFollower`); the token returns in `Wi` |
| L2 | `.trunc` window | as L1 | A: `sim_logDelete` (any `first`, any `commit`) |
| L3 | window with a token of an earlier delivery answered with an error | that entry closed; `ft` both halves in `lkC` (F1 returned it) | R: three halves of `ft` |
| L4 | window before `rxSet` (raft has the request from the consumer only after the set) | `ft = none` | R: `ft` halves |
| L5 | window after `respLaw` of its flight | `ft` absorbed; entry `ans`/`sent` | R: `ft` halves (and §11 K3: the parked `pw½`) |
| L6 | two windows of one flight in sequence (truncate then append) | as L1 | A twice: lent and given back |
| L7 | window opened for `m` after its flight ended (reply reported or error) | entry closed, `ft = none` | R (L3/L4) |
| L8 | window while the next delivery's `rpc.recv` is reported and its set not made | previous flight ended: `ft = none` | R; and that `rxLaw` needs `flightR null` (§11 A2) |
| L9 | window for `m` while the view's flight is another `m'` | impossible: D2 ties the open entry to the view | — |
| L10 | error answer while a window holds the token | raft lacks the token to give back (F1) | L |
| L11 | `respLaw` while a window holds the token | raft lacks it | L (and §11 C4) |
| L12 | `.discard` window (install, `NewRaft`'s fix 2, `pre`) | — | R: N1 against `antSrvShare`'s `noSnap = true` |
| L13 | compaction window (`.del false`) | — | R: its `noSnap = false` (built) |
| L14 | the write's image step | as built (§11 K1) | A |

#### 12.1.A Rows amended by helper hi (2026-12-01)

he built D2 as a pin (`vfH`), not as `lkC` reading the flights, so L1/L2's "D1+D2 give `(V i).flight = aeFact m`" is read
through helper hj's open-entry `vfP` (§12.2 P-1..P-9: a quarter of the pin at the append's fact while its entry is open):
the window's `ftH (some m)` gives, by `FtOk`, the open pending entry of `m`, whose `vfP` quarter agrees with `antRV`'s half
(`ant_vfWin`), which the write's acceptance is now lent (`RepAccVF`; `antV_writeV` takes it, `ant_wrStep` keeps
`RepAccV` by `repAccVF_of`). (A first design deposited the deliverer's whole half with a take/receipt protocol for the
reply's reporter; superseded by hj's quarter before landing, nothing of it kept.) The sim laws also need
`σ.term i = (V i).dur.term`: the window's quarter of raft's state with raft's crash invariant gives a lower bound `σ` at
which `i`'s state is `s` (`ant_winNow`, over `srvOwn`), and `Sim` bounds it above.

| # | call | flight token / entry / pin | outcome |
|---|---|---|---|
| L1' | `.fstore` window | `ftH (some m)` (lent): `FtOk` gives the open pending entry of `m`, its `vfP` quarter at the fact; `antRV`'s half (lent) agrees | A: `sim_logStoreFollower` (`accOk_logStoreFollower`); the `j = \|ents\|` case stores nothing (`es ≠ []` refutes it); the batch's sizes (fit) read under the report's step |
| L2' | `.trunc` window, any `pre` | as L1' | A: `sim_logDelete_core` over the reported `first` and commit, both free (`accOk_logDeleteV`; `sim_logDelete.law` unchanged); the role not read |
| L12', L13' | discard / compaction windows | — | R: `discLo`'s / the compaction disjunct's `noSnap = false` against `SlHyp.hns` |

### 12.2 `aeFol` and `appFol` (and (e)'s commit reasons): the follower commit record

**One record serves four laws.** A follower commit `c` (raft's `cidxFol`: set while answering an append `m` it acknowledged) is
reported later by a send as its leader (`AeFolH`: `Tok.reci Tf c'`, `c ≤ c'`), by an apply (`AppFolH`: `Tok.cidx c' ≥ c`, or the
request still in flight covering it), and by any reply of a later flight (`.seen`, or `.follower` for the reply's own request).
All need the same fact: **the request's flight is still open with the view frozen since the commit was set, or its success reply
was reported with a commit at least `c`**. Three gaps stand between raft's interface today and that fact (each an interleaving the
interface allows and Go does not):
- *no freeze from the commit*: `respLaw` runs at `Respond`, after `setCommitIndex`; a write between the two (an adopt) moves the
  view's term past the request's, and the apply of `c` is then rejected (`SeeCommit`'s third arm needs `currentTerm = m.term`, the
  first two fail). Fixed by FC1 (the success path's `respLaw` before the commit update).
- *no delivery in the provenance*: `cidxFol` names `fseen i m`, the request's contents; identical heartbeats share them, so the
  client cannot tell which delivery set the commit. Fixed by FC1 (the provenance carries `done … γc`).
- *no bound on the reply's read*: the reply's commit is read by the tracer after the receive, with no lower bound (FC2).
And an error answer after `respLaw` would close the entry with no report; F1 refutes it (raft gave its `flight` to `respLaw` and has
none to give back).
**The record** (D3): the flight map's entry `γc` with `done`'s persistent record `(m, ok, rt, im)` and, once closed by its reported
reply, `rep c'` and the tokens `tokF (.cidx i c')`, `tokF (.reci T c')` (`accOk_replyAppendOk` mints both). Who fills it: `respLaw`
(the record, at the moved call site), the cell's wand at the reply's report (`rep c'`, the tokens; `c' ≥ min(lci, prev+|ents|)` from
FC2).
**The proofs.** `AppFolH` at `cidxFol c` naming `done i m γc true T`: look up `γc` in `lkC`. Open (`ans`/`sent`): the freeze gives
the view's `dur` the record's image (`ub = T`, the log), D2 gives `v.flight = aeFact m`, so the second disjunct (`AEok`, `σ.leader
T = snd`, `σ.acked`, `agree` from `cidxFol`'s `aeValid`, `ackIs` and the image's `prevMatch`/`matchedUpTo`, at a `psLb`). Closed:
`rep c'` with `c ≤ min(lci, prev+|ents|) ≤ c'` gives the first disjunct. `AeFolH` at `cidxFolAt Tf lci`: open is refuted (`i`
leads `T ≥ Tf`: `T = Tf` gives two leaders of `Tf` with `snd ≠ i`; `T > Tf` gives `termLb i T` against the frozen view's term
`Tf`, through `LinkSync`); closed gives `tokF (.reci Tf c')`, `lci ≤ c'`. (e)'s replies: the own request's commit is `.follower`;
an earlier one's is `.seen` from its closed entry.
**Lean.** Raft: FC1, FC2, F1, `NetHooks.done_pers`. Client: D3; `antCh.tieC`; `ant_folRec` (the lookup: open-frozen or closed with
`rep`); `ant_appFol : AppFolH` (`TracerApply.lean`), `ant_aeFol : AeFolH` (`TracerAe.lean`); `AntOpenAt.aeFol`, `.appFol` deleted.
`AeFolH`/`AppFolH` keep their statements (their `cidxFol*` premise gains `done`).
**Size**: client 0.6-1k (D3 0.1-0.2k, `ant_folRec` 0.15k, `ant_appFol` 0.2-0.35k, `ant_aeFol` 0.15-0.3k); raft FC1 0.25-0.4k,
FC2 0.25-0.4k (F1 counted in 12.1). The handoff's 0.3-0.5k each assumed the record free; it is not.

| # | call | entry `γc` of the commit's request | outcome |
|---|---|---|---|
| F-1 | `respLaw` on the success path, before the commit update (FC1) | `pend`, open | A (§11 C1): `ans`, record `(m, true, T, im)`, `pw½` parked |
| F-2 | `setCommitIndex(c)`: provenance `cidxFol` with `done … γc true T`, `ackIs`, `aeValid` | `ans` | raft's |
| F-3 | `AppFolH` (FSM, any time after F-2) | `ans`/`sent`, open | A: frozen view, `v.flight = m`, second disjunct |
| F-4 | `AppFolH` | closed by its reported reply (`rep c'`) | A: `Tok.cidx c'`, `c ≤ c'` (FC2) |
| F-5 | `AppFolH` | closed by an error answer | R: an error answer after `respLaw` must return `flight` (F1), which `respLaw` absorbed: `ft` halves |
| F-6 | `AppFolH` | `pend` | R: `done` is a fragment of `ans`/`sent` |
| F-7 | `AppFolH` naming a record with `ok = false` | — | R: the record's fragment disagrees (`cidxFol` names `true`) |
| F-8 | `AeFolH` | open | R: two leaders of `Tf`, or the leader's `termLb T` above the frozen view's `Tf` |
| F-9 | `AeFolH` | closed by its reply | A: `tokF (.reci Tf c')`, `lci ≤ c'` |
| F-10 | a later reply's report (e) with the commit of an earlier request | closed | A: `.seen` (`Tok.cidx c'`) |
| F-11 | the success reply's report reading `c'` | `ans`/`sent` | A: the answer's `tc` bound (FC2) to `CommitIndex()`, `c' ≥ min(lci, prev+|ents|)` |
| F-12 | the reply reported before raft's wand (§11 D4) | `ans` | A: the bound came with the answer, not the wand |
| F-13 | a write between the commit and the answer | `ans` | R: the parked `pw½` (§11 K3, E3) |
| F-14 | identical heartbeats, two deliveries | two entries | A: `done` names `γc` |
| F-15 | raft never answers | stays `ans` open | A for `AppFolH` (F-3); `AeFolH` R (F-8: leading needs an election write, frozen) |
| F-16 | a stale `chan` `respLaw` on a closed entry (§11 C2) | — | R with F1 (no stale `chan`) |

**(helper hj, 2026-12-01) What the lookup needs beyond D1-D3, and the table of the fix (written before building).**
Two facts of the open case are not in the slot as (d) left it: (1) the view's `flight` is the request's fact (D2 is a pin
between `antRV` and the delivering goroutine, so the FSM's apply, holding `antRV`'s half, cannot see the other); (2) the
request's sender leads its term and is not `i` (`AeFolH`'s refutation at `T = Tf`: `i` leads `Tf`, the request's sender
too; `aeValid` names some leader, not the sender; `sim_fsmApply`'s third arm needs `σ.leader T = some src`). Fix:
**the open entry of an append holds `vfP`**: a quarter of the pin at the request's fact (`vfQ`), the sender's
`Tok.leader (nameOf snd) T` and `⌜snd ≠ i⌝` (`slotX`'s new conjunct `vfO (openMsg E o)`); the deliverer splits its half at
`rpc.recv` (a quarter to the set step, which deposits it with the wire's two facts, a quarter to the obligation);
the flight's end (`ant_endErr`, `ant_endRep`) gives `vfP` back. The wire's append annotation (`antWaReq .ae`) gains the
sender's leader token and `⌜snd ≠ j⌝` (the sender's send law has both: raft's `led`, `aeOwnP`'s `j ≠ i`). The lookup
reads (1) by agreement with `antRV`'s half, (2) by the token in the invariant's map (`TokOk`, `Sim.leaders`).

| # | step | open entry of an append `m` | outcome |
|---|---|---|---|
| P-1 | `rpc.recv` report (deliverer, both pin halves) | none (cell idle) | pin at `aeFact m`; deliverer's half split ¼ + ¼ |
| P-2 | set step (`ant_setFlight`, the captured ¼, leader token, `snd ≠ i`) | new, pending | A: `vfP m` deposited (`openMsg = some m`) |
| P-3 | `respLaw`, a wand's send, a deposit (`ant_depFlight`) | stage moves, `m` kept | A: `openMsg` unchanged (`slotX_set` takes `e'.m = e.m`) |
| P-4 | `AppFolH`/`AeFolH`'s lookup (`antRV`'s ½ or none) | `ans`/`sent` | A: `v.flight = some (aeFact m)` by agreement; `σ.leader T = some snd` by the token |
| P-5 | error answer (`ant_endErr`) | pending, closed | A: `vfP m` back to the obligation (¼ + ¼ = the deliverer's ½) |
| P-6 | reply report (`ant_endRep`, inside the report's continuation, `antRV` held) | answered, closed | A: `vfP m` back; the reply's pin update needs ½ + ¼ + ¼ (`aeRepH` now gets the ¼) |
| P-7 | another report while open (`antV_reportKeep*`, flight unchanged) | any | A: the pin's value unchanged, nothing moves |
| P-8 | a rv/pv/tn entry | — | A: `vfP` is `True` |
| P-9 | two entries open | — | R: `SlotOk.opn` (one open entry, the cell's) |

### 12.3 `stWrite` at `stWinRest`: the transfer's election (pre-vote on, TimeoutNow)

**What the store law needs.** `sim_stableSetElect`'s second disjunct: `(V i).xfer = true` at the election write's report, the
reported role `candidate` (built: `winRoleOk`, `roleSI`). `xfer` is set by the `role candidate` report with `tnIn` (`roleV`) or by
the TimeoutNow reply (`sim_replyTimeoutNow`: `xfer ∨ tnIn`), and cleared by `role follower`/`leader`, an adopt and every
election write.
**Which token carries it.** Today raft's `electWhy` disjunct is `rc.hk.net.tn i`, persistent: raft may cite it at any later
election (X-4, X-5), when `xfer` is false; no client resource can refute that. X1 makes it the two-state exclusive `tnSt i b`,
whose `true` the **client** grants at the TimeoutNow's `respLaw` only when the view has `xfer ∨ tnIn` then; every change away from
`Candidate` and every election write takes it back to `false`. With the freeze (§11 E3/E5: the election write's deposit waits until
the TimeoutNow reply is reported) the reply has turned `tnIn` into `xfer` before the write. `sim_replyTimeoutNow`'s premise `tnIn →
role = candidate` needs X2 (no role change between the answer and the send) **and** S's fix (no role report before the sent reply's
report); without the fix it is false in a reachable run (12.0 S).
**Lean.** `ElectHooks.tnSt` (raft, X1), `respLaw`'s role park (X2); client: `AntNames.xf` with `tnSt i b := ghostVar (γ.xf i) ½ b`
and the other half in `roleSI` (or `lkC`), invariant `xf = true ⇒ (V i).xfer ∨ (V i).tnIn` (kept by the reports: each clearing
report is preceded by a `roleLaw` or is the election write itself); `ant_stXfer` (`TracerStores.lean`, beside `ant_stElect`:
`accOk_stableSetElectT` at `xfer`); `stWinRest` and `AntOpenAt.stWrite`'s narrowing deleted (`ant_stWriteLaw` at the whole `stWin`).
**Size**: client 0.3-0.45k; raft X1 0.3-0.6k, X2 0.1-0.2k; plus S (Go, tracer: one line, its spec and proof ~0.05-0.1k).

| # | call | state | outcome |
|---|---|---|---|
| X-1 | TimeoutNow delivered: `rpc.recv` (`tnIn`), `rxSet`, `setState(Candidate)` (reported `candidate`: `xfer := tnIn`), `respLaw(.tn)` | `tnSt false`; role parked at `Candidate` | A: the client returns `tnSt true` (the view has `xfer ∨ tnIn`) |
| X-2 | already a candidate at the TimeoutNow (no observer) | `tnIn` stays | A: the reply's report (before any role report, S's fix; no role change before the send, X2) sets `xfer` |
| X-3 | the election write (`electSelf`, flag set) | `tnSt true`; entry closed by its reply (freeze) | A: `xfer = true`; `winPost` returns `tnSt false` |
| X-4 | an election citing the TimeoutNow after a role change away from `Candidate` | the change's `roleLaw` took `tnSt` to `false` | R: `xf` halves |
| X-5 | a second election (the first by pre-vote, or the token's first use) | every election window takes `tnSt` to `false` | R |
| X-6 | an adopt while `tnSt true` | needs role `follower` (`winRoleOk`): a `roleLaw` happened, `false` | R |
| X-7 | election before the TimeoutNow is answered | `tnSt true` only from `respLaw(.tn)` | R |
| X-8 | `setState(Follower)` between the answer and the send | the role quarter is parked | L |
| X-9 | a second TimeoutNow while `tnSt true` | `respLaw(.tn)` takes and returns it | A |
| X-10 | the TimeoutNow during a candidate round that then times out (Go resets the flag) | `tnSt true` kept | A: the next round's election (pre-vote) window takes it to `false` (X-5) |
| X-11 | S's interleaving without the fix | — | **not closable**: B makes the node a candidate while raft is a follower (12.0 S) |

#### 12.3.A (helper hf, 2026-12-01): X1 does not fit; a binding gap S2 makes the transfer's election rejected

Nothing built in Lean (X1 stopped at the design, as the brief asks; X2, gated on X1, not started). Two findings.

**S2. The binding takes the node's own candidacy for a pending TimeoutNow (confirmed by a stream through the
proved checker).** B's `Role` (`RaftBinding.tla` 215, `tn` 773-775) reads the first `role candidate` after `rpc.recv
timeoutnow` as the TimeoutNow's (`n ∈ tn`: `TimeoutNow(n)`, and `n` leaves `tn`). The tracer's deliverer reports
`rpc.recv` **before** it hands the RPC to raft (`tracer/transport.go` 72-78: `Emit(evRecv…)`, then `tt.consumer <-
handed`), and raft's main loop may take other `select` cases first: `runFollower`'s heartbeat timer (its own
`setState(Candidate)`: B makes that candidacy the transfer's), then a pre-vote, an election, `setState(Leader)`. When
the main loop finally takes the TimeoutNow (as leader, or as a follower again), `timeoutNow`'s `setState(Candidate)` is
reported with `n ∉ tn` (`BecomeCandidate`, `transfer` stays false), the reply leaves B unchanged (`n ∉ tn`, B 371), and
`runCandidate`, reading the flag `true`, calls `electSelf` without pre-vote: B's `StartElection` needs
`MayStartElection` (pre-vote on, `transfer` false, no pre-grant in the new term): **REJECTED**. Raft is right (hashicorp
raft answers a late TimeoutNow so; the checker accepts it when the receive comes after the node leads: the control).
`check/testdata/races/gen-s2.py` writes both streams; `races_test.go`'s `TestRaceTimeoutNowAfterOwnCandidacy` pins:

| stream | verdict (`check.Check`, RaftBinding.cfg: 3 servers, pre-vote on) |
|---|---|
| `s2-timeoutnow-after-own-candidacy.ndjson` (55 events: raft1 leads term 2; raft1 → raft3 TimeoutNow, `rpc.recv` at raft3; raft3's heartbeat timeout (`role candidate`: B's `TimeoutNow`); pre-vote with raft2 (a candidate, no leader), election of term 3 (event 40, which B notes `T-transfer-election`), `role leader`, noop; then the TimeoutNow: `role candidate`, `rpc.reply`, `stable.set CurrentTerm 4`) | **REJECTED 55** |
| `s2-control-received-as-leader.ndjson` (the same, the TimeoutNow sent and received only once raft3 leads) | ACCEPTED 55 (note `T-timeoutnow-to-leader` at 52, `T-transfer-election` at 55) |

Every step is a scheduling choice (Go's `select` among ready cases, network delay); no crash. As the program and the
binding stand, `hraft_antithesis_robust_nocrash`'s statement is false on this run (the collector panics at event 55):
**coordinator-E**. Not evaluated, two candidate fixes: (a) the binding: `role candidate` never consumes `tn`
(`BecomeCandidate` always; `tn` leaves only at the reply or `boot`), so the TimeoutNow's own reply makes the node a
transfer candidate (B 371), and its election's write comes after that reply (`beforeWrite` flushes it, `electSelf`'s
`setCurrentTerm`); with S's fix and X2 no role change sits between the answer and its report. The S streams and the
560 differential fixtures must be re-run (TLC on the VM). (b) the tracer reports `rpc.recv timeoutnow` only once raft
took the RPC: it then races with main's own answer and flush (main's `flushReply` may report the reply first): harder.
**Effect on X1**: in S2's run the client's view at `respLaw(.tn)` has neither `xfer` nor `tnIn`, so it cannot grant
`tnSt true`, and raft needs `true` there (below): the obligation is unprovable exactly where the statement is false.
With fix (a), `tnIn` holds at every `respLaw(.tn)` (the receive's `tn` is left until its reply), so the client can
grant `true` always (X-1, X-2 with `tnIn` alone).

**X1 as approved does not fit raft's code; what fits (design G, not built).**
1. `respLaw` at `.tn c` must return `tnSt i true`, not `∃ b', tnSt i b'`. `timeoutNow` stores the flag
   (`candidateFromLeadershipTransfer`) before `Respond` (raft.go 2254-2256), and `runCandidate` reads it at its start
   and elects without pre-vote when it is set (276): with `b' = false` nothing justifies that election's window
   (`electWhy`'s TimeoutNow disjunct). (A TimeoutNow answered inside a candidate round is harmless with any `b'`: the
   round's `defer` clears the flag before any read; but raft cannot tell the two apart at `Respond` without design G's
   mirror, and the client must grant `true` in the other case anyway.)
2. The `true` must reach `runCandidate`'s flag read. A conjunct `∃ b, tnSt i b` in `mainOwnAt` loses `b` at
   `processRPC`'s post (and `runFollower`'s, `leaderLoop`'s, `runLeader`'s `mainOwn`); a relation `flag → b` inside
   `mainOwnAt` (with a ghost mirror of the flag) is not preserved by the handlers: `appendEntries`, `requestVote`,
   `installSnapshot` (and `leaderLoop`, `checkLeaderLease`, `dispatchLogs`) may step down (`b := false` by `roleLaw`)
   from any `mainOwnAt`, including the one `timeoutNow` just returned with the flag set. Raft's code never does that (the
   follower and leader loops exit at the role change; `runCandidate` steps down only before its `defer` clears the
   flag), but the handlers' specs are uniform in the state, so no predicate of `mainOwnAt` alone can carry it. What does
   (all raft-internal, kits `True`):
   - `RNames.cft : GName` (allocated in `NewRaft`); `cftCell r γf := inv cftN (∃ F, ownBool flag 1 F ∗ ghostVar γf ½ F)`
     (the flag's mirror; replaces the persistent `□ P` slot), `isRaft_cftCell` at `rc.names.cft`; `wp_cft_Load` with the
     mirror half (the value agrees) and without it (any value: `appendEntries`, `electSelf`), `wp_cft_Store` with it.
   - `mainOwnAt`'s `⌜True⌝` becomes `∃ b, rc.hk.elect.tnSt i b` (the ~20 sites that drop that slot with `-` name it and
     frame it back), and `mainOwnAtG r γ rc i s st P` the same body with the slot `P` (`mainOwnAt = mainOwnAtG … (∃ b, …)`,
     `mainOwnAtG_mono`), so the armed state is `mainOwnAtG s stCandidate (tnSt i true)`;
   - the flag's mirror half `cftH rc F := ghostVar rc.names.cft ½ F` outside `mainOwnAt`, with
     `mainOwnC s st := ∃ F, cftH rc F ∗ (⌜F = false⌝ ∗ mainOwnAt s st ∨ ⌜F = true ∧ st = stCandidate⌝ ∗ mainOwnAtG s st
     (tnSt i true))`; `mainOwn := ∃ s st, mainOwnC s st ∗ …`; `runCandidate`'s, `runLeader`'s and `leaderLoop`'s
     preconditions `mainOwnC` (at `stLeader`, `F = false`);
   - `processRPC`: pre `mainOwnAt s st ∗ cftH rc F`, post `∃ s' st' F', cftH rc F' ∗ (⌜F' = F⌝ ∗ mainOwnAt s' st' ∨
     ⌜F' = true ∧ st' = stCandidate⌝ ∗ mainOwnAtG s' st' (tnSt i true))` (with today's relational facts); `timeoutNow`:
     pre `mainOwnAt s st ∗ cftH rc F`, post `cftH rc true ∗ mainOwnAtG s stCandidate (tnSt i true)`; the other handlers
     unchanged (they never touch the mirror);
   - `setState(st)`: takes `tnSt i b`, returns `tnSt i (if st = stCandidate then b else false)` (`roleLaw` at `st ≠
     stCandidate` takes and returns it; 12 call sites); `electWhy`'s TimeoutNow disjunct `⌜b = true⌝` over the token the
     `.term .elect` window lends (`winElect … := ∃ b, tnSt i b ∗ (⌜rc.pvd⌝ ∨ ⌜b = true⌝ ∨ pvQuorum …)`), `winPost` at
     `.term .elect` returns `tnSt i false` (so `winElect`, `winPost`, `stWinB` lose persistence: `CrashLaws`' window
     destructuring, `electSelf`, the antithesis' `ant_stElect`/`winRes_elect` follow, minimally);
   - `runFollower`'s loop keeps `F = false` (a post with `F' = true` has `st' = stCandidate`: the loop exits);
     `runCandidate` reads the flag with the mirror (`F = true` gives `tnSt i true` for `electSelf`'s window), and its
     `defer` stores `false` (mirror `false`), so it returns `mainOwnC` with `F = false`.
   Size: ~0.7-0.9k lines raft (cftCell/mirror 0.1k, slot and `mainOwnAtG` 0.15k, `setState` and its 12 sites 0.1k, the
   loops and `processRPC`/`timeoutNow` 0.25-0.35k, windows/`electWhy`/`winPost` persistence 0.1-0.15k), ~0.05k client
   (defaults, `ant_stElect`'s disjunct). Over 12.0's 0.3-0.6k, and only worth building once S2 is decided (with fix (a)
   the client's `true` is provable; without it the obligation is false).

#### 12.3.B (helper hk, 2026-12-01): design G built, as written
X1 and X2 built on raft by design G (§8 "Helper hk"); no call site where the design did not fit. Beyond §12.3.A: the leader
loop's invariant gains an *armed* disjunct (the TimeoutNow case leaves the loop at its next check); `runCandidate`'s loop
keeps only `∃ F, cftH F`; `setState(Candidate)` lends no token (`tnIn`). The client still has `tnSt := True`.

### 12.4 Summary and order

| law | needs (raft) | needs (client) | size (client + raft) |
|---|---|---|---|
| `logWrite`, `logDel` | F1, N1 | D1, D2, the laws | 0.45-0.7k + 0.25-0.5k |
| `appFol`, `aeFol` (and (e)'s commit reasons) | FC1, FC2, F1, `done_pers` | D3, the lookup, the two laws | 0.6-1k + 0.5-0.8k |
| `stWrite` (transfer) | X1, X2, and S (Go) | `xf`, the law | 0.3-0.45k + 0.4-0.8k (+S) |

Order: S's confirmation first (it decides whether 12.3 and (e)'s TimeoutNow reply are provable as the program stands); D1-D3 into
(d) now; F1 and FC1/FC2 before (e) (they shape the obligation and `respLaw`'s call site); 12.1 then 12.2 after (e); 12.3 last.
No item changes statement text, trusted text or an axiom, or adds a premise a client proves non-trivially, **except S**, which
changes the tracer's Go (the statement's program): coordinator-E.

### 12.5 (helper hg, 2026-12-01): TLC on the race streams; S2's fix (b) designed and checked, fix (a) measured

Branch `hraft-antithesis-h2b-hg/2026-12-01` (from `0db215662f`). No Lean, tracer, checker or binding changed: test
streams and a test only (`check/testdata/races/gen-b2.py`, `races_test.go`'s `TestRaceTimeoutNowRecvWithReply`). Fix (a)
was measured on a scratch overlay of the Go checker and a scratch copy of the TLA+ binding (helper's scratch
`/shared/tmp/zeldovich-proving-3/h2b/hg/`: `fixa/`, `tlc-races.sh`, `run-harness*.sh`).

**TLC agrees with the Go checker on the four race streams** (VM, `/opt/i68-hrf/antithesis-fm`'s `streamcheck.py`, whose
`RaftBinding.tla`, `HashicorpRaft.tla`, cfgs and manifest are identical to `third_party/hashicorp-raft-formalized/spec/`;
`RaftBinding.cfg`):

| stream | Go `check.Check` | TLC | TLC, binding with fix (a) | Go and TLC, stream as (b) emits it (`-b2`) |
|---|---|---|---|---|
| `syncrole-before-timeoutnow-reply` (S) | REJECTED 83 | REJECTED 83 (`stable.set CurrentTerm 5`) | REJECTED 83 | REJECTED 83 |
| `syncrole-before-timeoutnow-reply-fixed` | ACCEPTED 83 | ACCEPTED 83 | ACCEPTED 83 | ACCEPTED 83 |
| `s2-timeoutnow-after-own-candidacy` (S2) | REJECTED 55 | REJECTED 55 (`stable.set CurrentTerm 4`) | **ACCEPTED 55** | **ACCEPTED 55** |
| `s2-control-received-as-leader` | ACCEPTED 55 | ACCEPTED 55 | ACCEPTED 55 | ACCEPTED 55 |

Both fixes close S2 and neither closes S: S's own fix (read the role, flush, report, under `roleMu`: 12.0.S) is needed
with either.

**Fix (b): what the tracer can do.** The consumer channel is already unbuffered (`Transport`: `make(chan raft.RPC)`), so
`tt.consumer <- handed` returns only once raft's main loop has received the request. After the take, main runs
`processRPC` → `checkRPCHeader` → `timeoutNow`: `setLeader("", "")` (a `LeaderObservation`, which `observe` ignores),
`setState(Candidate)` (its observer, `flushReply` then `reportRole`, only if the state changes), the flag, `Respond` (into
`f.in`); then, if raft was not a candidate, `runCandidate` → `electSelf` → `setCurrentTerm` → `beforeWrite` (`flushReply`
first); if it was, back to its `select`. The tracer sees nothing of the take itself. Three placements of the receive:
- **(b0) naive**: `Emit(evRecv timeoutnow)` after `tt.consumer <- handed` returns. **Wrong**: main can reach `electSelf`'s
  `beforeWrite` before the deliverer runs again, and that flush reports the reply with `n ∉ tn` (no step), then the
  election's term write with `transfer` false: REJECTED; the late receive then leaves `n` in `tn`. `gen-b2.py`'s `-naive`
  streams (each receive just after its reply): REJECTED 55 on S2's run **and on its control**.
- **(b1) first reporter**: `inFlight` gains `recvd`; the deliverer, after the handoff returns, emits the receive under
  `replyMu` unless done; `flushReply`, finding an answer, emits it first if not done. Correct (rows below), but two emitters
  and a flag for no gain over (b2).
- **(b2) with its reply**: `deliverOne` emits nothing for a TimeoutNow; `reportReply`'s `*raft.TimeoutNowRequest` case
  emits `evRecv("timeoutnow", src, {})` then `evReplyTN(src)`, both under `replyMu` (nothing for an error answer, as for
  the reply today). Go: 3 lines deleted, 1 added; nothing else in the tracer moves.

**The interleavings, (b2) against B as it stands** (A accepted, R rejected; "today" is the tracer at `0db215662f`):

| # | run (raft at the take; what follows) | reports, in order | B | outcome |
|---|---|---|---|---|
| B1 | follower takes it (X-1) | `role candidate` (observer); `rpc.recv`, `rpc.reply` (`electSelf`'s `beforeWrite` flush, or the deliverer's poll); `stable.set CurrentTerm T+1` | `BecomeCandidate` (`n ∉ tn`); `tn ∪ {n}`; `TimeoutNow(n)`: candidate, `transfer`; `StartElection` by `transfer` | A (b1: if the deliverer's receive precedes the observer's report, `Role` takes `TimeoutNow`, the reply no step: A; b0: R, above) |
| B2 | leader takes it (S2's control) | as B1; the `candidate` report is from leader | `BecomeCandidate` has no guard on the old role (M 100), then as B1 | A (`…control…-b2`; the note `T-timeoutnow-to-leader` no longer fires, coverage only) |
| B3 | **S2**: the heartbeat timer fires before the take | `role candidate` (own), pre-vote, election, `role leader`, noop; then B2 | own candidacy `BecomeCandidate` (`n ∉ tn`: the receive is not reported), election by pre-grants; then B2 | **A** (`s2-…-b2` ACCEPTED 55; today REJECTED 55) |
| B4 | candidate in its round takes it (no observer); the round times out (the `defer` clears the flag), the next round pre-votes | `rpc.recv`, `rpc.reply` at the deliverer's poll or the next write's flush; pre-vote sends; `stable.set` | `TimeoutNow(n)`: `transfer` (raft has no flag: B is more permissive, as today, X-10); the election accepted by pre-grants or `transfer` | A |
| B5 | candidate takes it, then `setState(Follower)` (a higher term) on main | observer: `rpc.recv`, `rpc.reply` (`Respond` came before), then `role follower`; the adopt write | `TimeoutNow(n)` (the reported role is already candidate), `BecomeFollower` clears `transfer`, `AdoptTerm` | A |
| B6 | candidate takes it, then `setState(Leader)` | observer: receive, reply, `role leader` | `TimeoutNow`, `BecomeLeader` clears `transfer` | A |
| B7 | **S**: as B5, another goroutine's `syncRole` reads `Follower` before main's observer flushes | without S's fix: `role follower`, then receive, reply | `TimeoutNow(n)`: candidate with `transfer` while raft follows; the next adopt is `StartElection`: R | **R** (`syncrole-…-b2` REJECTED 83): (b) does not close S. With S's fix the reader's flush (it read the state stored after main's `Respond`) emits receive and reply first: A (`…-fixed-b2`). (b2) emits the receive inside the flush, so 12.0.S's argument is unchanged: (b) does not reopen S |
| B8 | can a `role` report fall between the receive and its reply (two `Emit`s under `replyMu`, not `roleMu`)? | — | — | only S's report (B7): main is the flusher or waits on `replyMu` in its observer; a `candidate` report cannot (main's last `setState(Candidate)` before `Respond` was reported before `Respond`); with S's fix every role report flushes first and comes after both. So on (b2)'s streams `tn` is non-empty only between the two events, and `Role`'s `TimeoutNow` branch never fires: B behaves on them as with fix (a) |
| B9 | an error answer (`checkRPCHeader`; not reachable in H2: one protocol version) | nothing | `tn` unchanged | A. Today: a receive with no reply leaves `n ∈ tn` until a boot or the next TimeoutNow reply, and the node's next own candidacy is taken for a transfer (`transfer` true while raft pre-votes: over-permissive, not a rejection); (b2) removes it |
| B10 | crash between the take and the reply | nothing for the TimeoutNow | — | A (today: the receive, `tn` cleared by `boot`) |
| B11 | the deliverer's `syncRole` before the handoff | unchanged | — | as today (no request in flight) |
| B12 | **the append receive** | unchanged: `rpc.recv append` stays before the handoff | — | not moved. 12.1's design needs it there: `pending[n]` (B's `Replied`) holds the request's fact from the receive, which `Garbage` then keeps while raft writes for it; the client's flight token is minted at the set, before the handoff (D1, L4); no guard of B orders an append receive against a role report. Only `timeoutnow` moves |

**(b2) on real streams.** `gen-b2.py IN OUT` applies (b2) to a stream (each `rpc.recv timeoutnow` moved just before the
node's next `rpc.reply timeoutnow`; dropped at a `boot` or the stream's end first): raft's run is the same, so this is
the stream (b2)'s tracer would emit. On the 200 H0 harness streams (`/shared/tmp/i68/streams{,-live}/`, 174 with
TimeoutNows, 800 receives, 2 dropped): all 200 ACCEPTED, as before the transform.

**Fix (a) measured** (`role candidate` → `BecomeCandidate` always; `tn` loses the `role` clause; 2 lines of TLA+, 5 of
`binding.go`, as an overlay): the 560 differential fixtures agree with TLC's recorded verdicts exactly as before (kind,
event, notes, state counts: nothing moved; 4 of the 7 recorded traces have TimeoutNows); the 200 harness streams all
ACCEPTED, identical lines; TLC with the patched TLA+ gives the table's column and leaves the 7 recorded traces ACCEPTED at
their lengths. On (b2)'s streams (a) changes nothing (B8).

**What each changes.**
- (b2): the tracer's Go (the statement's program; 4 lines) and its proof: `deliverOne`'s TimeoutNow branch loses its
  report (`RxDefs`' `tnRxLaw` becomes report-free: `rxSet` and the obligation), the TimeoutNow reply obligation
  (`tnReplyObl`, `reportReply`'s TimeoutNow case) reports two events (`accOk_recvTimeoutNow` then
  `accOk_replyTimeoutNow`, both proved); the client's discharge of the two laws. B, the checker (Go, Goose translation,
  Lean transcription, its proofs), `Sim` and the differential: unchanged. X1 (12.3.A, design G): at `respLaw(.tn)` the
  view has `tnIn = false` (the receive is not reported yet), so the client grants `tnSt i true` from the flight map's
  entry instead: invariant `xf = true ⇒ (V i).xfer ∨ the open entry is an answered .tn`, kept because the freeze reports
  that reply (receive then reply: `xfer`) before the election's write. `sim_replyTimeoutNow`'s premise `tnIn → role =
  candidate` is then needed at the reply's obligation, and still needs S's fix and X2. Lean ~0.1-0.2k.
- (a): the vendored binding (Antithesis's spec, `third_party/`: our copy diverges from upstream's) and with it the
  checker, the statement's other program: `binding.go` (5 lines; its Goose translation), `Tla/Binding.lean`, the
  checker's refinement proofs that read `tn` (`State__Role_`, whose callees lose `Set.Has`/`TimeoutNow`; `State__Step`'s
  `tn'`; `Within/*`; `StateLaws`, `Rep`), `Sim/Defs`' `roleV` (`tnIn` no longer cleared by `candidate`) and `Sim/Role`'s two
  cases, `LeanDiff`; the differential's TLC verdicts should be regenerated under the new TLA+ for the record (none moved
  in Go). X1: `xf = true ⇒ (V i).xfer ∨ (V i).tnIn` (hf). Lean ~0.2-0.4k, mostly deletions, spread over the proved checker.

**Recommendation: (b), in its form (b2).** It changes only this repository's tracer, the smallest change in Go and in
Lean, and leaves the vendored binding and the checker, whose agreement with TLC on 560 fixtures is the evidence that the
statement means what B means, untouched; it also removes the stale-`tn` over-permissiveness (B9). Its risks: the stream
no longer marks when the transport received a TimeoutNow (B cannot tell; coverage note `T-timeoutnow-to-leader` stops
firing on our streams), and the naive form (b0) is wrong, so the Go change must be (b2)'s and not "emit after the
handoff". (a) is the right fix if B is meant to accept a tracer that reports the receive at the transport (any such
tracer hits S2), and could go upstream; it is compatible with (b2) (B8). Either way S's fix is still needed (B7).

### 12.6 (helper hh, 2026-12-01): the reply reports (`rxRep`) and FC2's reply read, case table

Written before building (the rule: the interleavings first). FC2's read: `reportReply` reads `CommitIndex()` before it
switches on the request's kind (tracer.go 131), so the read's bound `k` is named by the reply's step before the read
(`replyStep`'s `∃ k, (⌜k = 0⌝ ∨ attS ∗ cidxLb k) ∗ ∀ c, cidxProv c -∗ ⌜k ≤ c⌝ -∗ …`): an append's obligation names
`k = min lci (prev+|ents|)` for a success (raft's bound on the answer, `ChanAnn.tc`, through the client's commit tie
`tieCF`), `0` otherwise; `attS` (`Attach` has run, at some names of the `attached` channel: `replyStep` is part of
`isTracer`'s lock invariant, so it cannot name `isTracer`'s; `isTracer_att` moves `isTracer` to them) comes from the
deliverer (`deliverOne` now takes `attDone`, `deliver` has it from `await`).

The reply's report of an append (A), vote (V), pre-vote (P) answer `ok`, term `rt`, with commit `c` read. Every row is
at the frozen image (§11 I1/I2: the open answered entry `γi`'s record `im` agrees with the image `M i` on `ub`, `log`,
`vterm`, `sc`, `SlotOk.frz`; the view's stores are `M i`'s, `ImgD`), with `respFreshImg m ok rt im`.

| # | case | commit `c`'s provenance | outcome |
|---|---|---|---|
| R1 | A success, not a heartbeat shape | `c = 0` | A: `.follower` (`0 ≤ lci`, `0 ≤ prev+|ents|`) |
| R2 | A success | `c ≤ lci ∧ c ≤ prev+|ents|` (any provenance) | A: `.follower` |
| R3 | A success | follower commit naming `done … γc` with `γc = γi` (this flight) | A: the records agree, so `c ≤ lci ∧ c ≤ prev+|ents|`: R2 |
| R4 | A success | follower commit of an earlier flight `γc ≠ γi` | A: `γc`'s entry is closed (one open entry: the cell's), answered (a `done` is an answered stage), so D3's record `x` with `aeLow m0 ≤ x.1` (FC2) and `Tok.cidx x.1`: `.seen` at `x.1 ≥ c` |
| R5 | A success | leader commit of `T' ≤ T` (`cidxLead`) | `lateCommit_or_covered` (the wire's `aePrev`, the sender's `leaderIs`, `snd ≠ i`): `lci < c`, `.leader T' Q` (`matchJ_acks`, `ledCommit_get`; `T' ≤ v.dur.term` from `σ.term i ≤ v.dur.term`); or covered: R2 |
| R6 | any | boot | R (`boot` hook `False`) |
| R7 | A success, heartbeat shape (`prev = 0, ents = [], lci = 0`, any `pt`) | any | **open** (`AntOpenAt.rxHb`): `sim_replyAppendOk` needs `σ.acked i T 0`, raft's `aeResp` gives `⌜isHb⌝ ∨ ackIs` (the `hb` disjunct is `processHeartbeat`'s); the tracer passes heartbeats through the consumer (`SetHeartbeatHandler` is not passed on), where raft's `appendEntries` does ack, but its interface does not say so |
| R8 | A failure | `c = 0`, R4 | A: `sim_replyAppendFail` (the commit not moved: `Tok.cidx`, `0` from `Sim`'s `commitOk`); a follower commit of this flight is refuted (the record's `ok = false` vs `done`'s `true`) |
| R9 | A failure | leader commit not yet reported | A: `sim_replyAppendFailMoved.law` (helper hm: proved, `Sim/FailMoved.lean`, the case table below; was the open `AntOpenAt.rxFailMoved`). B accepts (`LateCommit`, B 388-390); a stale leader's append to a leader of a later term that has committed `c` and not yet sent or applied it reaches this |
| R10 | V any | `0`, R4 (`γc = γi` refuted: the records' requests differ, `.ae` vs `.rv`), leader | A: `accOk_replyVote`/`accOk_replyVoteLed` (a grant: the view's vote token, `viewToks`, from `respFreshImg`'s `vterm = T`, `sc = c` and the frozen image; `c ∈ srvs` by `candIs_srv`) |
| R11 | P any | any | **open** (`AntOpenAt.rxPv`): `sim_replyPrevote` needs `c ∈ σ.srvs` (no fact of a pre-vote request reaches the replier: the wire's pre-vote annotation is `True`, `pvReq` is the header) and, for a grant, `upToDate li lt` against the log and the pre-grant token (`PvTok`), which neither `respFreshImg (.pv …)` nor the wire give |

**R9 checked against the binding (helper hm, 2026-12-01, before building).** B 388-390 (`Reply`, `ev.kind = "append"`,
`~ev.resp.success`): guard `ev.resp.term <= currentTerm[n]`; effect `IF moved THEN LateCommit(n, ev.commit) ELSE
UNCHANGED commitIndex` (`LateCommit` = `LedCommit(n, c)` and `commitIndex'[n] = c`), the rest unchanged; then
`Replied` (B 580-596) bumps `done[n]` down for the request and clears `pending[n]`. The transcription
(`check/Tla/Binding.lean`'s `State.reply`) is the refused vote's arm (`commitMove s k ev`) verbatim, and `commitRecOf`
gives `ledRec` (`success = false` skips the follower arm), so the step is `sim_replyVoteMoved`'s refused-vote case
composed with `sim_replyAppendFail`'s `Replied`. `sim_replyAppendFailMoved.law`'s premises are exactly what those use:

| need | premise | as in |
|---|---|---|
| guard `rt ≤ currentTerm[k]` | `rt ≤ (V i).cur.term` (`SimNode`'s `currentTerm`) | `sim_replyVoteMoved`'s `g = false` |
| `moved` | `S.commitIndex[k]! < cm` (kept by GC: `commitIndex` unchanged) | `sim_replyVoteMoved` |
| `LedCommit(n, cm)` (`ledCommit_true`), `Track`'s commit (`track_commit`: the node's log prefix `σ.C.take cm`) | `cm ≤ dur.1`, `LedOk S σ i T' cm`, `T' ≤ cur.term` | `sim_replyVoteMoved` |
| `pending[k]' = none`, the view's flight `none` | (none: `sim_pend` on the replied state) | `sim_replyAppendFail` |
| `Sim` after (`commit_post` at `V' = upd V i {flight := none}`: stores, `ann`, roles equal, `flight` only shrinks) | | both |

No case is missing: a failure reply never carries the follower-commit arm, so `moved` is `LateCommit` or nothing; the
unmoved case is `sim_replyAppendFail.law`. Proved as `HraftSim.sim_replyAppendFailMoved_ok` (`Sim/FailMoved.lean`).
#### 12.6.1 (helper hl, 2026-12-01): rows R7 and R11, written before building

**R7 (`rxHb`).** Who answers a heartbeat-shaped AppendEntries (`isHb prev ents lci`), and what the answer carries:

| # | path | answerer | ack of a success | the client |
|---|---|---|---|---|
| R7a | the RPC channel (`rpcCh`, the consumer; raft's `processRPC`) | `appendEntries` (its only success `Respond` gives `ackIs i T (prev+|ents|)`, `Raft__appendEntries.lean` 1875) | always | the tracer's channel (`raftAnn`): every heartbeat of the antithesis comes this way (`tracedTransport.SetHeartbeatHandler` drops the handler) |
| R7b | the heartbeat handler (`hbHandler`, raft's `processHeartbeat`, fix `ae71703`) | `processHeartbeat` (acks nothing: `isHb`) | never | the kits' transports (`hbAnn`); never the tracer's channel |

The `isHb` disjunct of `aeRespQ` is R7b's alone, so it is made the channel's: `ChanAnn.hb : Prop` (default `True`), and
`aeRespQ`'s `aeResp` takes `ca.hb ∧ isHb …` (`aeFail` keeps `isHb`). `hbAnn` has `hb := True`; `raftAnn` has `hb :=
hk.net.hb`, a new `NetHooks.hb : Prop` (default `True`: the kits' trivial hooks, so `hbAnn RaftHooks.trivial = raftAnn
RaftHooks.trivial` stays `rfl`). The antithesis's hooks set `hb := False`: raft's answers on its channel then carry the
ack outright (R7a), and `ant_aeRep` refutes the disjunct (no `AeHbAckH`). Raft's obligations: `appendEntries` unchanged
(it gives the ack); `processHeartbeat` gives `True ∧ isHb` (its `hbAnn`); the kits' readers (`RaftRPC.AppendEntries`, the
tracer's flight step) weaken `ca.hb ∧ isHb` to their wire's (`aeResp_hb_mono`). The tracer's obligation (`aeReplyResp`)
gets raft's answer at `(raftAnn …).hb ∧ isHb` and gives back the wire's `aeResp` (at `(wa i).hb ∧ isHb`), so the
flight step stays generic in `wa`.

**R11 (`rxPv`): the design, and why it is not closed here.** `accOk_replyPrevote` (and `…Led`) needs, at the reply's
report of a pre-vote of `c` for `T` with request fields `li lt`: (P1) `c ∈ σ.srvs`; for a grant (P2) `c ≠ i`, (P3)
`v.cur.term ≤ T`, (P4) `upToDate li lt v.cur.log`; and the wire's answer (`antWaResp (.pv …) true`) needs (P5) the
pre-grant's token `Tok.fact (preGrantFactOf i c T)`, which `sim_replyPrevote` mints only given `PvTok S c T li lt` (the
request's fact `pvFactOf c T li lt ∈ S.msgs`, or `T ≤ currentTerm[c]`).

| # | need | where it can come from | cost |
|---|---|---|---|
| P1, P2 | `c ∈ srvs`, `c ≠ i` | the sender: `preElectSelf` sends with its own header (`c = i_s`, `isSrv i_s`) to a voter `j ≠ i_s` (its `ID == localID` branch is the self-vote). `isTransport`'s pre-vote premise gains `isSrv γ c ∗ ⌜c ≠ j⌝` (raft gives it; the kit transports ignore it), the tracer's `pvLaw` passes it to `antWaReq (.pv c T …) := isSrv c ∗ ⌜c ≠ j⌝`, `pvRxLaw` to `pvRepH` | small |
| P3, P4 | the grant's term and up-to-dateness against the replier's log | raft: `requestPreVote` grants only past its term check and its `lastTerm`/`lastIdx` comparison (`getLastEntry`'s `Hlxy`). But `NetMsg.pv c T` has no `li lt`: `respFreshS`/`respFreshImg` cannot state P4. Needs `NetMsg.pv c T li lt` (and `pvReq rq c T li lt` with the fields' equations, as `rvReq`), then `respFreshS (.pv c T li lt) ok rt s := (rt = s.term ∨ (rt = T ∧ s.term < T)) ∧ (ok = true → s.term ≤ T ∧ upToDate li lt s.log)` and its image form over `im.ub`, `im.log` (the frozen view's `v.dur.term`, `v.dur.log`) | ~25 files: `NetMsg`'s every `.pv` (raft's `reqAnn`/`respAnn`/`respFresh`, `pgAnn`'s `∃ li lt`, `requestPreVote`, `preElectSelf`, the kits' and the tracer's pre-vote transports, `Proto/Hooks`' `respTok`, `Proto/Link`'s `Countable`) |
| P5 | `PvTok` at the reply | only the sender: the request's fact is added by the binding's send (`State.send`, `prevote`: `sendPreVote`) **only if** the sender is reported `candidate`, `T = currentTerm + 1` and `(li, lt)` is its log's last entry, else the request is no fact and `PvTok` needs `T ≤ currentTerm[c]` (the candidate moved past `T`) at the reply. `sim_sendPrevote.law` exports no token (`Sim/Defs.lean` 1063: `Sim` only), and the sender's tracer knows none of the three at the send (`preElectSelf`'s goroutines send concurrently with the main loop: the role and term may have moved). Needs (a) a `Sim` law `sim_sendPrevote` with the token: under `role = candidate ∧ T = currentTerm+1 ∧ (li, lt) = last` the fact's `TokOk` (as `sim_sendTimeoutNow`'s), (b) a raft hook giving the sending goroutine those facts or a token that the term has moved (as `ElectHooks.led` for TimeoutNow), (c) the tracer's `ant_pvSend` minting the fact and the wire carrying it | a `Sim` contract and an election hook: outside hl's brief (no `Sim/` contract change; hk holds the election hooks) |

Without P5 a grant's reply report cannot give the wire's pre-grant token, so `pvRepH` stays open; P1-P4 alone would
close only the refusals. hl does not build R11 (P1-P4's ~25-file `NetMsg` change, conflicting with hk's
`respLaw`/`requestPreVote` edits, buys nothing until P5 exists): `AntOpenAt.rxPv` stays, its gap now precise (above).

**R11's P5, the send's token (helper hn, 2026-12-01).** The take of a pre-vote's `rpc.send`
of node `c`, term `T`, last entry `(li, lt)`, against the sender's view `v` at the take (the binding's `State.send`
`prevote` arm: `SendPreVote` iff the fact is not in `msgs`, `role = candidate`, and the request equals
`PreVoteRequest(k, currentTerm + 1)`; `PvTok` = the fact in `msgs` or `T ≤ currentTerm[c]`):

| # | `v` at the take (raft: `preElectSelf`'s goroutine sends concurrently with the main loop) | binding | `PvTok` after |
|---|---|---|---|
| S1 | candidate at `T - 1`, last entry `(li, lt)`, fact not in `msgs` | `SendPreVote` adds it | yes (in `msgs`) |
| S2 | as S1, fact already in `msgs` (the same round's send to another voter, or a re-run round at the same term and log) | unchanged | yes (in `msgs`) |
| S3 | term `≥ T` (elected, or adopted a later term, since `preElectSelf`) | no fact, or any | yes (`T ≤ currentTerm`) |
| S4 | candidate at `T - 1`, a different last entry (stepped down, appended, a new round at `T - 1`) | no fact for this request | **no** |
| S5 | follower at `T - 1` (stepped down at the same term) | no fact | **no** |

S1-S3 are `PvSendOk v T li lt` (`Sim/SendPrevote.lean`): `(v.role = candidate ∧ T = v.cur.term + 1 ∧ li = |v.cur.log| ∧
lt = lastTerm v.cur.log) ∨ T ≤ v.cur.term`. **Built** (no existing `Sim/` statement changed; `TokOk`'s `prevote` arm, `False`
before, is now `m ∈ msgs ∨ m.term ≤ currentTerm[m.src]`, i.e. `PvTok`; `tok_stable` kept: steps grow `msgs` and terms,
`GC` drops the fact only when `T ≤ currentTerm[c]`, `isGarbage_prevote_true`, moved to `Sim/Step.lean`):
- `HraftSim.sim_sendPrevoteF.law` / `sim_sendPrevoteF_ok` (`Sim/SendPrevote.lean`): `sim_sendPrevote.law`'s premises and
  `PvSendOk (V i) T li lt` give `Sim` and `TokOk S' (.fact (pvFactOf i T li lt))`; `tokOk_pv : TokOk S (.fact (pvFactOf c
  T li lt)) ↔ PvTok S c T li lt` (what the replier passes to `sim_replyPrevote`);
- `accOk_sendPrevoteF` and `ant_pvSendF` (`TracerPv.lean`, linking by its import of `TracerTx`): `ant_pvSend`'s step over
  **the hypothesis raft must supply** to the sending goroutine, for the request `rq` it sends (fields `li =
  uint.nat rq.LastLogIndex'`, `lt = uint.nat rq.LastLogTerm'`, `T` its term):

  `PvSendH ac γr i T li lt := ∀ v : NodeV, roleG γr i v.role -∗ viewH ac.γ i v ={⊤}=∗ ⌜PvSendOk v T li lt⌝ ∗ roleG γr i v.role ∗ viewH ac.γ i v`

  (at the send's take, against the tracer's view of node `i`: its half `viewH` and the role it reported `roleG`, both
  given back), and it mints `tokF ac.γ (.fact (pvFactOf i T li lt))` for the sender (`i` the reporting node; the wire's
  `c` is `i` by P1).

**Left open (precise).** (1) S4/S5 are reachable in raft (an abandoned round's goroutine sends late) and no token exists
for them; their grants are never counted (the round's response channel is dropped), so raft's hook should give
`PvSendH` only for the current round and the wire's annotation must allow the abandoned case: `antWaReq (.pv c T li lt)
:= tokF (.fact (pvFactOf c T li lt)) ∨ <round abandoned>`, with the grant's response carrying the pre-grant token only in
the first case (`respTok`/`pgAnn` then count only the current round's). (2) The wire cannot carry the token yet: the kit's
`NetMsg.pv c T` has no `li lt` (P4's `NetMsg.pv c T li lt`), so no annotation of the received request names the reply's
`(li, lt)`; and `pvLaw`'s send premise (`tracer/TxDefs.lean`) takes no `PvSendH`. Once raft gives both, `ant_pvLaw`'s send
is `ant_pvSendF` and `antWaReq (.pv c T li lt)` carries the token; `pvRepH`'s grant then gets `PvTok` by `tokOk_pv` (with
P1-P4 for the rest).

**R11's P1-P4, built; P5's raft hook, designed (helper ho, 2026-12-01).** Built (raft hook class, kits trivial; the
contracts' Today/With/Why/Risk in ho's `PACKET.md`):
- `NetMsg.pv c T li lt` (the request's last entry) everywhere; `pvReq rq c T li lt` pins `Term`, `LastLogIndex`,
  `LastLogTerm` (as `rvReq`); `pgAnn`'s and `pvP`'s response annotations are `∃ li lt` (the tally needs no fields).
- P3/P4: `respFreshS`/`respFreshImg (.pv c T li lt) ok rt` gain `ok = true → term ≤ T ∧ upToDate li lt log` (the image's
  `ub`, `log`): `requestPreVote` carries its term check (`req.Term < currentTerm` refused) and its `getLastEntry`
  comparison out of their `wp_join`s to the grant. `respFresh` (the stores) unchanged but arity.
- P1/P2: `isTransport`'s pre-vote premise gains `⌜c = i ∧ j ≠ i⌝ -∗ isSrv γ c` (`preElectSelf`: its header is its own,
  `isSrv γ i` from `srvOwn_facts_R`, the `ID == localID` branch skipped); the kit transports ignore it; the tracer's
  `RequestPreVote` passes it to `pvLaw`'s send, and the wire carries it: `antWaReq (.pv c T li lt) := gprot.isSrv γg c ∗
  ⌜c ≠ j⌝` (`ant_pvSend`, hn's `ant_pvSendF`); `pvRepH` takes the received request's wire annotation `(wa tc.i).req (.pv
  c0 T li lt)`, so a refusal's report has P1 and a grant's P2.
- Left in `pvRepH` (`AntOpenAt.rxPv` stays): a grant's pre-grant token (P5).

**P5, why `PvSendH` cannot be raft's at the send, and the hook that can.** The sending goroutine holds nothing of
main's state, and the view moves under it (S4/S5): no raft hook makes `PvSendOk` true at a late send. What raft can
give is *which round* a send belongs to and *whether that round is still live*, so that the client mints the fact
token when the round is live (then the view is the round's: S1-S3) and an "abandoned" record otherwise, and the tally
(which counts only its own round's answers) refutes "abandoned". Keying by the request `(i, T, li, lt)` is not enough:
round 1 at `(T, L)` steps down without a log change, a late send records "abandoned `(i, T, L)`", a later round 2 at
the same `(T, L)` cannot refute it. So rounds are epochs:

| | Today | With | Why | Risk |
|---|---|---|---|---|
| **P5a** a pre-election epoch token, main's | none | `ElectHooks.pvSt : SID → Option (Nat × Nat × Nat × Nat) → IProp` (exclusive, `True` default; `NewRaft`'s caller gives `pvSt i none`), in `mainOwnAt`'s slot beside `tnSt`; `some (e, T, li, lt)`: main is in pre-election epoch `e` for that request | the client's invariant ties a live epoch to the view (`some (e, T, li, lt)` with main ⇒ the view is a candidate at `T-1` with last `(li, lt)`) | medium: `mainOwnAt` is wide (hk's X1 precedent: ~0.3-0.6k) |
| **P5b** the round opens at `preElectSelf` | `preElectSelf` asks nothing of the client | a client law `pvOpen` (with `respLaw`/`roleLaw` in `isRaft`): from main's state (`srvVq`, the role quarter at `Candidate`, `s.term + 1 = T`, `(li, lt)` = last of `s.log`) and `pvSt i o`, it gives `pvSt i (some (e, T, li, lt))` and a persistent `hk.elect.pvRd i e T li lt` for a fresh `e` | the goroutines carry the epoch; main keeps the live token | low-medium |
| **P5c** the round closes | — | `roleLaw` at a change away from `Candidate`, and the `.term` windows (`winElect`/`winPost`, any term write), take `pvSt i o` and give back `pvSt i none` (as `tnIn`/`tnOut`) | after them the view may leave the round's state | medium (the same sites as X1) |
| **P5d** the send | `isTransport`'s pre-vote: P1/P2 (built) | `+ hk.elect.pvRd i e T li lt` for the request's fields | the client's send mints `tokF (.fact (pvFactOf i T li lt))` if epoch `e` is live (its invariant gives `PvSendOk`, hn's `ant_pvSendF`), else a persistent `dead e` record; the wire carries `token ∨ dead e` with `e` | low |
| **P5e** the tally | `pvP`/`pgAnn` count `respAnn` | `pvP`'s response annotation names the round's epoch (`e` of `preElectSelf`, as `γp`); `pvTally`/`pvQuorum` carry it to `electWhy`, which main reaches holding `pvSt i (some (e, …))` | the client's `ant_stElect` refutes `dead e` against the live token, so every counted grant has its pre-grant token | medium |

The replier's grant (`respTok (.pv …) true`) then becomes `tokF pregrant ∨ dead e` (the binding adds no pre-grant for a
non-fact request, `State.reply`'s `prevote` arm: a grant of an abandoned round's request is accepted without one), and
`pvRepH`'s grant is `sim_replyPrevote` with `PvTok` by `tokOk_pv` in the first case and without in the second.
Estimate: raft ~0.5-0.8k (P5a/c mostly at X1's sites), client ~0.3-0.5k. Not built by ho (budget).

**P5 does not fit raft's code: a TimeoutNow inside a live pre-vote round (helper hp, 2026-12-01; nothing built).**
Checked against the pinned raft (`dd4346d`, `/shared/hashicorp-raft/raft.go`) before building. A TimeoutNow does not
end a pre-vote round: `timeoutNow` (2232-2237) sets the role (already `Candidate`: no change, `setState`'s `tnIn`) and
the flag, and `runCandidate`'s loop goes on counting the round's pre-votes and calls `electSelf` at their quorum
(320-355; the flag is read only at the next round's start, 297). While the flag is set, `appendEntries` does not step
a candidate down at its own term (1480: `state != Follower && !flag`), so the round's candidate may store or truncate
entries; raft's own `processRPC` spec says so (its last disjunct: `Candidate`, term unchanged, the log changed,
another leader of the term). ho's S4 row ("a different last entry: stepped down, appended, a new round") missed the
case "appended **without** stepping down, in the same round":

| # | step (node `i` candidate at `T-1`, round `e` live: `pvSt i (some (e, T, li, lt))`, some goroutines not yet sent) | P5 as designed | outcome |
|---|---|---|---|
| P5-O1 | the leader `ℓ` of `T-1` (a transfer) sends `TimeoutNow`; `i` answers (`setState(Candidate)` lends nothing, flag set, `respLaw(.tn)`: `tnSt i true`) | `e` stays live (P5c closes only at `roleLaw` away from `Candidate` and the term windows) | the round goes on |
| P5-O2 | `ℓ`'s AppendEntries of `T-1` with entries past `li`: no step-down (flag), the follower log window stores them (`logWrite`; or a truncation, `logDel`) | the log windows lend no `pvSt`; the view's log leaves `(li, lt)` while `e` is live | **the client's invariant `some (e, T, li, lt) ⇒ the view is a candidate at T-1 with last (li, lt)` breaks at the log window**: the client cannot refuse the write (B's `StoreEntries` has no role guard, HashicorpRaft.tla 328; `sim_logStoreFollower` needs only `role ≠ leader`) and does not see the flag there |
| P5-O3 | a late goroutine of `e` sends `(T, li, lt)` (S4 at a live epoch) | the send needs `PvSendOk` (false) to mint, `e` not live to record `dead e` (it is live) | stuck (with O2's broken invariant the client would mint a false token: the binding adds no fact, `SendPreVote` needs the current last entry) |
| P5-O4 | the round's pre-vote quorum (O3's grant counted: raft cannot tell), `electSelf` citing `pvQuorum` of `e` | `ant_stElect` refutes `dead e` against the live `e` | false here: B accepts this election by `transfer` (the TimeoutNow's reply set it), not by pre-grants (O3's grant added none); so a `pvQuorum` election must go the transfer route when the view has `xfer` (§12.3's open `ant_stXfer`), or `e` must be closed at O1 and raft must cite `b = true` |
| P5-O5 | raft keeps `pvSt i (some e)` across `processRPC` in `runCandidate`'s loop (to cite `e` at O4 when no TimeoutNow came) | `mainOwnAt`'s slot is existential at every handler's post (`processRPC`'s post: `mainOwnP`, `mainOwnAt s' st'` at any slot value; §12.3.A point 2, why hk's `runCandidate` loop forgets the armed state) | **not in ho's 0.5-0.8k**: each handler (`appendEntries`, `requestVote`, `requestPreVote`, `installSnapshot`, `timeoutNow`) and `processRPC` need a post that returns the slot's `(b, o)` unchanged when the role stays and the term is not written, else the `roleLaw` image (`false`, `none`) |

Every repair needs O5's relational handler posts (to keep either `pvSt (some e)` or, after a TimeoutNow, `tnSt true`
across `processRPC`, which hk's loop does not keep), and O4 ties P5 to the transfer route:
- (a) **close the round at the TimeoutNow**: `respLaw(.tn)` also takes `pvSt` to `none` (it already holds main's slot
  token); O2/O3 then meet a dead epoch (`dead e`, the client's invariant intact); at O4 raft cites `b = true` (the
  armed state kept across `processRPC` by O5's posts, `runCandidate`'s loop keeping hk's armed disjunct), so the client's
  pre-vote route sees only live epochs and the TimeoutNow case falls to `stWrite`'s transfer case (open, §12.3). Raft
  ~0.5-0.8k (P5a/c) + ~0.4-0.7k (O5's posts, the armed loop), client ~0.3-0.5k: over this helper's 1.4k.
- (b) the client's invariant `some e ⇒ round state ∨ (V i).xfer`, with a raft hook at O2 (the non-step-down branch
  proving the TimeoutNow answered, i.e. `tnSt i true` reaching `appendEntries`' log window): the same O5 posts (the
  armed state must enter `processRPC`), plus the reply-before-write order for `xfer`; and O4 still needs `ant_stXfer`.
(a) is the smaller and keeps P5's client argument as designed. Either way P5's raft part is ~1-1.5k, not 0.5-0.8k;
`AntOpenAt.rxPv` stays.

**Repair (a) + P5, the plan checked call site by call site: three more rows (helper hq, 2026-12-01; nothing built).**
Before building (a) and P5a-e, every changed statement was traced to its call sites (plan:
`/shared/tmp/zeldovich-proving-3/h2b/hq/PROGRESS.md`). Three places where the design as written does not fit:

| # | design row | what it assumes | what the code has | the fix that fits | cost |
|---|---|---|---|---|---|
| P5-G1 | P5d/P5e: "the wire carries `token ∨ dead e` with `e`", "`pvP`'s response annotation names the round's epoch" | the epoch `e` of a send reaches its reply's report and comes back to the round that counts it | the wire is keyed by `NetMsg` alone: `ChanAnn.req m`, `ChanAnn.resp m γc ok rt` (`iface/Net.lean` 518), the kit's `raftSvc` (`(wa j).req (.pv c T li lt)`, `wAnn (wa j) (.pv c T li lt) …`, `hraftnet/rpctransport/Transport__RequestPreVote.lean` 41-46), `isTransport`'s pre-vote post `respAnn hk j (.pv c T li lt) ok rt` (`iface/Net.lean` 932), `pgAnn`'s `∃ li lt rt, respAnn hk j (.pv i T li lt) true rt`. Two epochs share `(i, T, li, lt)` (ho's own example), so a reply annotated `tokF pregrant ∨ ∃ e', dead e'` cannot be refuted by the live round `e`: the round holds `e` live, the `e'` may be another's. Each annotation *instance* is the request's own (net.rpc is CPS), but its *predicate* names only `m` | a ghost epoch in the message: `NetMsg.pv c T li lt e` (rpcP's, `raftSvc`'s, the deliverer's `∃ e`; raft passes it through `respLaw`, `done`, `flight`; `pgAnn i T e j`; the tracer's `antWaReq (.pv c T li lt e) := isSrv c ∗ ⌜c ≠ j⌝ ∗ (tokF pvFact ∨ dead c e)`, `respTok (.pv c T li lt e) true := tokF pregrant ∨ dead c e`). Another pass over every `.pv` (ho's P4a list, ~25 files); or a per-request ghost argument of `ChanAnn.req`/`resp` (wider) | raft+kits ~0.2-0.3k |
| P5-G2 | P5a's Why: "the client's invariant ties a live epoch to the view (`some (e, T, li, lt)` with main ⇒ the view is a candidate at `T-1` with last `(li, lt)`)" | the view's role moves with raft's role | the view's role is reported lazily, by `syncRole` (`tracer.go` 169: under `roleMu`, read `State()`, report if changed), called by `beforeSend`, `beforeWrite`, `deliverOne`, `Attach`, the FSM's `Apply`; `roleLaw` moves only the mirror `antRoleS`. At `preElectSelf` (the open) the view may still say `follower` (no sync since `setState(Candidate)`), so the invariant is false at the open. Its term and log are the stores' reports, made at the writes | tie a live epoch to raft's role mirror (`antRoleS i Candidate`) and to the reported term and log (to check: the view's `cur` is the stores' at every report); at the send's report get `view.role = candidate` from the `syncRole` its `beforeSend` made: under `roleMu` the syncs report in read order, and a sync that reads after the open reads `Candidate` while `e` is live (a sync-order ghost: the last reported role's read time) | client +0.3-0.5k |
| P5-G3 | (a): "O2/O3 then meet a dead epoch (the client's invariant intact)" | the follower log write's report can tell the epoch is closed | the client's half of `pvSt` is `none` there in every run, but the report law must refute its `some e` case, and the follower log windows (`.fstore`, `.trunc`) lend nothing of `pvSt`; raft does not know `none` there either: `appendEntries` reads the flag by opening `cftCell` directly (`Raft__appendEntries.lean` 757-764, no mirror, any value). And closing at `respLaw(.tn)` is too late for a flag invariant: `timeoutNow` stores the flag before `Respond` (raft.go 2234-2236) | raft keeps `flag = true ⇒ pvSt none` in `cftCell`'s invariant (a raft-internal mirror of the epoch beside the flag's), the epoch closes at **every** `roleLaw` store, `Candidate → Candidate` included (`timeoutNow`'s `setState(Candidate)`, before the flag store; P5c amended, `respLaw(.tn)` then closes nothing), and the follower log windows lend `pvSt i none` (`appendEntries`' no-step-down branch has it from the invariant at its flag read) | raft +0.1-0.2k |

With O5 (relational handler posts, so that `runCandidate`'s tally still holds `pvSt i (some e)` after a `processRPC` with
`F' = F = false` and `st' = Candidate`) and the armed loop, the sizes are: raft P5a-c 0.5-0.8k, G1 0.2-0.3k, G3 0.1-0.2k,
O5 and the armed loop 0.5-0.8k; client P5 0.3-0.5k, G2 0.3-0.5k, `pvRepH` 0.2-0.3k: **2.1-3.4k**, past this helper's stop
line (2.3k). Suggested split: (1) raft only, P5a-c with G3, O5, the armed loop, kits `True`, the antithesis `pvSt := True`
(no client change, builds alone, ~1.1-1.8k); (2) G1 (the wire's epoch) and the client (P5d-e, G2, `pvRepH`, `rxPv`
deleted), ~1-1.6k. `AntOpenAt.rxPv` stays.

**Repair (a) + P5, the raft half built (helper hr, 2026-12-01).** hq's split, part 1, with G1 (raft hook class; kits trivial;
the antithesis keeps `pvSt`, `pvRd := True` and proves `pvOpen` trivially; contracts' Today/With/Why/Risk:
`/shared/tmp/zeldovich-proving-3/h2b/hr/PACKET.md`). As built:
- G1: `NetMsg.pv c T li lt e` (ghost epoch); `rpcP`/`raftSvc` `∃ e`; `isTransport`'s pre-vote `∀ e`, with the premise
  `hk.elect.pvRd c e T li lt` (P5d); `pvP … γp e`, `pgAnn hk i T e j`, `pvTally … e`, `pvQuorum γ hk i T e` (P5e).
- P5a: `ElectHooks.pvSt : SID → Option (Nat × Nat × Nat × Nat) → IProp` (default `True`), `ElectHooks.pvRd` (persistent,
  default `True`); `mainOwnAt`'s slot `mslot hk i st := ∃ b o, tnSt i b ∗ pvSt i o ∗ ⌜st ≠ Candidate → o = none⌝`;
  `mainOwnAtV s st b o` (`mainOwnAtG` at `mslotV`); `NewRaft` takes `pvSt i none`.
- P5b: `pvOpen γ rc i` (the client's open law, `roleLaw`'s third part, so `isRaft` keeps it and `NewRaft` takes it):
  `□ ∀ s o, srvVq rc s -∗ roleW rc Candidate -∗ pvSt i o ={⊤}=∗ ∃ e, srvVq rc s ∗ roleW rc Candidate ∗
  pvSt i (some (e, s.term + 1, |s.log|, lastTerm s.log)) ∗ pvRd i e (s.term + 1) |s.log| (lastTerm s.log)`;
  `preElectSelf` calls it (before its goroutines, with main's view and role quarters) and sends every request at `e`.
- P5c/G3: `tnIn`/`tnOut` (so `setState` and `roleLaw` part 1) also take `∃ o, pvSt i o` and give back `pvSt i none` at
  every store, `Candidate` too: `timeoutNow`'s `setState(Candidate)` closes the epoch before the flag's store;
  `winElect (.term .elect) := ∃ b o, tnSt i b ∗ pvSt i o ∗ electWhy … b o`, `winPost (.term .elect)` `+ pvSt i none`
  (and `setCurrentTerm(.elect)`'s post); `winFlight (.fstore|.trunc) := flight ∗ pvSt i none` (the follower's log write
  lends the closed epoch: `appendEntries` reads the flag with its mirror, `F = true → o = none`, and a follower's is
  `none` by the slot's invariant).
- P5e: `electWhy γ rc i T b o := ⌜pvd⌝ ∨ ⌜b⌝ ∨ ∃ e li lt, ⌜o = some (e, T, li, lt)⌝ ∗ pvQuorum γ rc.hk i T e`.
- O5: `appendEntries` (pre `+ cftH F ∗ ⌜F → o = none⌝`, post `+ cftH F`), `requestVote`, `requestPreVote`,
  `installSnapshot`: pre `mainOwnAtV s st b o`, post `∃ s' st' b' o', mainOwnAtV s' st' b' o' ∗ ⌜(st' = st ∧ b' = b ∧ o' = o)
  ∨ (st' = Follower ∧ o' = none)⌝`; `timeoutNow` post `mainOwnAtV s Candidate true none ∗ cftH true`; `processRPC` pre
  `mainOwnAtV s st b o ∗ cftH F ∗ ⌜F → o = none⌝`, post `mainOwnR F st b o s' st' F'` (kept, armed with the epoch closed,
  or stepped down); `mainOwnP` over `mainOwnAtV` with `F → o = none`; `electSelf` pre `mainOwnAtV s Cand b o ∗ electWhy …
  b o`, post `mainOwnAtV s1 Cand false none`.
- The armed loop: `runCandidate`'s loop keeps `mainOwnAtV s st bv ov ∗ cftH F1` and, in the pre-election phase of epoch
  `e`, `(F1 = false ∧ ov = some (e, s0.term+1, |s0.log|, lastTerm s0.log)) ∨ (F1 = true ∧ bv = true)` (`candPhase`,
  `candRel`): at the pre-vote quorum `electSelf` cites `pvQuorum e` at the live epoch, or (a TimeoutNow inside the round,
  repair (a)) `b = true`. `respLaw(.tn)` unchanged (the epoch is already closed there, G3).

One more row, found while building (not a misfit of the built raft half; for the client half):

| # | step | raft | outcome |
|---|---|---|---|
| P5-G4 | a candidate in a live pre-election epoch at `T-1` receives an InstallSnapshot of `T-1` | `installSnapshot` steps down only on a newer term (raft.go 1866), so it installs (its `.discard` and log windows) with the epoch live: the epoch's `(li, lt)` no longer the log's last entry | **the client's epoch invariant breaks with snapshots on**; at the antithesis `noSnap = true` and raft makes the install's writes only with `noSnap = false` (`latLb_noSnap`), so the client half refutes it there (no raft change needed now; with H4's snapshots the install windows must lend `pvSt i none` after a step down, or `installSnapshot` must close the epoch) |

**The client half checked against the built raft half: two more rows, stopped before building (helper hs, 2026-12-01).**
Before writing the client's epoch authority, the invariant it must keep was traced to what the client can see at each
step: `pvOpen` (raft's main, at `⊤`, given `srvVq rc s`, `roleW rc Candidate`, `pvSt i o`), the send's report (the
sending goroutine, after `beforeSend`'s sync, holding only the persistent `pvRd i e T li lt`), and every place that
changes the view's role, term or log. The view lives in two halves (`antRV`'s, the sink's; `nodeInv`'s, `antInv`'s),
the role reported in four quarters (`antRV`, `antRoleR`, `roleSI`), raft's role in the `state` cell (with the
mirror's other half) and its state `X.s` in the crash invariant: none of them is the epoch invariant's.

| # | the epoch invariant needs | what the client has there | outcome | fix | cost |
|---|---|---|---|---|---|
| P5-G5 | at the open, the role mirror `m` (`roleSI`'s half) is `Candidate`, so that a live epoch's syncs read `Candidate` and the role reported after the send's own sync is `candidate` (G2) | `pvOpen` gets raft's role quarter `roleW rc Candidate` (`rc.dur.role`), not the mirror; mirror and `rc.dur.role` agree only inside the `state` cell's invariant (`stateCell`, `Defs.lean` 555), whose location the client does not know at `pvOpen` (laws are fixed before `NewRaft`; only a sync gets `isRaft`, `syncStep`). The crash state's quarter of `rc.dur.role` gives the role, not the mirror. Before `Attach` no sync has run (`sy = 0`) and raft may already be a candidate (`beforeSend`'s comment) | **the open cannot establish `m = Candidate`**: a sync during the live epoch may (in the proof) read another role, and then neither the token (`PvSendOk` needs `role = candidate`) nor `dead e` (main still holds `pvSt i (some e)`) can be given at the send | (a) raft lends the mirror at the open: `pvOpen` takes and gives back `hk.elect.role i stCandidate` at mask `⊤ \ stateN`, `preElectSelf` opening `stateCell` around the call (raft hook class, kits ignore it; out of this helper's brief); or (b) client only: `roleSI` stores `□ ∃ r nm, stateCell r … i` at the first sync's peek (it has `isRaft`), a sync whose peek finds epoch `e` live and reads a role other than `Candidate` **kills** `e` (`cl := e+1`, with `cur = some e ∧ cl = e+1 ⇒ m ≠ Candidate` kept until `roleLaw` closes it), and `ant_stElect` refutes a killed live epoch by opening the stored cell (`m` = the cell's role = the window's `roleW Candidate`): needs the election window's mask to allow `stateN` and `roleRN` | (a) raft ~0.1k + client; (b) client ~0.3-0.4k on top of the role part below |
| P5-G6 | while `e = (e, T, li, lt)` is live, the view's term is `T - 1` and its last entry `(li, lt)` (or its term is `T` or past it), so the send can show `PvSendOk` | the view's other half is `nodeInv`'s (in `antInv`), not the epoch invariant's; raft's `X.s` is the crash invariant's. At the send the client can compare the view with `X` (`ant_winView`), and at the open `X.s = s` (`srvVq` is a quarter of `rc.dur.sv`), but nothing it owns says `X.s` kept its log between the two: raft's own invariant does (no write while a live epoch's candidate), the client's does not | **the term/log half of the epoch invariant has no home**: a persistent lower bound gives the term (`termLb`: `v.term ≥ T - 1`, S3 above it), not the log at term `T - 1` | the epoch's half beside the view in `nodeInv` (`pvSt i o := ghostVar γpv ½ o`, `nodeInv` the other ½ and `cur = some (e,T,li,lt) ⇒ PvSendOk v T li lt`): `pvOpen` opens `antInv` and checks the view against `s` through the crash state (`ant_winView` with `R := srvVq rc s`, `tp = none`); every report that changes `v.dur` keeps it: the follower log windows and the election lend `pvSt` (`none`, or closed by the election), a step-down term write only raises the term (S3), a vote write changes neither; **the leader's log store** lends no `pvSt` and must be refuted by the role (its deposit pins `r = leader`, against P5-G5's `seen ⇒ r = candidate`, or the cell at `Leader` against `m = Candidate`). `antV_writeV` and the write reports thread the new conjunct | client ~0.4-0.6k |

The role part of G2 itself (hq's "sync-order ghost"), as it fits the code: `roleSI` gains the epoch state `(cur, cl, sn)`
(`cl`: epochs below it dead, `dead i e := cl > e`, persistent lower bound; `sn`: the live epoch's role seen) with
`cur = some (e,…) ⇒ (e = cl ∨ killed) ∧ (sn = e+1 ⇒ r = candidate ∧ m = Candidate ∧ a sync in its window read
Candidate)`; the peek records the live epoch, a close that finds it still live and read `Candidate` sets `sn`, `roleLaw`
and a reopen close it; `beforeSend.spec` takes `syncStep tc Q` and gives `Q` (all four transport proofs), `pvLaw` gains a
sync `□ ∀ e T li lt, pvRd i e T li lt -∗ syncStep tc (seen i e ∨ dead i e)` and its send takes the result. About
14 `roleSI` repacks in `TracerInv.lean` (~0.3-0.5k). With G5(b) and G6, P5d-e (`respTok`, `ant_stElect`'s refutation),
`pvRepH` (~0.2-0.3k) and `RoleD`'s new names (`packD`, `SrvLawsLinked` allocation): **~1.4-2.1k**, against this helper's
1-1.6k and its 2k stop line, and G5(a) is a raft change outside the brief. Nothing built; `AntOpenAt.rxPv` stays.

#### 12.6.2 (helper ht, 2026-12-01): the pre-vote path end to end, every row closed on paper before building

The whole pre-vote path as the deployment runs it (raft `dd4346d`: `runCandidate` 286-357, `preElectSelf` 2073-2147,
`requestPreVote`; the tracer: `beforeSend`/`syncRole`/`RequestPreVote`, `deliverOne`, `reportReply`), with the lead's
decisions (P5-G5 by fix (a), P5-G6 by an epoch half beside the view, P5-G4 refuted by `noSnap = true`). Each row says who
holds which token and the outcome: **A** (the client acts within its invariant), **R** (refuted: `False` from what is held
and lent), **open** (a misfit, with its fix).

**The client's epoch state** (per server `i`; all new, the client's): `c` (ghost variable `γpv i`: the live epoch
`some (e, T, li, lt)` or `none`) in three pieces, main's ½ (`pvSt i o := ghostVar (γpv i) ½ o`, in raft's `mslot`), ¼ in
`roleSI` and ¼ in `nodeInv`; the closed counter `cl` (`monoNat`, in `roleSI`: every epoch below `cl` is closed;
`dead i e := monoNatLb (γcl i) (e + 1)`); the epoch records (a ghost map `e ↦ (T, li, lt)`, persistent elements:
`pvRd i e T li lt`, keys `≤ cl`, `< cl` when `c = none`, `c = some (e, …) → e = cl` and the record); the seen counter `sn`
(`monoNat`, in `roleSI`: `seen i e := monoNatLb (γsn i) (e + 1)`, `sn ≤ cl + 1`). Pure parts: `roleSI`: `c = some (e, …) →
m = Candidate ∧ (sn = e + 1 → r = candidate)` (`m` the mirror, `r` the role reported); `nodeInv`: `EpOk c (V i).dur :=
c = some (e, T, li, lt) → T ≤ dur.term ∨ (T = dur.term + 1 ∧ li = |dur.log| ∧ lt = lastTerm dur.log)` (over `dur`, not
`cur`: a take keeps `dur`, `node_take`; only the made step moves it, `madeOf`; at a send the node is idle, `ann = none`,
so `cur = dur` and `EpOk` is `PvSendOk`'s term/log half).

| # | step (who) | tokens held / lent | outcome |
|---|---|---|---|
| O1 | `preElectSelf` opens the round (main, `runCandidate`, role `Candidate`, `mslot` at `(b, o)`) | raft (a): opens `stateCell` (its value `Candidate`: main's role ½ agrees), lends the mirror `role i Candidate` to `pvOpen` at `⊤ \ stateN` with `srvVq rc s`, `roleW rc Candidate`, `pvSt i o` | **A**: the client opens `roleSI` (`m = Candidate`, the lent mirror agrees), `antInv`'s `nodeInv i` (`(V i).dur` against `s` through the crash state, `ant_winView`'s peek with `srvVq rc s`: `dur.term = s.term`, `dur.log = s.log`), closes `o` if `some e₀` (`cl := e₀ + 1`), opens `e := cl` with its record `(s.term + 1, |s.log|, lastTerm s.log)`, `c := some e`: both relations hold (`EpOk` by the match, the mirror's `Candidate`); gives `pvSt i (some …)` and `pvRd` |
| O2 | the same, `o = none` (first round, after a store, after an election) | as O1 | **A** (nothing to close) |
| O3 | a new round of a re-run `runCandidate` (election timeout, no store between: raft 320-357 returns, `run` calls it again) | `o = some e₀` live | **A**: O1's close kills `e₀`; its pending goroutines' sends are S5/S6 |
| S1 | a goroutine of round `e` (`askPeer`), `tracedTransport.RequestPreVote` → `beforeSend`: `await` (Attach), `syncRole` under `roleMu` | the goroutine: `pvRd i e T li lt` (persistent) and the request; the sync: `roleR`, `isRaft`, at the peek the mirror `role i st` and the cell's role ¼ (`syncStep`) | **A**: the client's sync opens `roleSI`: `c = some e` ⇒ `st = m = Candidate`, the sync reports `candidate` if `lastRole` differs (`roleStep1`), sets `sn := e + 1`, returns `seen i e`; `c ≠ some e` ⇒ `e < cl` (the record: `e ≤ cl`; `c = some e'` ⇒ `e' = cl ≠ e`; `c = none` ⇒ keys `< cl`), returns `dead i e`. New: `beforeSend.spec` takes `syncStep tc Q`, gives `Q` (the four transports), `pvLaw`'s sync part `□ ∀ e T li lt, pvRd i e T li lt -∗ syncStep tc (seen i e ∨ dead i e)` |
| S2 | between the sync and the send's report: other role reports | `roleSI` | **A**: while `c = some e`, a sync reads `m = Candidate` (reports `candidate`); an observer reports its change's target, `m` by `RInv` (`Candidate`); a leader report needs `m = Leader` (R); every store closes `c` first (I1) |
| S3 | `rpc.send prevote` (`pvLaw`'s send, under the sink lock, the node idle at `v = V i`) | `seen i e ∨ dead i e`, `pvRd`, P1/P2 | **A**: `seen` and `c = some e`: `sn = e + 1` ⇒ `r = candidate = v.role` (`roleG`/`roleQ`), `nodeInv`'s `EpOk` ⇒ `PvSendOk v T li lt` ⇒ `ant_pvSendF` mints `tokF (.fact (pvFactOf i T li lt))`; `c ≠ some e` (closed meanwhile) or `dead`: `T ≤ v.dur.term` ⇒ the token by S3 of 12.6.1 (`PvSendOk`'s right disjunct), else `dead i e` (persistent: `cl > e` read now). The wire: `antWaReq (.pv c T li lt e) := isSrv c ∗ ⌜c ≠ j⌝ ∗ (tokF pvFact ∨ dead c e)` |
| S4 | two goroutines of `e` send (S2 of 12.6.1: the fact already in `msgs`) | as S3 | **A** (both mint the same token) |
| S5 | a late send of an abandoned round (12.6.1's S4/S5: stepped down, appended, new round) | the record of `e`, `c ≠ some e` | **A**: `dead i e` (or the token if `T ≤` the term) |
| S6 | a late send after the round's election (`e` closed at T2, the term `T`) | as S5 | **A**: `T ≤ v.dur.term`: the token (12.6.1's S3) |
| W1 | the wire to `j`, `deliverOne`: `syncRole`, no `rpc.recv` for a pre-vote, the flight set (`pvRxLaw`), raft's `requestPreVote` answers | `j`'s `antWa` request annotation; raft's `respFresh (.pv …)` (P3/P4) | **A** |
| W2 | `j`'s reply report (`reportReply` → `pvRepH`, now `ant_pvRep`) | the frozen image (`respFreshImg`: term, `upToDate li lt`), the wire's `isSrv c ∗ c ≠ j ∗ (tok ∨ dead c e)` | **A**: `sim_replyPrevote` (P1 `c ∈ srvs`, a grant's P2-P4), `PvTok` by `tokOk_pv` in the `tok` case (the pre-grant minted), none in the `dead` case (the binding accepts a grant of a non-fact request without one); the response `(⌜rt = T⌝ ∨ tokF term j rt) ∗ respTok (.pv c T li lt e) ok`, `respTok … true := tokF pregrant ∨ dead c e` (`dead` forwarded); a refusal `True` |
| W3 | the answer back, `rpc.return prevote` (`ant_pvReturn`) / `rpc.fail` | the wire's response | **A** (unchanged but `respTok`'s shape; a failure is a refusal, `errNotIn`) |
| W4 | identical requests of two rounds (G1) | the epoch in `NetMsg.pv … e` | **A** |
| T1 | the tally (`pvTally`/`pvQuorum γ hk i T e`), `electSelf` at the quorum, the election's term write (`.term .elect`) | main's `mslot` at `some (e, T, li, lt)` live (the armed loop, `F = false`); the window lends `tnSt i b ∗ pvSt i (some …) ∗ electWhy` | **A** |
| T2 | the election's report (`ant_stElect`, `ant_electQ`) | the lent ½ `some e`, the grants' `tokF pregrant ∨ dead i e` | **R** for `dead`: the lent ½ and `roleSI`'s ¼ give `c = some e`, so `cl = e`, against `dead i e` (`cl ≥ e + 1`); then the close `c := none`, `cl := e + 1`, giving `winPost`'s `pvSt i none`. **Open, P5-G7** (below): the given-back window also needs `winRes`'s `winElect` with its own `pvSt i o'` |
| T3 | a TimeoutNow inside the round (repair (a)) | `timeoutNow`'s `setState(Candidate)` → `roleLaw` (I2) closes `e`; the loop's quorum cites `b = true` | **A** here (the pre-vote route not taken; the transfer's acceptance is §12.3's open `stXfer`) |
| I1 | a role store away from `Candidate` (`roleLaw`: step-down; `Leader` after T2) | `tnIn`'s `∃ o, pvSt i o`, the mirror | **A**: the client closes `c` (opening `roleSI` and `antInv`), moves the mirror; `c = none` after |
| I2 | `Candidate → Candidate` (`timeoutNow`) | as I1 | **A** (as I1, the mirror kept) |
| I3 | a term write's made step (`.term (.set t)` after a step-down: `c = none`; the election, closed at T2) | the made step (`ant_imgLaw`, `madeOf`) | **A**: `EpOk` kept by `t ≥ dur.term` (the image's term grows, `ImgStep`/`GrowsH`; to check at the build) or by the lent token (P5-G8) |
| I4 | a follower's log write (`.fstore`/`.trunc`), its **made step** | the window lends `pvSt i none` (hr's G3) to the report, given back at the report's end; the made step (`ant_imgLaw`) holds `imgPre (.w op)`: the arm, the pending-write record, nothing of `pvSt` | **open, P5-G8**: `EpOk` must survive `dur := cur`, which needs `c = none` *at the made step* |
| I5 | a leader's log write (`.app`/`.cfg`) | `winFlight` lends nothing (raft's `mslot` at `Leader` has `o = none`) | **open, P5-G8** |
| I6 | a vote write | term and log unchanged | **A** |
| I7 | an install (P5-G4) | `noSnap = true`: no install write | **R** |
| I8 | syncs of other goroutines (FSM `Apply`, other senders, `deliverOne`, `Attach`) | as S1 | **A** (`c` live ⇒ they read `Candidate`; they may set `sn`) |
| I9 | an observer's report (a change before the open, its observation pending) | `RInv`: its target is the mirror | **A** (`Candidate` while `c` is live) |
| I10 | `Attach` after the open, or never before the send (G5) | (a) gives the mirror at the open; `beforeSend` awaits `Attach` | **A** |
| I11 | the replier is the sender | P2 (`c ≠ j`) | **R** |

**P5-G7: the election's window gives its lent tokens twice.** `winElect (.term .elect)` lends `tnSt i b ∗ pvSt i o`; the
given-back window `stWinB` is `winRes … ∗ winPost …`, whose `winRes` holds `winElect` again (any `b o`) and whose
`winPost` mints `tnSt i false ∗ pvSt i none`; raft drops the given-back `winElect` (`winRes_back`'s pattern). With
exclusive tokens the client cannot give both (the antithesis's `tnSt`, `pvSt` were `True`, so nobody noticed; any client
with a real `tnSt` would have hit it). Fix (raft hook class, kits unchanged): `stWinB`'s given-back window is `winResB`
(`winRes` without `winElect`), `winRes_back` takes it (it drops `winElect` anyway), `stWinB_stWin` needs no election
(its users are the vote writes and `NewRaft`'s boot rewrite). ~0.1-0.2k.

**P5-G8: the made step does not see the epoch.** `nodeInv`'s view changes its `dur` only at the made step (`ant_imgLaw`,
`Proto/Link.lean`: `madeOf`), at the store's commit, after the report's window was given back; there the client holds
the arm and the pending-write record, not `pvSt`. A log write made with `c = some e` would break `EpOk`, and the client
cannot refute it there. Fix (raft hook class, kits unchanged): raft lends `pvSt i none` at the commit of a log write
(`imgPre (.w op)` gains `pvLend hk i v` — `pvSt i none` for a pending `.fstore`/`.trunc`/`.app`/`.cfg`, `True` else —
and `imgPost` returns it; raft holds it there: the follower's from `winRes_back`'s `winFlight`, the leader's from
`mainOwnAt`'s slot at `Leader`, which `winFlight (.app|.cfg)` then lends as the follower's do). ~0.3-0.5k
(`iface/Img.lean`, `img_open`, the four log commits of `CrashLaws.lean`, `dispatchLogs`, `appendConfigurationEntry`,
`imgLaw_inv`'s trivial law). The client's made step then reads `c = none` (the lent ½ and `nodeInv`'s ¼) and `EpOk`
holds trivially.

With G7 and G8 every row is closed. Sizes: raft (a) ~0.1k, G7 ~0.1-0.2k, G8 ~0.3-0.5k; client: the epoch ghost and its
allocation ~0.15k, `roleSI`'s relations ~0.3-0.5k, `nodeInv`'s `EpOk` with the made step and `pvOpen` ~0.3-0.5k,
`roleLaw`'s and the election's closes ~0.2-0.3k, the sync's `seen`/`dead` with `beforeSend`'s `Q` ~0.2-0.3k, the send and
`pvLaw` ~0.15k, `respTok`, the wire and `ant_pvRep` ~0.2-0.3k: **~2.1-3.1k**, past this helper's 2.5k stop line at its
upper end. Order: the raft half first ((a), G7, G8; the antithesis keeps `pvSt`, `pvRd := True`, builds alone), then the
client half.

##### 12.6.2.A (helper hu, 2026-12-01): rows amended while building the client half, written before building

**P5-G9 (I4, I5 at the image law): `pvLend` is keyed on the pending record, the made step's danger on the write.** The
client's image law (`ant_imgLaw`) is a law over every `(op, v)` raft may pass (`imgPre (.w op)` with the pending record
`v`); `pvLend hk i v` is `pvSt i none` only for `v ∈ {app, cfg, trunc, fstore}`. The view's `dur` moves by the armed write
`w` (`wop w = op`), and nothing the client holds at the made step ties `op` to `v` (the deposit's quarter gives
`v = some p` but not `p`'s kind against `w`). So a `.store`/`.del` with `v` a vote's or term's record breaks `EpOk` and is
not refutable. Fix (raft hook class, kits unchanged, ~30 lines): `pvLend hk i op` keyed on the write: `pvSt i none` for
`op = .store _ _` or `.del _ _`, `True` for `.setU`/`.set`. Raft's four log commits pass it as now (`rfl` on the
concrete `op`), `img_openT`'s three non-log commits and `NewRaftBoot`'s rewrite get `True` by computation; the kits'
`pvLend_triv` is over `op`. Raft holds `pvSt i none` at every `.w (.store|.del)` commit (the four `img_openL` sites are
the only ones).

**Placement (no row changes, recorded for the reader).** The epoch names are `AntNames` fields (`pv`, `pcl`, `prd`,
`psn`, allocated at the draw with the flight names); `nodeInv` holds `epN`: `∃ o, ghostVar (pv i) ¼ o ∗ ⌜EpOk o
v.dur⌝`; `roleSI` takes the `AntNames` and holds `pvPart`: `pv`'s ¼, the closed counter's, records' and seen counter's
authorities with the pure `PvRel` (records `≤ cl`, `< cl` closed; `c = some (e,…)` ⇒ `e = cl`, the record, the mirror
`Candidate`, `sn ≤ e + 1`, and at `sn = e + 1` the role reported `candidate` and a sync in its window read
`Candidate`). The made step reads `pvLend`'s `none` against `epN`'s quarter only (raft's ½ + ¼ agree); closes (role law,
election) and the open update `roleSI`'s and `nodeInv`'s quarters. raft's ½ at `none` reaches `NewRaft`'s caller from the
per-raft-context step (`srvLaws`' continuation gives `rcLaws ∗ pvSt i none`, replacing the `pvSt = True` premise).

**S1 refined (the sync's read).** `ant_syncGen` takes an optional epoch `oe` with its record; at the peek, the mirror read
`st` is `m`, so the peek returns `⌜st = Candidate⌝ ∨ dead i e` (`c` live: `m = Candidate`; else the record's `e < cl`).
At the finish (`hfin`, the window closed: no sync in its window), `dead` is returned as is; else `st = Candidate`, the role
reported `candidate`, and `c = some e` sets `sn := e + 1` (`seen i e`), `c ≠ some e` gives `dead i e` (`e ≤ cl`, `≠ cl`
or closed). `beforeSend.spec` takes `syncStep tc Q` and gives `Q` (dn = true: `await` gives `attDone`); `pvLaw` becomes
`∃ PQ, (□ ∀ e T li lt, pvRd tc.i e T li lt -∗ syncStep tc (PQ e)) ∗ send with PQ e ∗ return ∗ fail` (persistent: no new
parameter), the deployment's `PQ e := seen i e ∨ dead i e`; `tracedTransport.RequestPreVote.spec` takes raft's
`pvRd c e T li lt` (`isTransport`'s premise, dropped until now).

**T2 refined.** `ant_electQ`'s grants give `tokF pregrant ∨ dead i e` each; the window's `winElect` (taken apart from
`winRes` instead of dropped, `winRes_splitElect`) lends `pvSt i (some (e,…))` with `electWhy`'s `e`, `roleSI`'s ¼ gives
`cl = e`, so each `dead i e` is refuted (`monoNatLb (e+1)` against the authority at `e`) before the close `c := none`,
`cl := e + 1`, which makes `winPost`'s `pvSt i none`. The `pvd` disjunct closes whatever `c` is (nothing refuted).

### 12.8 (helper hw, 2026-12-01): the tracer fixes S and S2 (b2) in Lean, `rxTn`, the client's TimeoutNow token, the transfer's election

Written before building. The Go of S and S2 (b2) is helper hv's (§12.5 (b2), §12.0.S; `syncRole`: `roleMu.Lock`,
`role := roleName(r.State())`, `t.flushReply()`, report if changed, unlock; `deliverOne` emits no TimeoutNow receive;
`reportReply`'s TimeoutNow case emits `rpc.recv timeoutnow` then `rpc.reply timeoutnow`, both under `replyMu`). Legend:
**A** the client acts within its invariant, **R** refuted, **L** the lender lacks what it must lend (cannot happen),
**open** a misfit with its fix. "raft" = `mainOwnAt`/the windows; "cell" = raft's `stateCell` (value, mirror ½, role ¼,
`cellObs`); `r` the role reported, `m` the mirror, `p` the pending observation, `pk` a sync in its window (`roleSI`).

**Finding first: a raft fact is missing at the TimeoutNow's answer (X3, raft hook class; nothing built of it).**
Both `rxTn` and the client's `tnSt` need, at `respLaw(.tn)`, that raft is a candidate, settled: `m = Candidate` and
`p = none`. `respLaw` gives the parked role quarter at some `st` (X2), and nothing else of the role: `st` is universally
quantified (`core.respLaw`), and the client can neither see the cell (no `isRaft` in the law) nor refute an observation
in progress from its quarter (parked ¼ + cell ¼ + `cellObs`'s ¼ = 1: main's own ¼ is the invisible one). Without it the
obligations are false of a raft the interface allows: answered at `Follower`, raft can later make the client's view hold
`r = follower` at the reply (`TnRoleH` false) or a `candidate` report with `xfer = false` while `tnSt` is `true` (the
transfer election rejected). Go never does either (`timeoutNow`: `setState(Candidate)` returns with its observer run,
then `Respond`). **X3**: at a TimeoutNow raft's answer lends the client its mirror at `Candidate` and the settled cell's
`ready`, returned with the token:

| | Today | With | Why | Risk |
|---|---|---|---|---|
| **X3** the TimeoutNow's answer is lent the mirror and `ready` | `tnArg hk i (.tn c) b := tnSt i b` (`core/Defs.lean`); `respLaw` at `⊤ \ durN` | `tnArg hk i (.tn c) b := tnSt i b ∗ hk.elect.role i stCandidate ∗ hk.elect.ready i`, returned as `tnSt i true ∗ role i stCandidate ∗ ready i`; `respLaw` at `(⊤ \ durN) \ stateN`; `Raft__timeoutNow`'s `respFire` opens the `state` cell around the law (main holds its role ½ at `stCandidate`: the cell's ¼ agrees, `cellObs` is settled since main's ½ is whole), as `preElectSelf` does for `pvOpen` (§12.6.2 O1, fix (a)) | `rxTn` (row T3 below) and `tnSt`'s grant (row K1) need `m = Candidate ∧ p = none` at the answer | low: one call site (`timeoutNow`); `respFire`/`respFire_any` gain the mask; the other handlers pass `tnArg_other`; kits: `role`, `ready` are `True` (`tnArg_true`); ~0.1-0.2k raft |

#### 12.8.a S on the Lean side: the sync's flush

`syncStep tc Q` gains the flush between the read and the report (the peek's continuation):
```
syncStep tc Q := ∀ old, roleR old -∗ (∃ r nm, isRaft …) -∗ obsRegW -∗ ∀ st,
  role i st ∗ roleW-cell st ={⊤ \ stateN}=∗ role i st ∗ roleW-cell st ∗
    ∃ P', flushArg tc P' ∗ (P' -∗ roleStep1 tc old (roleNameV st) Q)
```
`syncRole`'s proof: after `State()`, `flushReply` at `dl = false` (`isTracer`'s `replyMu`; `roleMu` → `replyMu`, never the
reverse: `flushReply`/`reportReply`/`commitIndex` take no `roleMu`), then the compare and emit as now. `syncArg`,
`syncArgPre`, `syncLaw` keep their shapes, so **no caller's spec moves**: `beforeSend`, `tracedFSM.Apply`, `Attach`,
`deliverOne`, `beforeWrite` pass the step they are given. The client's prover (`ant_syncGenE`) chooses `P'` per caller:

| # | caller (goroutine; what it holds) | the sync's flush (`P'`) | outcome |
|---|---|---|---|
| S-1 | `beforeSend` → `syncRole` (a sender; `attDone` from `await`) | `P' := TnFl i st` (12.8.c), from `flushArg`'s cases | A |
| S-2 | `tracedFSM.Apply` → `syncRole` (FSM goroutine; `syncLaw`) | as S-1 (`syncLaw := □ syncStep tc True` keeps its shape; the client's `ant_syncLaw` gives the flush) | A |
| S-3 | `Attach` → `syncRole` (run goroutine, after `close(attached)`; the deliverer may already deliver) | as S-1: a reply answered meanwhile is reported by this flush | A |
| S-4 | `deliverOne` → `syncRole` (the deliverer, `dlTok` at `true`: the idle cell taken; before the set) | the flush runs at `dl = false` on `isTracer`'s lock and finds the idle cell (`nullCell_step`: lent `(b = true ∨ flightR null)` and `cellR none`, given back) | A |
| S-5 | `beforeWrite` → `flushReply(P')` (the writer's, `ant_flushSlot`) then `syncRole` | the sync's own flush: `P' := TnFl i st`; the writer's deposit is in the slot, so no answer is given before the write's report (C4: `respLaw` is refuted by a deposit) and the sent one was taken by the writer's flush | A |
| S-6 | `observe` (main, in `setState`) | unchanged: `flushReply` then `reportRole` (no read) | A |
| S-7 | a sync's flush finds a sent answer | `flushSent`'s right disjunct: the producer's token taken, the reply obligation run inside the flush (the TimeoutNow's: receive and reply, 12.8.b), `P'` once `cellR none` is back | A |
| S-8 | two syncs | serialised by `roleMu`; a flush by `replyMu` | A |

#### 12.8.b S2 (b2) on the Lean side: the receive with its reply

- `tnRxLaw` loses its report, as `rvRxLaw`: `□ ∀ rq c0 γc γo, flightR null -∗ tnReq rq c0 -∗ (wa i).req (.tn c0) ={⊤}=∗
  rxSet tc (.tn c0) γc ∗ tnReplyObl tc wa c0 γc γo`; the wire's annotation (`tokF (.fact (tnFact c0 i)) ∗ ⌜c0 ≠ i⌝`) goes
  to the obligation (the client keeps the persistent token in the obligation's closure: `ant_tnRxLaw` builds it).
- `tnReplyObl` reports two events, nested: `done -∗ cellR (some γi) -∗ chanUsed γi -∗ ∀ r, emitStep (evRecvV
  "timeoutnow" (nameV c0) {}) r (fun r' => sc.R r' ∗ emitStep (evReplyTNV (nameV c0)) r' (fun r'' => sc.R r'' ∗ resp ∗
  flightR null ∗ cellR none))`; `replyStep`'s TimeoutNow disjunct the same; `reportReply`'s proof emits twice under
  `replyMu`. `deliverOne`'s TimeoutNow branch emits nothing (as the vote's).
- The client: the first report `accOk_recvTimeoutNow` (`tnIn := true`, the wire's token), the second
  `accOk_replyTimeoutNow` (`xfer := xfer || tnIn`, `tnIn := false`, premise `tnIn → role = candidate`: `TnRoleH`, 12.8.c).

| # | interleaving | reports (in order) | outcome |
|---|---|---|---|
| B-1 | between the two `Emit`s another goroutine reports | only a role report can (a sync past its flush: under `roleMu`, not `replyMu`); its read is `Candidate` (12.8.c, T-4), so it is `candidate`, no change (no event) or, if `r` were not `candidate`, refuted by `TnR` | A (§12.5 B8) |
| B-2 | the receive reported, the reply not yet (same flusher) | the open entry stays answered: `TnR` keeps `r = candidate` | A |
| B-3 | an error answer to a TimeoutNow | raft never answers one so (`rpcRespOkP`) | R |
| B-4 | `rxSet` of a TimeoutNow, no receive reported | the view's `tnIn` stays `false` until the obligation's first report | A |
| B-5 | the append's receive | unchanged (§12.5 B12) | A |

#### 12.8.c `rxTn` (`TnRoleH`): no role change between the answer and its report

**The ghost** (new, the client's; per server `i`): `tnA i : Option Bool` (none: no answered TimeoutNow open; `some
false`: answered, not sent; `some true`: sent, not reported), ½ in the slot (`srvSlot`: `tnA = some b` iff the open entry
is a `.tn` at `ans` (`b = false`) or `sent` (`b = true`)), ¼ in `roleSI`, ¼ in `nodeInv` (12.8.d). **`TnR`** (in
`roleSI`'s pure part): `tnA ≠ none → r = candidate`, and `tnA = some false → roleW rc stCandidate` held by `roleSI` (the
parked quarter, deposited by `respLaw(.tn)` and taken back by its send wand) and `∀ st f q, pk = some (st, f, q) → st =
stCandidate`. **`TnFl i st`** (the sync's `P'`): `⌜st = stCandidate⌝ ∨ tnFlushed i` where `tnFlushed i` is a fragment
saying no TimeoutNow answer was open after this sync's flush (an `snA i` counter of answers, `monoNat`: the sync records
the count it flushed at; `respLaw(.tn)` bumps it, refuted while a window read a non-candidate).

| # | step (who) | tokens held / lent | outcome |
|---|---|---|---|
| T-1 | `respLaw(.tn)` (main, `Respond` in `timeoutNow`) | X3: mirror at `Candidate`, `ready`; X2: role ¼ at `st` parked; `tnSt i b` | **A** (with X3): `m = Candidate` (mirror ½ vs `roleSI`'s), `p = none` (`ready` vs `roleSI`'s `pndN` ½), so `REq`: `r = candidate`; every `pk = some (st', …)`: `PWin` with `p = none` gives `st' = m = Candidate`; `tnA := some false`, the parked ¼ into `roleSI` (agrees with the cell: `st = Candidate`) |
| T-1' | T-1 without X3 | — | **open**: nothing says raft is a candidate (finding above) |
| T-2 | the answer's send (`respLaw`'s wand, `spscProducer γc [r]`) | the parked ¼ out of `roleSI`, back to raft | **A**: `tnA := some true` (½ slot, ¼ `roleSI`, ¼ `nodeInv`) |
| T-3 | the reply's report (any flusher: the deliverer's poll, the observer, `beforeWrite`, a sync's flush) | `antDone (.tn c0)`, `cellH`, view, `roleG` | **A**: `tnA ≠ none` so `TnR`: `r = candidate = v.role`: `TnRoleH` (`tnIn → role = candidate`); the entry's end (`ant_endRep`) sets `tnA := none` |
| T-4 | a sync's peek while `tnA = some false` | the cell's ¼ at `st` | **A**: agrees with the parked ¼ in `roleSI`: `st = Candidate`, so `pk`'s read is `Candidate` (keeps `TnR`) |
| T-5 | a sync's peek while `tnA = some true` (raft may have changed its role since the send) | — | **A**: any `st`; the window is opened after the answer: its flush (T-6) finds the answer sent or reported |
| T-6 | the sync's flush (`TnFl`): idle cell or a pending entry | `tnA = none` | **A**: `tnFlushed` at the current count |
| T-6' | the flush at an `ans` TimeoutNow entry | `tnA = some false` | **A**: `TnR` gives the window's `st = Candidate`: `P'`'s left disjunct |
| T-6'' | the flush at a `sent` entry | `tnA = some true` | **A** (S-7): the flush reports it (T-3), `tnA := none`, then `tnFlushed` |
| T-7 | the sync's report of `st ≠ Candidate` (`roleStep1`'s change branch, `roleSI_setSync`) | `TnFl`'s `tnFlushed`: no answer since the flush (an answer since needs T-1, which reads this window's `st = Candidate`: refuted) | **A**: `tnA = none`, `r := roleName st` keeps `TnR` |
| T-7' | the same without S (no flush: §12.0 S) | — | **not closable**: `tnA = some true` and `r := follower` breaks `TnR` (B7) |
| T-8 | the observer's report of `st` (`roleSI_setR`) | in `setState(st)` after its `flushReply` (with `P' := tnFlushed`) | **A**: as T-7 (the observer's flush is the first after the store; the observer's own `P'` from `flushArg`) |
| T-9 | `roleLaw` at a store (`m := st`) while `tnA = some false` | raft lacks its role ½ (¼ parked) | **L** |
| T-10 | `roleLaw` while `tnA = some true` (B5: a step-down after the send) | `m := Follower`, `p := some (Candidate, Follower, 1)` | **A**: `r` unchanged (`candidate`); the observer flushes first (T-8) |
| T-11 | a leader report (`ant_leadSync`, `ant_leadObs`) while `tnA ≠ none` | reads/observes `Leader` | **A**: as T-7/T-8 (a sync's read of `Leader` with `tnA = some false` is refuted by T-4) |
| T-12 | a second TimeoutNow while the first is open | one open entry (`SlotOk.opn`) | **R** |
| T-13 | the first sync ever (`sy = 0 → 1`) with a TimeoutNow open | the deliverer's own sync precedes every `rxSet` (S-4) | **R** (no `rxSet` before a sync) |

T-1 reads `REq` inside a sync's window, which `RInv` asserts only at `pk = none` (the first sync's window may read a
role never reported). Strengthen `RInv`: `REq r m p` whenever a sync has **reported** (a second flag, set at the first
sync's report; every later window keeps `REq`: its read is `m`, or `m`'s predecessor with the observer pending, `PWin`,
and its report sets `r` to it). T-13 puts every `respLaw(.tn)` after that report.

#### 12.8.d The client's TimeoutNow token and the transfer's election

`AntNames.xf : SID → GName`; `tnSt i b := ghostVar (γ.xf i) ½ b` (raft's half: `mslot`); ¼ in `roleSI`, ¼ in `nodeInv`.
Relations: `roleSI`: `xf = true → m = Candidate ∧ ∀ st f q, pk = some (st, f, q) → st = stCandidate` (**XR**);
`nodeInv` (`xfN`, beside `epN`): `xf = true → v.xfer = true ∨ tnA ≠ none` (**XV**). The allocation as `pv` (hu): at
the draw, `false`; raft's ½ reaches `NewRaft`'s caller from the per-raft-context step (`srvLaws`' continuation gives
`rcLaws ∗ pvSt i none ∗ tnSt i false`); `ElAt.tn` becomes `tnSt i b = ghostVar (γ.xf i) ½ b`; `rcLaws`' `⌜tnSt = True⌝`
goes.

| # | step | token / relation | outcome |
|---|---|---|---|
| K1 | `respLaw(.tn)` (X3) | raft's `tnSt i b` lent; `m = Candidate`, `p = none`, every `pk`'s read `Candidate` (T-1) | **A**: `xf := true` (all three pieces); XR by T-1, XV by `tnA := some false` |
| K1' | K1 without X3 | — | **open** (XR unprovable) |
| K2 | the reply's report (T-3) | `tnIn = true` (the receive just before, b2) | **A**: `xfer := true`, `tnA := none`: XV by `xfer` |
| K3 | `roleLaw` at `st ≠ Candidate` (`tnIn`/`tnOut`) | raft's `tnSt i b` lent, back at `false` | **A**: `xf := false` (XR, XV vacuous) |
| K4 | `roleLaw` at `Candidate` (`timeoutNow`'s, a new round's) | no token | **A**: XR: `m` stays `Candidate` |
| K5 | a sync's peek with `xf = true` | the read is `m` (`PWin`: a change pending away from `m` needs a store, K3) | **A**: XR's `pk` read `Candidate` |
| K6 | a `follower`/`leader` report (sync or observer) with `xf = true` | a sync reads `Candidate` (XR); an observer reports a store's target (K3 set `xf := false`) | **R** for the sync; **A** for the observer (`xf = false`) |
| K7 | a `candidate` report (`roleV`: `xfer := xfer \|\| tnIn`) | — | **A**: `xfer` only grows |
| K8 | an adopt (`.term (.set t)`, the window's role `Follower`, `xfer := false`) | the writer's sync read `Follower` (its deposit) | **R** with `xf = true` (XR); **A** with `false` |
| K9 | the transfer's election write (`.term .elect`, the window lends `tnSt i true`, `electWhy`'s `b = true`) | the window's quarters; the deposit; `antInv` | **A** (`ant_stXfer`): XV: `v.xfer = true ∨ tnA ≠ none`; `tnA = some false` refuted (the parked `pw½` at `none` against the window's `pwQ` at `some`), `tnA = some true` refuted (the writer's flush reported a sent answer, S-5, and none is given while the deposit is in, C4); so `xfer = true`: `accOk_stableSetElectT`'s second disjunct (`Q = []`) |
| K10 | the election's report closes it (`winPost`: `tnSt i false`) | the window's token | **A**: `xf := false` (`xfer := false` by the step) |
| K11 | an election citing `b = true` after K3/K10 | `xf = false` | **R** (raft lends `tnSt i true`, the client's ¼ at `false`) |
| K12 | a TimeoutNow inside a pre-vote round (repair (a), §12.6.2 T3) | `timeoutNow`'s `roleLaw(Candidate → Candidate)` closes the epoch `e` (I2) and keeps `xf`; K1 at the answer | **A**: the round's grants then cite a closed `e` (`dead i e`); the loop's election cites `b = true` (T2's `pvSt` is `none`): K9 |
| K13 | the round with the TimeoutNow times out (the `defer` clears the flag, X-10) | `tnSt` stays `true` in `mslot` (design G) | **A**: the next round's election cites the quorum or `b = true`; both accepted (`xfer` true in the view, B4) |
| K14 | a pre-vote round opened while `xf = true` (`pvOpen`, the mirror at `Candidate`) | XR holds (`m = Candidate`) | **A** |
| K15 | S's race (B7) with the fix | the sync's read `Follower` after K3 (`xf = false`); its flush reports receive and reply (T-6''), then `follower` | **A** |
| K16 | S2's run (B3): the TimeoutNow taken as leader | `roleLaw(Leader → Candidate)` (K4); K1; the reply at the election's flush (K2) | **A** |

**`ant_stXfer`'s acceptance does not wait for the token** (built now): the third justification of `ant_stElect`
(`electWhy`'s `b = true`) is proved from one hypothesis, `XferH` (at the election's report, the window lending `tnSt i
true`, the view's `xfer`), which K9 discharges once the token exists; `stWinRest` and `AntOpenAt.stWrite` go, and
`AntOpenAt.xfer : antLawCtx … ⊢ XferH …` replaces the latter.

**What is buildable now, what waits.** Now (no Go, no raft): `XferH`, `ant_stElect`'s `b = true` case, `ant_stWriteLaw` at
the whole `stWin` (`stWinRest`, `ant_stRest` deleted), `AntOpenAt.stWrite` → `.xfer`. After X3 (the lead's go; raft hook
class): the `tnA`/`xf` ghosts and `TnR`/XR/XV, `ant_respLaw`'s `.tn` case, the allocation, `ElAt.tn`, K1-K16, then
`XferH` (deleting `AntOpenAt.xfer`). After hv (the retranslation): `syncStep`'s flush (12.8.a: `syncRole`'s proof, the
client's `ant_syncGenE`), `tnRxLaw`/`tnReplyObl`/`replyStep` (12.8.b: `deliverOne`'s, `reportReply`'s proofs), `TnFl`,
`TnRoleH` (T-1..T-13, deleting `AntOpenAt.rxTn`). Sizes: X3 raft 0.1-0.2k; client after X3 0.5-0.8k; after hv 0.4-0.7k.

**Built (helper hy, 2026-12-01).** 12.8.a as above, the client choosing `P' := True` (no `TnFl` yet: it needs `tnA`);
12.8.b as above, `tnRepH` given the wire's fact for the receive's report. 12.8.c not built (waits on X3 in `ant_respLaw`).

#### 12.8.e (helper hx, 2026-12-01): X3 built; rows K1, K2, XV amended before building the token

**X3 built as tabled** (raft hook class): `tnArg … (.tn c) b := tnSt i b ∗ ▷ role i stCandidate ∗ ▷ ready i` (the `▷`s
as the `state` cell's invariant holds them; the client's are timeless), `respLaw` at `(⊤ \ durN) \ stateN`;
`respFire_tn_pw` (replacing `respFire_any`/`respFire_any_pw`, whose only caller was `timeoutNow`) opens `srvDurInv`, then
the `state` cell, and reads it settled at `Candidate` by `durCore_cellObs` (main's ½ of the role, the cell's ¼ and the
crash state's `tvOwn` ¼ exclude `cellObs`'s in-progress ¼: main's ½ alone does not, ½ + ¼ + ¼ = 1); `respFire` lifts the
law by `fupd_mask_mono`. Kits: `respLaw_trivial` by `tnArg_true` (now also over `role`, `ready` = `True`).

| # | row as written | what does not hold | amended |
|---|---|---|---|
| K1/T-1 | `respLaw(.tn)` sets `xf := true` "(all three pieces)", T-1 parks the role ¼ "into `roleSI`" | `respLaw` is a pure premise of `NewRaft` (`⌜respLaw γ rc i⌝`): its hypotheses are raft's (`tie`, `flight`, `chan`, …); `inv roleRN (roleSI …)` is allocated per raft context after the hooks are fixed, and no hypothesis carries it, so the law cannot open `roleSI` (nor update its ¼, nor read `pk` for XR) | client-side, no raft change: the deployment's **`tie` hook carries the role invariant**, `tie i g := tieF γ i g ∗ ∃ rc', inv roleRN (roleSI … rc' i)` (the per-context step has both when it persists the tie). The `rc'` is any: XR reads only `mirN`, `pndN`, the sync record (no `rc`). T-1's parked `roleW rc st` would need `rc' = rc`: not needed for XR; for TnR (12.8.c) the parked quarter can stay in the slot (`parked`), `TnR` reading the cell's value through `tnA` instead |
| K2 | the reply's report sets `xfer` from `tnIn = true` "(the receive just before, b2)" | after b2 (hy's `ant_tnRep`), the reply's acceptance is given an arbitrary view `v` (another report may run between the two `Emit`s, B-1); `tnIn` (or `xfer`) at the reply is the content of 12.8.c's `TnR` (no role report changes the view between the two), not of b2 alone | K2 rests on 12.8.c (or on `TnRoleH` strengthened to `tnIn = true ∨ xfer = true` at the reply, which 12.8.c's proof gives with the same rows T-3, B-1) |
| XV | `nodeInv`: `xf = true → v.xfer = true ∨ tnA ≠ none` | every report that clears `xfer` (follower and leader role reports, the adopt, the election write) must re-establish `nodeInv` with XV, and so must the generic report steps (`antV_report*`, `antV_apply`, ~34 acceptances), which do not know `xf`: XV in `nodeInv` reaches every report path | XV's placement re-examined before building: the clearing reports all open `roleSI` already (syncs, observers, the store windows); XV belongs where `xf` and the view meet at those reports (to design: a mirror of `xfer` kept by the role/stores paths, or XV checked in the generic register step from the `AccOk` of the event) |

**Built now (hx)**: X3; the token `xf` (`AntNames.xf`, raft's ½ `xfStA`, `roleSI`'s ½ in `pvPart` with **XR**), K1 (via
the `tie` hook), K3/K4 (the role law), K10/K11 (the election's close), K12-K14 (unchanged rows: the epoch and `xf` move
independently). **Not built**: XV, K2, K9 (`XferH` stays open as `AntOpenAt.xfer`), 12.8.c. Until XV, `roleSI` holds `xf`'s
other half (not a quarter).

#### 12.8.f (helper hz, 2026-12-01): XV placed (a mirror of the view's `xfer`/`tnIn`), two rows of 12.8.c do not hold (G1, G2), amended before building

**XV's placement (decision).** Of hx's two options, the mirror: `xvH γ i (v.xfer, v.tnIn)` (`AntNames.xm`, a
`ghostVar (Bool × Bool)`), ½ in the report state `antRV` beside the flight pin `vfH` (the same precedent: he's/hi's
`vfH ac.γ i v.flight`, kept by the generic steps through `hfl`), ½ in `roleSI`'s `pvPart` beside `xf`. The generic report
steps (`antV_reportL`, `antV_report`, `antV_reportKeep(L)`, `antV_reportLF`, `antV_writeV`, apply, boot) gain one argument
`hxt : ∀ v, (f v).xfer = v.xfer ∧ (f v).tnIn = v.tnIn` (default `by intro v; exact ⟨rfl, rfl⟩`, as `hfl`/`hap`) and keep the
mirror; the sites whose `f` moves either field (the role reports `roleV`, the leader reports, the TimeoutNow receive and
reply, the adopt and the election's term writes) get the mirror lent (a `…X` variant of the step, the mirror in and out of
the acceptance), and update both halves with `roleSI` open. The other option (an `xfer`-preservation premise threaded
through every report into `nodeInv`) puts the obligation at the collector's take, where neither `xf` nor the clearing
report's reason is visible: rejected. Size: the mirror's threading ~0.3k (14 sites building `antRV`), the sites moving it
~0.3k.

**The relations in `roleSI`** (over `x` = `xf`, `(xm, tm)` the mirror, `a` the answered TimeoutNow `tnA` (12.8.c, slot-tied,
below), `tr` "its receive reported", a bit of `roleSI`'s, `r`, `m`, `pk`):
- **XQ** (new, part of XR): `x = true → r = candidate` (with XR: a sync reading, or an observer reporting, a role other
  than `Candidate` has `x = false`, so every report clearing `xfer` but the election's has `x = false`).
- **XV**: `x = true → xm = true ∨ tm = true ∨ (a ≠ none ∧ tr = false)`.
- **TI**: `tm = true → tr = true`; `tr = true → a ≠ none`.

| # | step | mirror / relation | outcome |
|---|---|---|---|
| M-1 | a generic report (`f` keeps `xfer`, `tnIn`: `hxt` by `rfl`) | mirror kept by the step | A |
| M-2 | K1: `respLaw(.tn)` | `a := some false`, `x := true` (XV by the third disjunct; XQ: `r = candidate`, row T-1, needs G2) | A (with G2) |
| M-3 | the TimeoutNow's receive (`ant_tnRep`'s first report: `tnIn := true`) | `tr := true`, `tm := true` (`a = some true`: the slot, 12.8.c) | A: XV by `tm`, TI |
| M-4 | a candidate role report (`roleV _ candidate`: `xfer := xfer ‖ tnIn`, `tnIn := false`) | `xm := xm ‖ tm`, `tm := false` | A: XV (`xm ∨ tm` kept), TI |
| M-5 (K2) | the reply's report (`xfer := xfer ‖ tnIn`, `tnIn := false`) | as M-4 | A (no `TnRoleH` strengthening needed: XV carries `xm ∨ tm` from M-3) |
| M-6 | the TimeoutNow flight's end (`ant_endRep` at the `.tn` entry) | `a := none`, `tr := false`: XV from `xm ∨ tm` (since `tr = true`), `tm = false` (M-5) so `xm` | A |
| M-7 | a follower/leader report (sync or observer), an adopt | `xm := false`: `x = false` by XQ (`r` becomes `follower`/`leader`; the adopt's deposit is at `pin = Follower`, `r = roleName pin`) | A |
| M-8 (K9) | the transfer's election (`XferH`: the window lends `tnSt i true`) | `a = none`: the writer's deposit receipt (`armR`, lent to the acceptance) and `SlotOk.frz` (an open answered entry excludes every deposit) give `taOf E o = none`; TI: `tm = false`; XV: `xm = true`, the mirror gives `v.xfer = true`; then K10 `x := false`, `xm := false` | A |
| M-9 | K3 (`roleLaw`, `x := false`) | XV, XQ vacuous | A |

**12.8.c amended: the answered TimeoutNow `tnA` is tied to the slot, not deposited.** `a := tnA i : Option Bool`, ½ in
`slotX` at `taOf E o` (the open entry: a `.tn` at `.ans` → `some false`, at `.sent` → `some true`, else `none`), ½ in
`roleSI`. Every slot step but three keeps `taOf` (a lemma per step kind, as `openMsg_insert_same`); the three are K1
(`respLaw`, `roleSI` through `tieX`), the send (`respLaw`'s wand, same), and the `.tn` flight's end (`ant_tnRep`, `roleSI`
from the law context). T-3 reads `a = some true` at the reply from `cellH (some γi)`, `antDone (.tn c0) γi` and the slot.

**G1 (row T-4/T-9 does not hold as written).** T-4 needs every window opened while `a = some false` to read `Candidate`.
The design reads it from the parked role ¼ (X2), which `respLaw` holds as `ghostVar rc.dur.role ¼ st` of *its* `rc`, while
the sync's peek holds the cell's ¼ of `tc.rc.dur.role` and the role invariant `tieX` gives is of some `rc'`: `respLaw` is a
pure premise proved for every `rc` with the deployment's hooks, and nothing it is lent names `rc.dur.role` against the
per-server tie (only `rc.dur.pw` is tied, `tieF`): the two quarters cannot be compared (two `RCtx` may share `dur.pw` and
differ in `dur.role`). The other reading, the mirror `m` (γd-named, rc-free), holds only if `roleLaw` is refuted while
`a = some false` (T-9 "L"): it is not, the client holds nothing `roleLaw` lends (`role`, `ready` go back to the `state`
cell at the law's end; raft's `tnSt` half is returned at once by X3). **Fix G1 (raft hook class, kits trivial): raft's
TimeoutNow token is returned at the send, not at the answer** — `respLaw`'s post keeps `▷ role i stCandidate ∗ ▷ ready i`
(the cell's) and moves `tnSt i true` into the send wand (`tnRet hk i m`: `tnSt i true` at `.tn`, `True` else); raft's
`timeoutNow` needs the token only after `Respond` (`mainOwnAt`'s slot, after `respSent_pw`). The client keeps raft's half
in `roleSI` while `a = some false` (`TnR`: `a = some false → xfStA γ i true` held), so `roleLaw` at a non-candidate store
lends a third half of `xf`: **T-9 becomes R**; `roleLaw` at `Candidate` keeps `m = Candidate`; so `a = some false → m =
Candidate`, and a peek then reads `m` (T-4 **A**). ~0.1k raft (`core/Defs.lean` `respLaw`, `respLaw_trivial`,
`core/CrashLaws.lean` `respFire_tn_pw`, `respSent_pw`, `Raft__timeoutNow`), client `ant_respLaw`.

**G2 (row T-1, with T-13, does not hold as written).** T-1 needs `r = candidate` at the answer (TnR, and XQ for M-2).
`REq` holds only at `pk = none`; inside the first sync window ever (`sy = 0` at its peek) the role reported may be the
initial `follower` while the mirror is `Candidate` (raft became a candidate before the tracer attached: no observer then,
the change at `k = 0`, `ready` back at once), and `respLaw` cannot refute an answer in that window: T-13's "no `rxSet` before
a sync" is true of the Go (`deliver` awaits `Attach`, `deliverOne` syncs before the set), but no ghost carries it — the
deliverer's sync is `syncLaw`'s, at `Q := True`. **Fix G2 (tracer proofs, client)**: (i) `RInv` gains `2 ≤ sy → REq r m p`
(every transition keeps it: `rinv_law` at `k = 1`, `rinv_back` at `k ≠ 1`, the observer's report, the sync's report as
`rinv_setSync`), and a sync window's close sets `sy := max sy 2`; (ii) the receive path's sync is the client's: `rxLaws`
holds `∃ Q, □ syncStep tc Q ∗ tnRxLawQ tc wa Q` (Q persistent), `deliverOne` syncs with it and passes `Q` to the TimeoutNow's
set step; the client's `Q := monoNatLbOwn (synN γd) 2`, carried by the TimeoutNow's `chan` hook (`antChan` at `.tn`) to
`respLaw`, where `REq` gives `r = roleName m = candidate`. ~0.2-0.3k (tracer `RxDefs`, `deliverOne`; client
`ant_syncGenE`'s close, `ant_rxLaws`, `antChan`).

| # | row (12.8.c) | amended |
|---|---|---|
| T-1 | `REq` at the answer | with G2: `sy ≥ 2` from the `chan` hook; **A** |
| T-4 | a peek while `a = some false` reads `Candidate` | with G1: through the mirror (`a = some false → m = Candidate`); **A** |
| T-6' | the flush at an `ans` TimeoutNow entry | `P' := ⌜st = Candidate⌝` from T-4 (the window read `m`) or T-1 (opened before); **A** |
| T-7 | a sync's report of `st ≠ Candidate` | `TnFl i st := ⌜st = Candidate⌝ ∨ flTok γ i`: the flush at `a = none` (or after reporting a sent answer) sets `roleSI`'s bit `fl := true` and gives its half; `fl = true → a = none ∨ pk reads Candidate` (an answer in the window needs T-1's read); the report reclaims it; **A** |
| T-8 | an observer's report of `st ≠ Candidate` | `a = some false` refuted (`m = Candidate` vs the observer's `m = st`); `a = some true`: the observer's flush (after the store) reports and ends the flight, and no answer follows while the observation is pending (X3's `ready`): `P' := ⌜a = none⌝` kept by `p ≠ none`; **A** |
| T-9 | `roleLaw` at a non-candidate store while `a = some false` | **R** with G1 (was L) |

**Sizes (whole)**: G1 0.1k, G2 0.25k, `tnA` + slot tie 0.3k, `roleSI` relations (TnR, XQ, XV, TI, `fl`) through its ~20
lemmas 0.4k, `TnFl` and the observer's flush 0.3k, the mirror 0.6k, `ant_tnRep`/end 0.2k, `XferH` 0.1k: ~2.2-2.5k, over
one helper's budget. Built by hz: see §8 "Helper hz".

#### 12.8.g (helper ia, 2026-12-01): 12.8.f's items 1-5 built (`TnRoleH` proved, `AntOpenAt.rxTn` deleted); three rows amended

Built over hz's §12.8.f (G1, G2's first half, the observer's flush step). Three rows of 12.8.c/f do not hold as written;
the amendments (client-side only: no raft, tracer, Go or statement change):

| # | row as written | what does not hold | amended (built) |
|---|---|---|---|
| T-1/T-2 (G1) | `TnR`: `tnA = some false → xfStA γ i true` held by `roleSI`, taken back at the send | the reply's report can come **before** raft's send wand: the tracer receives on the channel between raft's channel send and its call of the wand, reports receive and reply (b2) and ends the flight (`ant_endRep`: `tnA := none`, the entry closed at stage `ans`); keyed on `tnA`, raft's parked half is lost at the end and the wand cannot return it | the parked half is keyed on its own ghost, **`AntNames.xo : Option SpscNames`** (the answered, unsent TimeoutNow's channel): `roleSI`'s half, and the response law's continuation's half (`xoTk`) while `some k`; `xoR (some _) := xfStA γ i true` parked in `roleSI`. The wand's token gives `xo = some k` back, `xo := none`, raft's half out (`ant_tnSendX`), whether the flight is still open (`tnA := some (true, k)`) or already ended (`tnA` untouched) |
| T-2 (the ended case) | `tnA : Option Bool` | after the end, the send of `k` must know the slot's `tnA` is not the answered `k` (to drop `xo`), and with `Bool` alone another open TimeoutNow answered at `false` is indistinguishable | `tnA` carries its channel: `taOf : … → Option (Bool × SpscNames)` (`some (false, k)` answered on `k`, `some (true, k)` sent); `TnRel.ax : tnA = some (false, k) → xo = some k`; at the send of `k` the slot's value is moved by `sentOf k` (`taOf_sent`) |
| T-6/T-7/T-8 (`TnFl`) | a flush issues a token (`fls`/`flo` at `true`) that the report takes back | the flush (`flushArg`'s client part) cannot refute that the token is already out (`fs = true`) from what it holds: nothing ties a token to the window that took it | **permits**: `fls`/`flo : Nat` (`0` idle, `1` the window's permit out, `2` the flusher's token out, `flN`); the sync's read issues `fls`'s permit (`roleSI_peek`; `fs = 0` there: `TnRel.fw : fs ≠ 0 → pk ≠ none`), a store awaiting its observer (`k = 1`) issues `flo`'s, carried to the observer by the deployment's `due` hook (`antDueS … ∗ (⌜k ≠ 1⌝ ∨ flPm (γ.flo i))`); the flush turns the permit into the token (`roleSI_fsFlush`/`roleSI_foFlush`, at the slot's `tnA` not sent: `ant_flushTa` ends a sent one's flight first, S-7); the report or close takes it back (`roleSI_setSync`/`roleSI_close`, `roleSI_setObs`/`roleSI_obsDone`). An observer at `k ≠ 1` carries no token: its report keeps the role reported (`REq`, `sy ≥ 2` from `TnRel.rc`) |

**`TnRel`** (`roleSI`'s `tnPart`, over `tnA` `a`, `fs`, `fo`, `xo`, the role reported `r`, mirror `m`, pending
observation `p`, a sync in its window `pk`, the synced flag `sy`): `rc` `a ≠ none → r = candidate ∧ 2 ≤ sy`; `xm`
`xo ≠ none → m = Candidate ∧ pk reads Candidate`; `ax`; `fw`; `fd` `fs = 2 → a = none ∨ pk reads Candidate`; `ow`
`fo ≠ 0 → p = some (_, _, 1)`; `od` `fo = 2 → a = none ∨ m = Candidate`. Every row of 12.8.c/f holds over it:

| # | step | `TnRel` | outcome |
|---|---|---|---|
| T-1 | `respLaw(.tn)` (`ant_tnGrant`) | `chX` gives `synW2` (`sy ≥ 2`), X3 `m = Candidate`, `p = none`: `REq` gives `r = candidate`; `xo = none` (raft lends its half: three halves otherwise, `tnPart_noXo`); `a := some (false, k)`, `xo := some k`, raft's half parked; `fd`/`od` by `PWin`, `fo = 0` (`p = none`) | A |
| T-2 | the send (`ant_tnSendX`) | `xo = some k` (the token), `xo := none`, raft's half back; `a = some (false, k)` → `some (true, k)` (`tnRel_sent`), else kept (`tnRel_sentEnded`: `ax`) | A |
| T-3 | the reply's report (`ant_tnRoleH`) | the record and the cell: the open entry is the TimeoutNow, not pending: `a ≠ none`, `rc`: `r = candidate` = the view's role (`roleG`/`roleQ`); the end `a := none` (`roleSI_taEnd`, `ant_endRepG`) | A |
| T-4 | a sync's read | `xm`: the window reads `Candidate` while `xo ≠ none`; `fs := 1` (permit) | A |
| T-6, T-6', T-6'' | the sync's flush | idle cell, pending or answered entry: `a ≠ some (true, _)`, `fs := 2` (`fd` from `ax`, `xm`); sent home: the producer's token out, the reply reported and the flight ended by the flusher, then at the idle cell; sent out: three halves | A |
| T-7 | the sync's report or close | `fd`: `a = none` or the read is `Candidate`, so `rc` keeps; `fs := 0` | A |
| T-8 | the observer (`k = 1`: permit → token, report; `k ≠ 1`: no token, `r` unchanged by `REq`) | `od`; `fo := 0` | A |
| T-9 | `roleLaw` at a non-`Candidate` store while `xo ≠ none` | three halves of `xf` (`tnPart_storeX`) | R |
| — | `roleLaw` (`k = 1`), due → ready (`k ≠ 1`), `pvOpen` | `flo`'s permit issued (`fo = 0` before: `ow`, `p = none`); `fo = 0` (`ow`); `m := Candidate` (`xm`, `od`) | A |

Not built (item 6, a later helper): XV's mirror and `XferH` (M-1..M-9); `tnPart` is where the mirror's `roleSI` half goes
(beside `xo`), `antRV` the other.

#### 12.8.h (helper ib, 2026-12-01): XV's mirror built, `XferH` proved, `AntOpenAt` empty; three rows amended

Built over §12.8.f's placement (the mirror `xvH γ i (xfer, tnIn)`, `AntNames.xm`: ½ in `antRV` beside `vfH`, ½ in
`roleSI`'s `tnPart`). Three rows of §12.8.f do not hold as written (client-side amendments; no raft, tracer, Go,
`Code/`, statement or trusted change):

| # | row as written | what does not hold | amended (built) |
|---|---|---|---|
| XV's placement | XV in `tnPart` "beside `xo`", over `x` | the token `x` is `pvPart`'s, the answered TimeoutNow `a` `tnPart`'s: XV relates the two existentials of different parts | **the token's half moves from `pvPart` to `tnPart`** (`xvP γ i a r m pk`: `x`, the mirror's half, the received TimeoutNow `rd`, `XvRel x a rd xm tm r m pk` = XR (moved from `pvPart`), XQ, XV, TI); `pvPart` keeps the epoch only (`pv_close3` loses its `Q` side condition; K3/K10 take the token back in `tnPart`: `tnPart_storeX`, `tnPart_xfOff`) |
| TI / M-6 | `tr` "its receive reported", a bit of `roleSI`'s; at the flight's end `tr := false` with XV from `xm ∨ tm` | the end (and the reply) must know the receive of *this* flight was reported: a pure bit cannot tell (a second receive in the flight is false of the Go, but nothing refutes it) | **`rd : Option SpscNames`** (`AntNames.rd`, `xoB`-shaped): the receive (`roleSI_tnRcv`, from `ant_tnRcvG`) takes `rd := some k` with the slot's answered TimeoutNow at `some (b, k)` and **deposits the reply obligation's idle token** (`frH`) in `tnPart`, so a second receive holds a third half of `γ.fr` (with the slot's): refuted; the obligation keeps the other half of `rd` to the end (`roleSI_taEnd`), which reads `rd = some k` and gets `frH` back for its `flightR null`; TI: `tm → rd ≠ none`, `rd = some k → a = some (_, k)` |
| M-8 (K9) / `XferH` | `XferH` lends the window and the view; `a = none` from "the writer's deposit receipt lent to the acceptance" | the write's acceptance (`RepAccVF`) is not lent the receipt (`antV_writeV` holds it for the arm), and the view alone does not give the mirror | **`XferH ac i rc := □ ∀ v, tnSt i true -∗ xvH γ i (v.xfer, v.tnIn) -∗ armR γ i (some pw) -∗ |={⊤}=> ⌜v.xfer⌝ ∗ …`** (all lent, given back); `RepAccVF`/`RepAccVX` lend the mirror and the receipt (`dep`); `ant_xferH`: the receipt in the slot's deposit map, `SlotOk.frz`/`fdn` give `taOf E o = none`, then `roleSI_xferH` (TI: `rd = none`, `tm = false`; XV: `xm`) |

**`XvRel`** (`TracerInv.lean`): `xr` XR; `xq` `x → r = candidate`; `xv` `x → xm ∨ tm ∨ (a ≠ none ∧ rd = none)`; `t1`
`tm → rd ≠ none`; `t2` `rd = some k → ∃ b, a = some (b, k)`. The rows over it:

| # | step | `XvRel` | outcome |
|---|---|---|---|
| M-1 | a generic report (`hxt` by `rfl`: `antV_reportKeep(L)`, `repAccVF_of`, `ant_wrStep`) | mirror kept | A |
| M-2 / K1 | `respLaw(.tn)` (`xvP_on` in `ant_tnGrant`) | `a = none` so `rd = none` (`t2`); `x := true`, `a := some (false, k)`: `xv` by the third disjunct, `xq` by T-1's `r = candidate` | A |
| — | the send (`ant_tnSendX`) | `a` moves within its channel (`xvRel_a`) | A |
| M-3 | the receive (`ant_tnRcvG`) | `rd := some k`, `tm := true`, `frH` deposited | A |
| M-4 | a candidate role report (`antV_roleOther`, `roleSI_xmMerge`) | `(xm ‖ tm, false)` (`xvRel_merge`) | A |
| M-5 (K2) | the reply (`ant_tnRep`, `roleSI_xmMerge`) | as M-4 | A |
| M-6 | the flight's end (`roleSI_taEnd`, through `ant_endRepG`'s new frame `Z`) | `rd = some k` (the obligation's half): `xv` gives `xm ∨ tm`, the mirror at `tm = false`: `xm`; `a, rd := none`, `frH` back | A |
| M-7 | a follower/leader role report, an adoption (`roleSI_xmClearR` with the role reported lent: `roleQ`/`roleG`) | `r ≠ candidate` so `x = false` (`xq`): `xm := false` | A |
| M-8 / K9 | the election (`ant_xferH`); then K10 and `xm := false` (`roleSI_xmClearX`, the token lent at `false`) | as in the table above | A |
| M-9 / K3 / K10 | the token back (`tnPart_storeX`, `tnPart_xfOff`) | `xvRel_off` | A |
| — | role/sync steps moving `r`, `m`, `pk` (`tnPart_peek`, `_fsBack`, `_foBack`, `_storeC`, `pvOpen`) | `xvRel_peek`, `_setSync` (XR: the read is `Candidate`), `_setObs` (`m = st`, XR), `_pkNone`, `_store`, `_cand` | A |

`AntOpenAt` is empty: `antOpenLaws` and `hraft_antithesis_robust_nocrash_of'` are removed, `antSrvLaws_holds :
antSrvLaws.law`, and `TopLevelRobustness.lean` proves `hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`
with no hypothesis.

### 12.7 (helper hv, 2026-12-01): races S and S2 fixed in the tracer's Go; tests, the 60-run batch, Antithesis's `wrap.go`

Approved by coordinator-E (#68 comment 7304636748): the two tracer-only fixes below, the statement's text unchanged.
Branch `hraft-antithesis-h2b-hv/2026-12-01` (from `db15aaa123`). No Lean proof touched; the translation regenerated
(`etc/goose.py --project dsv-hraft`, `--check` passes: only `Dsverify/Code/.../antithesis/tracer.lean` changes).

**The Go** (`examples/dsverify/hraft/examples/antithesis/tracer/`):
- **S** (`tracer.go`, `syncRole`): under `roleMu`, read the role (`roleName(r.State())`), then `t.flushReply()`, then
  report the role if it differs from `lastRole`. Lock order `roleMu` → `replyMu`; nothing takes them the other way:
  `flushReply` (and `reportReply` inside it) takes `replyMu` and the sink's lock only; `observe` and `beforeWrite` call
  `flushReply` and then take `roleMu` one after the other (`beforeWrite`'s `syncRole` now flushes a second time:
  harmless, main is the only answerer); `deliverOne` calls `syncRole` with no request in flight, then takes `replyMu`
  alone. The answer `flushReply` passes on goes to the kit transport's `respCh`, buffered (1), so `syncRole` never
  blocks on it while holding `roleMu`.
- **S2, (b2)** (`transport.go`, `deliverOne`; `tracer.go`, `reportReply`): `deliverOne`'s `*raft.TimeoutNowRequest`
  case is deleted (it reports only an append's receive before the handoff, §12.5 B12); `reportReply`'s TimeoutNow case,
  on a non-error answer, emits `evRecv("timeoutnow", src, {})` and then `evReplyTN(src)`, both inside `flushReply`'s
  `replyMu`. An error answer reports neither (B9).
- Comments: `events.go`'s table (a TimeoutNow's receive comes just before its reply), `sink.go`'s package comment (the
  differences from W: S and S2).

**Tests.**
- `tracer/races_test.go` (new; a recording `Sender`, a real raft held a follower by hour-long timeouts for `State()`, a
  stand-in for raft's main goroutine):
  - `TestRaceSyncRoleFlushesAnsweredReply` (S, §12.5 B7): an answered TimeoutNow in flight, the role stored `Follower`
    with `candidate` last reported; a vote goroutine's `beforeSend` must report receive, reply, `role follower` in that
    order. **Fails before the fix** (`role follower` first, the receive not in the reply's place).
  - `TestRaceSyncRoleUnansweredStaysInFlight`: an unanswered request stays in flight, the role is reported.
  - `TestRaceSyncRoleConcurrent` (`-race`): `syncRole` and the observer's flush-then-role on four goroutines against 200
    deliveries: no deadlock, each receive immediately followed by its reply, 200 of each.
  - `TestRaceTimeoutNowRecvWithReply` (S2, B3): the node's own `candidate`, `leader` before raft takes the TimeoutNow;
    nothing of it may be reported before the take; then `timeoutNow`'s `candidate`, the answer, `beforeWrite`'s flush and
    the term write: `candidate, leader, candidate, recv, reply, stable.set`. **Fails before the fix** (the receive is
    reported before the take).
  - `TestRaceTimeoutNowErrorAnswerUnreported` (B9): an error answer reports nothing. **Fails before the fix.**
- The checker's race fixtures (`check/races_test.go`: the S streams and their `-fixed`/`-b2` forms, the S2 streams and
  their `-b2`/`-naive` forms) pass unchanged.
- `go test` (toolchain go1.27.3, `etc/goose.py`'s `GO_TOOLCHAIN`) of `examples/antithesis/...` (the program, `check`,
  `collector`, `tracer`): all pass; `tracer` with `-race` too; `go vet` of `tracer` clean.

**The 60-run batch** (as H2's rerun after C1/C2, `/shared/tmp/i68h2/run3.log`: on the VM, `examples/dsverify/
hraftantithesis`, `ANT_RUN=1 ANT_VERIFIED=1 ANT_ROUNDS=60 ANT_OPS=400 ANT_WARM_MS=2000`, 3/5 servers and pre-vote on/off
in turn, network faults on, no kills; streams in `/opt/zp3-hv-streams` on the VM, TLC by `antithesis-fm`'s
`streamcheck.py` through a copy of `/shared/tmp/i68h2/tlc-h2.sh`; log `/shared/tmp/zeldovich-proving-3/h2b/hv/batch.log`):
- **60 runs, 1,161,249 events** (15 each of `RaftBinding{,5,NoPV,NoPV5}.cfg`; 105 partitions, 48 link faults in all;
  `TestAntithesis` PASS in 405 s).
- **Live checker: all 60 ACCEPTED** (the collector checks each report as it arrives); **porcupine: all 60 passed**
  (`INDEX.tsv`: 0 runs not `ok`, 0 duplicates or stale reports).
- **TLC: 60/60 ACCEPTED**, each at the stream's full length (the event counts agree with `INDEX.tsv` on all 60).
- The streams hold 309 TimeoutNow receives; every one is, per node, the event just before its own reply (309 replies; checked on the VM over all 60 streams), as (b2) emits them.
- For comparison, H2's rerun after C1/C2 (the program before S/S2): 60 runs, 1,222,076 events, all passed, TLC 60/60.

**Antithesis's own tracer** (`antithesis-fm/server/wrap.go` of `antithesishq/hashicorp-raft-formalized` @ `abcc6e40`, the
copy H0 used: `/shared/tmp/i68/hrf/antithesis-fm/server/wrap.go`, `RaftBinding.tla`'s sha256 matching our vendored
`third_party/hashicorp-raft-formalized/`). By reading; nothing run, nothing filed upstream.
- **(i) Race S: yes, in shape, at two report points other than ours.** W's `syncRole` (wrap.go 174-179) reads
  `r.State()` outside `roleMu` and reports through `reportRole` (162-169) with no `flushReply` (C2's shape as well). Its
  callers: the store wrappers (267-268, 276-277, 297-298, 305-306) flush first and run on raft's main goroutine, so they
  are safe (§12.0.S's table); but **`attach`** (199: the server's goroutine, `main.go` 192, after `t.raft.Store(r)` at
  198 has released `deliver`'s `await`) reports the role with no flush, and **`tracedSink.Close`** (370-371: for a
  snapshot raft takes itself, on raft's snapshot goroutine, 362-364) is flush-then-read off main, which §12.0.S shows does
  not close S (main answers a TimeoutNow as a candidate and stores `Follower` between the flush and the read; the reply
  is then reported after `role follower`). W's outgoing RPC wrappers (454-476, 582-622) and `tracedFSM.Apply` (391-401)
  report no role at all, so the run of §12.0.S (a vote goroutine's `beforeSend`) does not exist in W: our `syncRole`
  there came with our C1/C2 fix. With snapshots on (W's default; our H4), the `Close` window is the one their runs can
  hit; `attach`'s is once per boot and narrow.
- **(ii) Race S2: yes, exactly ours.** W's `deliver` (426-452) reports `rpc.recv timeoutnow` (436-439, commented "the
  change of role it causes is reported before its reply") before `tt.consumer <- handed` (447), so raft's own candidacy
  between the two is credited to the TimeoutNow by `RaftBinding.tla`'s `Role` (`n ∈ tn`), byte-identical to ours; the run
  of §12.3.A applies to W unchanged. (W also reports `rpc.recv snapshot` there, 440-442: H4's question, not checked here.)
- Recorded here only (their harness, not the verified code: no `issues/`/`nonissues/` entry, nothing upstream).

**What the regenerated translation breaks** (the lead adapts after the other helpers merge; no Lean touched here).
Bodies changed in `Dsverify/Code/.../antithesis/tracer.lean`: `Tracer.syncRole.impl` (the flush inside the lock),
`Tracer.reportReply.impl` (the TimeoutNow case: two emits), `tracedTransport.deliverOne.impl` (no TimeoutNow case); every
other change in the file is a docstring's line number. A VM build of `TopLevelRobustness` with the specs unchanged fails in exactly three modules (Lake's list): **`tracer/Tracer__syncRole`**, **`tracer/Tracer__reportReply`**, **`tracer/tracedTransport__deliverOne`** (each `wp_proof` steps through its
changed body); every other module that built is unaffected, and the linking modules above them (`antithesis/Link`, ..., `TopLevelRobustness`) wait on them. What the
adaptation needs beyond those three bodies: `Tracer.syncRole.spec` must cover the flush (it calls `flushReply` under
`roleMu`: `flushReply.spec` becomes its callee, its precondition the flush's, the step S's order: `syncStep` gains the
flush, as §12.0.S proposed), which reaches its five callers' proofs (`Tracer.beforeSend`, `Tracer.Attach`,
`Tracer.beforeWrite`, `tracedFSM.Apply`, `tracedTransport.deliverOne`) and `Link`; the TimeoutNow reply's obligation
(`reportReply`'s case, `RxDefs`' `tnRxLaw`/`tnReplyObl`) reports two events, `accOk_recvTimeoutNow` then
`accOk_replyTimeoutNow` (both proved), and `deliverOne`'s TimeoutNow branch loses its report (§12.5, "What each changes":
Lean ~0.1-0.2k for S2; S's part with `syncStep`).

## 13. Done: `hraft_antithesis_robust_nocrash` proved (lead zeldovich-proving-3 (h2b), 2026-12-01)

`theorem hraft_antithesis_robust_nocrash : hraft_antithesis_robust_nocrash.spec`
(`Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean`) has no hypothesis: `antOpenLaws` is
gone (helper ib), every law it bundled is proved (§11-§12.8). The statement file is unchanged since Upamanyu's approval.
Axioms: `propext, Classical.choice, Quot.sound, net.http.wp_initialize'`; collection
`etc/tcb-collections/hraft-antithesis-nocrash.txt` (1 axiom, 0 sorries, 1 opaque), a subset of `dsv-hraft.txt`'s.
The program changed once since the approval, with Upamanyu's approval (#68 7304636748): the tracer races S and S2 (§0, §12.7).
H4 items stay as in `notes/hraft-antithesis-plan.md` ("H4: required work deferred from H2b"), plus P5-G4 (§12.6.1:
`installSnapshot` at the candidate's own term must close the pre-election epoch once snapshots return).
