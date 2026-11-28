# Antithesis parity B2.5: what was staged out of B2, and where its design starts (#33)

Decided by coordinator-E (2026-11-28, etcd-grove#33 7243348327 and earlier): B2 lands
`raft_antithesis_robust_durable` with **Restarts and Parallel on**; **Batch, Async and Split are STAGED to B2.5**
(`driver.go`'s scope constants). This is our scope choice, not a limit of Antithesis's model or binding: B2.5 must cover all
three before anything is described as parity with Antithesis.

## Async (`AsyncStorageWrites`)
raft.Step.spec's `MsgStorageAppendResp` arm text (StableOk "storage as written so far") + StorageModel pending-batch
queue (MemoryStorage, kvdurable re-proofs; crash-line coordination: StorageHolds' and memStorRestarted's text must not change
without flagging the coordinator), asyncForm proofs, harness async storage jobs (drainAsync/runWrite/doneWrite/runApply/
doneApply/work/storage), Sim async kinds (memA, quietA, sendC, write, runW0, sendJ, doneW, applyA, doneA, readyA).
`DrainB2`'s `scope.Async' = false` conjunct is staged (drop it; `node.drainAsync.wp_proof` is vacuous until then).

## Split (`splitTermEntriesCommit`)
Option (B): part-1 premise "no ack before a vote in this batch" via a new RNState field. Counterexample to the plain
split enter: batch [ack t1 (entries appended in this batch), vote t2], t2 > t1 (the vote needs its event, so the cut
must include the earlier ack while its entries are not on disk; reordering breaks EvSorted). `DrainB2`'s
`mode.Split' = 0` conjunct is staged. Sim: `antSim_readySplit_in.stmt`, `antSim_readyP_in.stmt`.

## Batch
The Sim's check of the batch kinds against `check/binding.go` and `node.go` (note/flushes/flush), round 26:

Checked against check/binding.go (= AntCheck Tla/Binding.lean) and node.go note/flushes/flush.

### F1 (FALSE): PendOkB's fallback `PendOk … v q` reads raft's state at the drain, but a batch's
messages are raft's at several states. readyB_in and flush_in conclusions are false.
- Counterexample (readyB, mems = []): check-quorum on, leader L at T, batch of two ticks: tick 1 sends
  heartbeats (outbox; nothing noted), tick 2 check-quorum step-down to follower at T (hs unchanged, role
  changed: note emits `mem` w=0, nothing queued). flush: readyB with mems = [], pend = [hb, hb],
  drain view ps.role = follower. NodeOkD's `batch → mems = [] → PendOkB` → PendOk .heartbeat needs
  `v.ps.role = .leader`: false. (Binding accepts the batch sends: bt skips the role/term check, Sendable
  holds.) raft keeps r.msgs across becomeFollower (reset does not touch msgs).
- Counterexample (flush): batch [propose (leader appends, app msgs out, mem w=1), recv app/vote at T+1
  (follower T+1, mem w=1)]; after the second flush mems = [] and pend's apps need PendOk .app: leader: false.
- Also hbResp/readIndexResp `q.term = v.ps.term` false after a later term rise in the batch.
- Proposal (outline, not compiled): PendOkB' of S alone, required once mems = [] and (undo = none ∨
  made): to a server ≠ n; from n (or readIndex/propose); vote: its fact ∈ S.msgs ∧ effTerm n ≤ q.term;
  granted voteResp: its record ∈ S.votes ∧ effTerm n ≤ q.term; app/hb: Sendable(ReqFactIn) = true ∧
  effTerm n ≤ q.term; non-reject appResp with index ≠ 0: ack fact ∈ u.acks; hbResp: effTerm n ≤ q.term;
  and NetOkD R S [q] (per-message C4) for every q but a grant (whose fact the send adds). Before the
  last flush/made the facts are OutOkB's (below).
### F2: batch GC (needed by every reported batch kind and by bootR in batch runs; antSim_gcD has
batch = false): PendOkB's `f ∈ S.msgs` (vote) and `r ∈ S.votes` (grant) disjuncts are not GC-stable;
need a guard `S.effTerm n ≤ q.term` (r4's approved, never added) — included in F1's proposal.
### F5 (FALSE): NetOkD's `∃ k, m.term ≤ S.effTerm k` fails after a batch's first vote-request send.
- Counterexample: N=3 all at T, batch mode, c's batch [tick → campaign T+1]: readyB, flush (undo pre.term
  = T), net, made, sendB(vote req T+1). Binding EffTerm ignores `made`: effTerm c = min(T+1, T) = T,
  others T. NetOkD first conjunct for the sent message: not PreTermKeep, no k with T+1 ≤ effTerm k.
  So antSim_sendB_in's conclusion is false.
- Proposal: in NetOkD (and XNetOkD) use the unmade-undo EffTerm
  `def effTermU (S) (j) : Int := match S.undo[j]! with | some u => if u.made then S.currentTerm[j]! else imin (S.currentTerm[j]!) u.term | none => S.currentTerm[j]!`
  (≥ effTerm; still ≤ currentTerm, so OnDisk's adopt reads it; a revert of an unmade write leaves it
  unchanged; made/wrote raise it; a new write leaves it at the old currentTerm).
### F3 (premise not dischargeable, exotic, N=5): antSim_net_in's `∀ e ∈ d0.log[e0.Index-1]?, e.Term' ≠ e0.Term'`.
- The binding's Net wants ev.first = u.low = the lowest `first` stored by the batch's flushes; raft's
  rd.Entries starts at unstable's offset = the lowest truncation point. Batch at follower n: app from L2
  (T2) overwrites idx 3 (d0 had 3:1) with 3:2; app from L3 (T3, still holding 3:1, elected by 3 of 5)
  rewrites 3:1. rd.Entries = [3:1] = d0's entry 3: premise false, binding accepts (low = 3).
- Proposal: track the lowest stored index in the view (NodeView field `low`, set by flush from the
  flushed mem's ents head; UndoIs += `p.low = v.low`), net premise `∀ e0 ∈ es.head?, uint.nat e0.Index' = v.low`
  and `es = [] ↔ v.low = 0`; the harness relates rd.Entries' head to the batch's note `es` heads.
### F4 (invariant gap, bootR undo branch): reverting n to an unmade undo u removes u.msgs/u.votes and
lowers currentTerm n to u.term. AntSimD does not say: (a) messages in net from n have term ≤ u.term
(NetOkD's sync clause `m.term ≤ currentTerm n` breaks after the revert); (b) vote facts in u.msgs have
term > u.term (so net vote messages' facts survive); (c) n's vote records outside u.votes have term ≤ u.term
and u's own vote's record is in S.votes \ u.votes; (d) n's leader records have term ≤ u.term; (e) u.confirmed
satisfies ConfirmedOk/the confirmed-prefix conjunct and u.commit a termLen record; (f) u.msgs holds only
n's own vote requests and acks. All true in B2 runs (sync sends end the undo; batch sends follow made;
parallel requests keep the leader's term). Proposal: UndoBindOk += `∀ j u, S.undo[j]! = some u → u.made =
false → BindingOkM R dec (revertS S j u)` (revertS = Boot's undo branch, B 170-181, as a function) plus
NetOkD src clause `∀ u, S.undo[i]! = some u → u.made = false → PreTermKeep m ∨ m.term ≤ u.term` and (b),(f).
### Missing batch invariants (design needed before any batch proof)
- OutOkB: facts of raft's outbox (between inputs) and of pend (after readyB, before the last flush)
  that become PendOkB' once the queued mems are flushed (vote request: fact in msgs or a queued
  candidate mem at its term; grant: record or a queued mem with that vote; ack: the queued mem whose
  cause is the answered app, its ack index = OnDisk's ackAt at the fold disk before it).
- BatchMemsOk: each queued bat mem is OnDisk-acceptable at the fold disk before it (term order, elect =
  T0+1 with self vote, adopt with its cause in net, a leader's mems at the disk term, vote change only
  from none, follower entries from the first conflict with PrevOk, leader entries at the log end, commit
  facts). The sync Ready's OnDisk proof (ReadyOD*) is this for one input at disk durOf r_before.
- note_in's win: InMem needs disk term = T (camp flushed); derive: a grant from j ≠ n at ps.term needs
  n's vote request in net, whose NetOkD sync clause gives currentTerm n ≥ ps.term (K ≥ 3 voters).


Checked consistent with the binding: note_in, noteQ_in (Go's early return), flush_in (more/undo/made), made_in,
net_in's term/vote/commit, sendB_in's `by` "batch". (F4 is not batch-specific: it is done in B2, for the restart after a
`-parallel` leader's unmade write.)
