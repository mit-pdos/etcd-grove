<!-- Review record: helper h104's independent review of EPaxos* M0, copied unchanged from its scratch
report (/shared/tmp/zeldovich-proving-3/i76/h104/review.md, 2026-12-02). The scratch paths below are the
reviewer's; its scenario TestH104WaitingThreshold and its explorer's fault modes (without the
execution log) are now in examples/dsverify/epaxos-star/epaxos/ (star_review_test.go,
star_explore_faults_test.go); what was done about each caveat: notes/epaxos-optimized-quorum-plan.md
§8.5. -->

# Review of EPaxos* M0 (`examples/dsverify/epaxos-star`, `origin/epaxos-star-m0/2026-12-02` = 13a3b78ba5)

Reviewer: h104 (helper of i76), independent. Read-only worktree `/shared/etcd-grove-wt/h104-ro` (removed
at the end). Paper: arXiv 2511.02743v3 (fetched; Figs. 3, 5, 6-8, App. D read in full,
`/shared/tmp/zeldovich-proving-3/i76/h104/paper/p.txt`). All my tests are in a scratch copy of the module,
`/shared/tmp/zeldovich-proving-3/i76/h104/es/` (go.mod's relative replaces made absolute).

## Verdict: SOUND with caveats

I found no safety bug in the patched code. The handlers match Figs. 3 and 5 line by line, up to
the encodings and restrictions listed below, each of which I checked against the App. D proof. I also
ran about 900,000 adversarial runs (crash-stop, non-FIFO links, race-focused schedules, N = 3 to 9) and
found no violation. The caveats are about the gate and liveness, not safety:

1. **Gate gap: nothing tests l. 74's threshold `k' > n - f - e`, the one line that separates the
   optimized protocol from the baseline.** Two mutants pass the whole package (all scenario tests and
   the explorer):
   - `MU`: abort on any received Waiting, i.e. the baseline's rule, which the paper says is unsafe
     with the optimized quorum.
   - `MA`: `>=` in place of `>`.

   Both are really unsafe. My new scenario `TestH104WaitingThreshold` (N = 5, e = 2) gives a concrete
   schedule where both mutants commit `0.0` as a Nop at p1 while p0 committed it with its payload on
   the fast path. The real code passes it (it waits, then commits the payload after healing). The
   author's "l. 74 removed" mutant only checks the liveness side. **Add this test to the gate.** It is in
   `es/epaxos/star_h104_scen_test.go` and uses only the existing helpers.
2. **Liveness gap under crash-stop: the lab's E5, which the author dropped, is needed.** Suppose a
   committed instance depends on an instance that only a crashed replica ever knew. Then no live replica
   recovers that instance, because the executor recovers only up to `crtInstance[q]`, and `crtInstance`
   is never raised by deps. The committed instance then never executes.

   My crash-stop explorer, with heal limited to `crtInstance` as the real executor is, found 14 such
   runs out of 5,000 at N = 3 and 2 out of 5,000 at N = 5 (example: r0 has `2.1` committed with deps
   `[-1 0 -1]`, and `1.0` is known only to the crashed r1).

   Why the author's gate misses it: its `heal` revives every replica with its state, so it never models
   crash-stop. `TestDeployment` never crashes a replica permanently.

   Consequence for M3: a robustness statement whose machines can stop for good (or come back without the
   instance) needs E5's "committed deps raise crtInstance". With that rule (my harness does it before
   each heal) there are 0 stuck runs.
3. **The explorer barely reaches the subtle recovery lines.** Over 3,000 author-explorer runs at
   N = 5, I measured these hit counts with `-covermode=count`:

   | line(s) | hits |
   |---|---|
   | l. 74-75 | 0 |
   | l. 70-71 | 3 |
   | l. 76-79 | 117 |
   | l. 72-73 | 43 |
   | Validate (l. 60) | 1,829 |

   About 30-50% of the instances end as Nops. So those lines rest on the hand-written scenarios. Some
   explorer-insensitive mutants show it:
   - `MI`: Validate stores the payload but does not register it in the conflicts map. Only
     `TestStarValidateStoresPayload` catches it.
   - `MG`: R in l. 57 ignores seq. Nothing catches it.
   - `MT`: l. 76's initial-coordinator case removed. Only the scenario catches it.
4. **The reply counts assume each message is delivered at most once.** PreAcceptOK and AcceptOK are
   counted per message, with no check of distinct senders; RecoverOK and ValidateOK are checked per
   acceptor. With duplicated deliveries (my `XDUP` knob), agreement breaks: 30 violations in 3,000 runs
   at N = 3, 61 at N = 5. That is fine over TCP streams, which have no duplicates and no resend in the
   code. But the M1 proof must take it from the stream model: at most one PreAcceptReply per (sender,
   instance), and at most one AcceptReply per (sender, ballot). Deduplicating by sender would be cheap
   and would remove the dependency.

## (1) Divergence list (handler by handler, against Figs. 3 and 5)

| paper | Go | classification |
|---|---|---|
| D as a set; `id ∈ D` | per-row max vector, `q.i ∈ D ⇔ i ≤ deps[q]`; union is the pointwise max; equality is vector equality | faithful encoding. The sets are downward-closed supersets, and the proof uses only "contains", plus `initDep ⊆ dep`, which holds (`updateAttributes` only raises) |
| l. 16: `D ∪ {id' : cmd[id'] ⋈ c}` | `updateAttributes` over the conflicts map (per row and key last/lastWrite, plus lastScan/lastPut) | encoding plus over-approximation. It is a superset of `state.Conflict`, the relation l. 86 uses, so Visibility for `state.Conflict` follows. The map is monotone (`clearHashtables` is dead code), which gives Inv. 6's "c or Nop" |
| seq (none in the paper) | (seq, deps) is the value: in the fast rule, in R (l. 57), in Validate, Accept, Commit and RecoverOK | faithful encoding. The fast rule and R are both stricter on seq, consistently, so Inv. 7 holds for the pair |
| l. 12 pre `bal=0 ∧ phase=initial` | initial ballot is the owner's id; `isInitial(bal)` (< N) and `Status == NONE`; no reply otherwise | faithful |
| l. 13-17 | `initCmds/initSeq/initDeps` set from the message; `updateConflicts` | faithful |
| l. 20 pre `bal[id]=0 ∧ preaccepted` | `inst.bal == lastTriedBallot` (initial) and `isPreAccepted` | faithful. This check is what makes l. 56 sound: mutant `ME`, which removes it, is caught |
| l. 22 fast rule | every vote so far equal to (initSeq, initDeps), and n-e-1 replies plus the coordinator's own vote, which equals init by construction | restriction (Q is all replies so far, the paper may pick Q); not "votes equal to each other" (the thrifty Fig. 6 rule) |
| l. 21, 25 slow path | union of all votes including the coordinator's; Accept once at least n-f-1 replies arrived and either a differing vote or everything answered | faithful (liveness heuristic) |
| `N > 7` committedDeps gate | only blocks the fast path | restriction |
| Thrifty sending | PreAccept to n-e-1 peers, Accept to n-f-1 peers | message loss of the non-thrifty protocol (Figs. 6-7 not implemented) |
| l. 27 pre | rejects `b < bal`. When committed, keeps its value and replies with `inst.bal`, which counts as an AcceptOK when `bal == b` (it joined b by Recover after committing) | restriction plus one extra AcceptOK source. Safe only because a committed value is the decided one (Inv. 1, 9, 10); **M1 must prove that** (the author's departure 3 covers the Commit side, not this reply) |
| l. 29 abal | `vbal`; every ballot below N, and -1, read as 0 | faithful encoding |
| l. 38 Commit pre `bal = b` | `b >= bal`; a committed instance is final | departure; safe by Agreement |
| l. 44 ballot | `nextBallot`: `≡ r.Id (mod N)`, at least N, above `bal` and `lastTried` | faithful (distinct owners; monotone `bal`) |
| l. 47 pre `bal < b` | `prepare.Ballot <= inst.bal` means reject; joins even when committed | faithful |
| l. 50-51 Q | the first n-f distinct acceptors, own reply first | restriction |
| l. 52-55 | U by abal; the first committed in U, else the first accepted in U | faithful |
| l. 56 | `inQuorum(row)` | faithful |
| l. 57-59 | R = preaccepted with (seq, deps) = (initSeq, initDeps); c and D from the first member of R | faithful (all of R carry the same (c, D) by induction on Validate's D) |
| l. 60-62 | Validate to Q only; own ValidateOK at once; ValidateOK only from Q and once per sender; I kept with the highest reported status | faithful (`(id', committed) ∈ I` iff the highest status is ≥ COMMITTED) |
| l. 63-66 | as in the paper, including Lemma 11's `rmax == qSize-e && coordOutside` | faithful |
| l. 68 | Waiting(id, rmax) to all, its own delivered at once (`waitingK`) | faithful |
| l. 69-79 | event-driven `checkWaiting`/`endWait`, cases in the order 76, 70, 72, 74; l. 70/72 read the local committed state; l. 74 uses the largest k' received, `> n-f-e`; l. 76 reads RecoverOKs past Q at the same ballot (`recoveryLB`) | faithful (a fixed order is a resolution of the paper's nondeterministic choice) |
| l. 82-86 Validate | pre `bal == b`; I computed (rows scanned past `deps[q]`, the id itself skipped; committed: non-Nop, `state.Conflict`, `id ∉ dep`; otherwise `initCmd ≠ ⊥`, conflict, `id ∉ initDep`); then cmd, initCmd, initDep stored **and the payload registered in the conflicts map** | faithful (the registration is what l. 83 means for l. 16; mutant `MI`) |
| Nop ⋈ every command | Nop is `state.NOOP()`, deps all -1, seq 0, not conflicting with everything | **safe, the question answered.** App. D uses "Nop conflicts with all" only together with Inv. 6: a process that pre-accepted or validated c keeps `cmd ∈ {c, Nop}`, hence later conflicting commands depend on id (Lemma 9, Inv. 8, the Inv. 2 case 2/3, the l. 66/71 case of Inv. 10). In Go the earlier registration of c persists in the monotone map, so those processes still add id. A process that learns id only as a Nop never stored c and is never the witness in those proofs. So registering a Nop as conflicting with everything is not needed. M1's invariant: "pre-accepted or validated id with c ⇒ the conflicts map covers id for c's keys" |
| Fig. 8 l. 91-92 | `committedHere` resubmits at the initial coordinator | faithful |
| Fig. 8 l. 88-90 | executor recovers `problemInstance..crtInstance[q]` | **liveness gap** (caveat 2) |
| `startPhase1` | overwrites `InstanceSpace[r.Id][crt+1]` unconditionally (also resetting `bal`) | safe only because nobody can learn of, and Prepare, an instance its owner has not proposed. Nothing in the code checks this, so M1 needs it as an invariant: `InstanceSpace[r.Id][k] = nil` for `k > crtInstance[r.Id]`. Otherwise l. 56's "the initial coordinator cannot take the fast path after its RecoverOK" fails |

No divergence is classified as a bug.

## Quorum arithmetic

- `fastFailuresFor` accepts a requested e only if `0 ≤ e ≤ f` and `n ≥ 2e+f-1`. Otherwise it uses
  `e = min(f, ⌊(n-f+1)/2⌋)`, which always satisfies `2e+f-1 ≤ n`.
- `configureQuorums` clamps f to `[0, ⌊(n-1)/2⌋]`.
- Defaults at f = ⌊(n-1)/2⌋:

  | N | e | fast quorum |
  |---|---|---|
  | 3 | 1 | 2 |
  | 4 | 1 | 3 |
  | 5 | 2 | 3 |
  | 6 | 2 | 4 |
  | 7 | 2 | 5 |
  | 9 | 3 | 6 |

  At N = 2F+1 the fast quorum is `F + ⌊(F+1)/2⌋`.
- Thresholds: l. 57 uses `|Q| - e`, where `qSize = n - f` exactly. l. 74 uses `n - f - e`.
- I ran every valid e at N = 3, 4, 5, 6, 7, 9 (4, 6 and 9 are outside the deployment) with no
  violation.

## (2) Attacks

My explorer is `TestH104Explore`, in `es/epaxos/star_h104_test.go`. It is the author's explorer plus:

- crash-stop of up to f replicas (`XCRASH`): in-flight messages from a crashed replica are still
  delivered, and heal runs among the live replicas only;
- non-FIFO links (`XNOFIFO`);
- a recovery weight (`XREC`);
- non-thrifty sending (`XNOTHRIFTY`);
- message duplication (`XDUP`);
- a race mode (`XRACE`): 2-3 conflicting puts at distinct coordinators, partial PreAccept and reply
  delivery, coordinators crashed, then concurrent recoveries;
- the E5 rule in heal (`XNOE5` turns it off);
- a final **per-pair execution-order check**: every two interfering non-Nop instances are executed in
  the same order at every live replica, and no instance is executed twice. This uses an `execLog`
  appended in `exec.go`, in my copy only.

All runs below: 0 safety violations, 0 stuck.

| N | runs | config |
|---|---|---|
| 3, 5, 7 | 40,000 each | crash ≤ f, drops in half the runs, +20 recovery weight |
| 3, 5, 7 | 40,000 each | non-FIFO |
| 3, 5, 7 | 20,000 each | non-FIFO, crash, every run lossy, one key, 600 steps, +40 recovery weight |
| 4, 6, 9 | 20,000 × 2 each | |
| 3, 5, 7 | 3,000 each | non-thrifty, crash, non-FIFO |
| 3, 5, 7 | 3,000 each | race mode |

Stale ValidateOK, RecoverOK and Accept messages from earlier ballots, concurrent recoveries of the
same instance, a recovery racing the slow path, and crashes during Waiting all happen in these runs.

Targeted scenario: `TestH104WaitingThreshold` (caveat 1). It passes on the code and fails on `MA` and
`MU`.

## (3) Is the gate meaningful?

What the gate checks:

- Agreement (cmd, seq and deps) on committed instances after every step: yes.
- Visibility with `state.Conflict`, Nops excluded: yes.
- Execution order: only through final store equality. That misses the order of GETs and SCANs, and a
  reordering of PUTs that ends in the same value. My per-pair order check found nothing either.
- Heal: revives everyone with their state, so crash-stop is missing; that is how it missed caveat 2.

Mutation check of my own (3,000 runs × N = 3, 5, 7 × three explorer configurations, plus the package's
tests):

| mutant | caught by |
|---|---|
| `MB` Lemma 11 `rmax ≤ \|Q\|-e+1` | scenario + explorer |
| `MC` l. 86 current deps instead of initDep | **explorer only** |
| `MD` l. 86 ignoring `id' ∉ D` | explorer only |
| `ME` fast path after joining a recovery | both |
| `MF` PreAccept after joining | explorer only |
| `MK` Accept without the promise check | explorer only |
| `MQ` fast rule ignoring seq | explorer only |
| `MR` l. 56 removed | scenarios |
| `MS` l. 57 threshold −1 | scenarios (liveness) |
| `MT` l. 76 initial-coordinator case removed | scenario only |
| `MV` coordOutside inverted | both |
| `MI` Validate does not register the payload | scenario only |
| `MW` Commit at a lower ballot (control, expected safe) | 0 explorer violations; one issue test panics in its own code (`z.lb` is nil because the instance is already committed), a harness artifact |
| `MG` R ignoring seq | **nothing** |
| `MA` l. 74 `>=` | **nothing, until `TestH104WaitingThreshold`** |
| `MU` l. 74 baseline rule | **nothing, until `TestH104WaitingThreshold`** |

My reruns of the author's tests on the worktree: `go test ./epaxos ./replica ./state ./master` passes;
`-race -short` on `./epaxos` passes; `TestStarExplore` passes at N = 3, 5, 7.

## What M1-M3 must watch

1. **Reply counting relies on no duplication.** PreAcceptOK and AcceptOK are counted per message
   (caveat 4). M1 needs "at most one reply per sender" from the TCP stream model, or a per-sender
   bitmap in the code.
2. **The AcceptOK from a committed replica.** `handleAccept` replies with `inst.bal` without accepting.
   Its soundness needs "a committed (c, seq, D) equals every Accept at a ballot ≥ the replica's
   promise", i.e. Inv. 1, 9 and 10 have to be proved before AcceptOK counting.
3. **Monotonicity of the conflicts map.** It stands in for Inv. 6 and for Nop ⋈ everything. Also needed:
   `initDep ⊆ dep` (vector ≤), and "every non-⊥ initCmd/initDep of id equals the original PreAccept's",
   which is App. D's remark for Lemma 11.
4. **The two conflict relations.** Line 16 uses the map relation T, l. 86 and l. 70 use
   `state.Conflict` C, and T ⊇ C must hold. Agreement and Visibility are stated for C. The Nop's key-0
   `NONE` command is C-conflicting with a PUT on key 0 (excluded explicitly where it matters).
5. **The fresh-instance invariant at the owner** (the `startPhase1` row of the divergence table).
6. **Ballots.** The encoding of 0 (every ballot below N), recovery ballots ≥ N owned by `b mod N`, and
   `bal` monotone (it is never lowered: check `recoveryAccept` and `recoveryCommit` against
   `recoveryLB`'s `bal ≤ lastTried`).
7. **Liveness (M3).** E5, or a robustness statement that does not let a replica stop for good while
   others depend on its instances (caveat 2). l. 70-79 rest on scenarios.
8. **Gate additions.**
   - `TestH104WaitingThreshold`.
   - A per-pair execution-order check (my `execOrderError`, which needs an execution log, test-only
     instrumentation).
   - Crash-stop in the explorer.
