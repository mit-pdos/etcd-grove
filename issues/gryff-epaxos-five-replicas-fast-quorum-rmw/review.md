# h132: independent review of plan §9.1-9.3 and the five-replica base nonissue (2026-12-02)

Reviewed: `notes/epaxos-optimized-quorum-plan.md` l. 863-970 (worktree `epaxos-star-m2b`),
`nonissues/gryff-epaxos-thrifty-five-replicas-base-unrecoverable.md`. Sources read first: Gryff NSDI'20
with appendix (https://www.usenix.org/system/files/nsdi20-paper-burke.pdf): §4.3 (Alg. 3/4), App. B.2 (Alg. 5/6),
B.3 Lemma B.11, B.4; EPaxos TR §6.1-6.2, Theorem 7; EPaxos* Fig. 5 l. 50-80, Fig. 7 (l. 57t), Inv. 7.

**Verdict: SOUND WITH CAVEATS.** The impossibility at (n, f, e) = (5, 2, 2) is correct, and so is the
exactness claim (`f + e - 1 >= floor(n/2) + 1`). The caveats tighten the argument. None changes the
conclusion, and none changes the recommendation of (a).

## 1. §9.3's indistinguishability argument

What I checked independently:

- **What Q sees.** In both runs p2 holds r pre-accepted at ballot 0 with D = (seq, deps, base t0) and a
  store at t0. p4 and p5 hold the same Write2 of the same write (same writer, same carstamp t1) and have
  never seen r. Take w and w' to be the same client operation: Write1 is read-only, so its messages can
  be made identical in the two runs. Carstamps carry no completion information: Gryff's write has no third
  phase, and t1 = (tmax.ts + 1, id) says nothing about when r was invoked. Without clocks (Gryff's model
  is asynchronous for safety), real time cannot be observed.
- **Crash pattern.** p1 and p3 crash and stay down (crash-stop, |faulty| = 2 = f). r stays pending,
  and a later RMW on the key whose deps contain r (any RMW led by p2, for example) blocks until r is
  decided. So App. B.4's rmw wait-freedom (n = 2f + 1, f failures, partial synchrony) forces a decision
  from Q = {p2, p4, p5} alone. Partial synchrony does not help: the crashed replicas never answer.
- **Clients.** The writer may have crashed after completing in (ii) and while pending in (i). r's client
  is alive and pending in both. So a recovery that consults clients cannot tell the runs apart either.
- **Thrifty is not needed.** Non-thrifty, p1's copies to p4 and p5 can be delayed past their PrepareOK,
  and a crashed sender's messages need not be delivered. The plan says so; the nonissue's title
  ("with thrifty replicas") describes upstream's configuration, not a premise of the argument.
- **Randomized recovery.** It does not help: every decision with positive probability in (i) must keep
  base t0, and that same decision is also possible in (ii).
- **Run (ii) is a real violation.** w completed before r was invoked, so w comes before r in τ, and r
  must return v1. Instead r runs CAS on (v0, t0), succeeds, and returns v0. That breaks Definition B.1
  whatever the result's carstamp, so visibility is a secondary symptom.

**Caveat 1 (gap in (i)): "any other decision breaks Agreement" needs an observable witness.**
With crash-stop, a fast commit known only to p1 and p3 can be contradicted harmlessly if nothing leaked
before they crashed. Fully executing r at a quorum would touch Q's state (line 21 needs Executed from a
quorum), so the leak has to go through a read. In run (i):

1. p1 executes r on its fast commit and applies (v2, (t0.ts, t0.id, 1)).
2. A reader's Read1 is answered by p1, p2 and p3 (read-only, so Q's state is unchanged). The replies
   differ, so the reader sends Read2(v2, ...).
3. p1 and p3 apply and ack, then crash.
4. The Read2 copies to Q are delivered only after the recovery has decided. Their acks complete the read,
   which returns v2.

If the recovery picks anything but (r, base t0), the history is not linearizable:

- with base t1, the CAS fails and r's client gets v1;
- with Nop, the resubmitted CAS fails.

In both cases no update ever writes v2, yet a read returned it.

Add this leak to §9.3 and to the nonissue. Then (i) is a linearizability violation, not only an
Agreement one, and the "any recovery" claim holds against a designer who accepts Agreement violations
among crashed replicas.

**Caveat 2: the scope of "any recovery".** The argument holds the following fixed:

- Gryff's register protocol: majority writes and write-backs, and no record of writes visible to
  consensus;
- a fast path that commits r's result from 3 replies, after which a replica applies it (Alg. 4's
  execute and apply);
- execution from the committed base (`max(base, prev)`);
- recoveries that decide from n - f replies.

Every escape changes one of these and costs a round trip or the register protocol; these are §9.4's
(b)-(e). Another escape belongs in the list: no replica applies an RMW until its commit is stored at
a majority. That variant costs as much as the slow path, so it is no better than (a).

**Caveat 3: (B) as worded in §9.1 is too weak.** (B) is stated over completed writes and write-backs.
It misses a write that has reached a majority but not returned, when a read observed it on Read1's
all-equal path (no write-back) before r was invoked. Linearizability needs Gryff's Property B.1 form:
for every majority M, base.cs >= min over M of the stores at invocation.

§9.2's proof already proves this form: R ∪ {leader} meets every majority, and each member's store after
invocation is at most initBase. Only the statement of (B), at §9.1 l. 880-881, needs restating.

**Exactness.** I re-derived the counts, writing R for the non-leader fast-quorum members in Q:

- Q holds n - e - f such members.
- In run (ii), w's majority must fit in the remaining e + f - 1 replicas.
- Run (i) needs w' at only e replicas before the invocation, which is below a majority since e ≤ f.
- So (ii) exists iff `e + f - 1 >= floor(n/2) + 1`. For n = 2f + 1 that is e >= 2.

This matches §9.2's condition, so for this model the claim that the condition is exact is correct.

## 2. TR Theorem 7 step 2.2.2 and Gryff's B.11 case 1.3.2.2

The premise holds literally. At N = 5, F + 1 = 3 replicas have pre-accepted or tentatively pre-accepted
r, counting the leader as step 7(a) allows. What fails is Gryff's use of it.

B.11 step 1 ("committed with the union of the attributes computed by each r ∈ S") and step 2.3.2 ("the
recovery exits to Accept only if pre-accepted by a majority") read "pre-accepted by a majority" as "the
base bounds that majority's stores at invocation". That reading is true for a PreAccept, which merges
the replica's store (Alg. 4 l. 5). It is false for a TentativePreAccept, which proposes a fixed tuple.
Gryff never says what TentativePreAccept does with the base: App. B.2 only says "similar changes must
be made" (p.txt l. 2214). Both readings fail:

- **The TentativePreAccept accepts whatever p4's store holds.** Run (ii): Q = {p2, p4, p5}. Step 5
  passes (1 ≥ ⌊(F+1)/2⌋). p4 and p5 accept, so S = {p1, p2, p4, p5}, and step 7(a) Accepts base t0.
  B.11 step 1/2's `base.cs >= max_{r∈S} cs_r` is false (t0 < t1): the inference fails exactly at
  1.3.2.2 → 2.3.2.
- **The TentativePreAccept refuses a newer store** (upstream's F7/F9). B.11 then holds, but the TR's
  Theorem 6 (a fast commit is recovered) fails in run (i): p4 and p5 refuse, the count is 2 < 3, and
  the recovery goes to the slow path with base t1. Theorem 6's proof rules out refusals only from
  conflicting *commands* (7(c)/(d)), and a newer store is not a command. Gryff's App. B imports
  Theorems 4/6/7 ("we rely on the correctness of EPaxos", B.13) without re-proving them with base in
  the attributes.

So 1.3.2.2 is right about deps and wrong about base, in one of the two lemmas whichever TentativePreAccept
rule is chosen. At N = 3 the refusing rule is the wrong one (w' at p3 alone makes it break (i)), while
the accepting rule is safe. That agrees with §3.4's "F7/F9 unjustified".

## 3. Can any instantiation of Gryff satisfy both claims at N = 5 with the 3-of-5 fast quorum?

No, within Gryff as specified: Alg. 1-6, with B.2's "similar changes" filled in any way. Linearizability
(B.3, f = 2 of 5) and rmw wait-freedom (B.4, n = 2f + 1 with f failures) cannot both hold.

- The two runs are legal executions of Alg. 1-4.
- B.4's own assumptions force a decision from Q.
- Every decision violates B.1/Def. B.1 in one of the runs (with caveat 1's leak for (i)).

B.11's case 1.3 therefore cannot be completed for e = 2. Getting both requires changing the protocol
(§9.4 (b)-(e), or caveat 2's delayed apply), each costing a round trip or the register protocol. Gryff's
NSDI'20 n = 5 thrifty configuration is affected, as the nonissue says.

Minor, §9.4 (b): by Alg. 3 l. 19-21 (the leader waits for Executed from a quorum), Gryff's fast-path
RMW already takes 2 RTT, not 1. (b) makes it 3, which equals the slow path. The conclusion is the same,
but the round counts in the table should say so.

## 4. Option (a) and the N ≤ 4 design

- **(a), e = 1 at N = 5.** It is safe:
  - `(n - f - e + 1) + (floor(n/2) + 1) = 3 + 3 > 5`.
  - The concrete run: Qf = {p1..p4} and Q = {p2, p4, p5} give |R| ≥ 2. R ∪ {p1} is 3 replicas, a
    majority, and every completed write meets it. No run (ii) exists, since its majority would have
    to fit in {p3, p5}.
  - n ≥ 2e + f + 1 (5 ≥ 5) holds, so this is EPaxos*'s baseline and needs no waiting branch.
- **N = 3 (1, 1), N = 4 (1, 1), N = 2 (0, 0).** The condition holds at each: 4 > 3, 6 > 4 and
  trivially for N = 2. The cases of the (B) induction are correct:
  - the slow path takes the max over n - f ≥ majority replies;
  - the fast path has n - e ≥ majority equal replies;
  - a reported accepted or committed value holds by induction;
  - an Accept of (c, initDep) through R ∪ {leader}, with l. 56 excluding the leader from Q;
  - Nop, with resubmission reading fresh stores.
- **Obligations for the code, which the plan should state:**
  1. A pre-acceptor must *record* its raised base in dep_q, not the leader's. Otherwise l. 57's
     `dep_q = initDep_q` passes vacuously and the R argument fails.
  2. The fast rule compares against initDep, as in the non-thrifty l. 22. The design takes this from
     the thrifty l. 57t, where replies need only agree with each other. The R argument also works under
     57t, since every member's store and the leader's are at most D.base. But the fast rule and the
     recovery rule must be the same variant.
  3. The waiting branch (l. 65-79), still needed at N = 3 because 3 < 2e + f + 1, accepts only
     (c, initDep) through the same R, so (B) carries over.

I found no flaw in §9.2.

rule check: no /dev, no &, no pkill (no processes started beyond curl and pdftotext).
