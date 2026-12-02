# gryff at the code's maximum replica count: range and plan (2026-12-02)

Upamanyu's goal (#76, comment 7327772882, item 2): prove gryff at the maximum replica count its code
supports, rather than at exactly 3. This note confirms that range on the code, records what testing
the 4-bit ballot packing found, and plans the generalization with estimates. It is sequenced after
the 3-replica landing (`gryff-plain/2026-12-01`, `notes/gryff-plain-plan.md`). Written by helper h63
of track i76. It is investigation only: no Lean was changed.

Unless a path says otherwise, Go paths are in `examples/dsverify/gryff/src/` and Lean paths in
`Gryff/Proof/gryff/`, both on the gryff branch (`origin/gryff-plain/2026-12-01`, `1ce37f2bfa`).
Upstream is matthelb/gryff@`faea8bf`, the commit the dsverify-lab fork started from
(`/shared/dsverify-lab/kits/gryff-prep/FINDINGS.md`).

## 1. The range: 1 <= N <= 5, and not 2-16

The earlier estimate of "2 <= N <= 16" (#76, comment 7322940315) was wrong.

- **N <= 5 (hard cap): the EPaxos RMW handler's dependency arrays.**
  - Every array is sized by a constant: `const DS = 5` (`gryff/epaxosrmwhandler.go:21`). This covers
    `[DS]int32` in `Instance.Deps`, `deps`, `originalDeps` and `CommittedUpTo` (`:47`, `:68`, `:83`,
    `:138`, initialized to `{-1,-1,-1,-1,-1}` at `:177`), and `[5]int32` in every `gryffproto` message
    that carries deps (`gryffproto/tupaqproto.go:255-340`, and the codecs to match).
  - The handler indexes these arrays by replica id for every `q < e.R.N`, for example
    `startPhase1`'s `deps[q] = -1` (`:1117-1118`), `updateAttributes`, `mergeAttributes` (`:999`,
    `:1037`), the PreAcceptOK `committedDeps` loops (`:1396`, `:1536`) and the executor.
  - **Measured:** the fork's own deployment test (`examples/gryffnet` `TestDeployment` with
    `NReplicas` = 6) panics with `index out of range [5] with length 5` at `epaxosrmwhandler.go:1118`
    on the first CAS. Upstream with six replicas and the default handler panics the same way
    (`issues/gryff-epaxos-rmw-six-replicas-panic.md`, with its test; N = 5 answers).
  - The deployment runs this handler (`gryff.EPAXOS`, `examples/gryffnet/gryffnet.go:371-372`), so
    no deployment of the verified code runs more than 5 replicas.
- **No other fixed-width field caps N below that.**
  - Replica ids are `int32` on every wire message (`gryffproto`, `genericsmrproto`).
  - The peer handshake carries the id in a `uint32` with bit 31 as a flag (`genericsmr/genericsmr.go:27`,
    `:289`).
  - Message codes (`uint8`) count RPC types, not replicas.
  - `bitvec` sizes itself (`bitvec/bitvec.go:5`).
  - The master and driver use slices of length N (`masterlib/master.go:28,64`, `examples/gryffnet/
    deployment.go:104`).
  - The 4-bit ballot packing (`epaxosrmwhandler.go:633-646`, `sdprmwhandler.go:355,373`) would cap N
    at 16, which is above 5 (section 2).
  - The 2^21-slot instance rows (`:197-203`) bound instances per replica, not N.
- **N = 1:** writes are answered but reads and CASes never are (measured in `gryff-plain-plan.md`
  section 1). That is a liveness gap, not a safety one; `WellFormed` should start at 2.
- **Even N:** N = 2 and N = 4 run, and porcupine accepts the histories (`gryff-plain-plan.md` section
  1). By reading, gryff's quorums do not have epaxos's even-N hole
  (`issues/epaxos-even-replicas-disjoint-fast-quorums.md`). The handler is not thrifty, so its fast
  quorum is `2F` with `F = N/2` (`:1335-1342`): every replica at N = 2 and N = 4, and 4 of 5 at
  N = 5. Its slow and prepare quorums are majorities (`acceptOKs+1 > N/2` at `:1729`;
  `prepareOKs >= N/2` plus the replica itself at `:2088`). Even N is not shown safe, only not
  refuted.
- **The code paths:**
  - **N <= 3** is what is proved today. It takes the branch `(e.R.N <= 3 && !e.R.Thrifty)` at
    `:1385`.
  - **N > 3** adds the optimized-EPaxos `committedDeps`/`allCommitted` condition on the fast path
    (`:1393-1409` in `handlePreAcceptReply`, `:1533-1549` in `handlePreAcceptOK`). It counts
    conflicts only after the first reply (`:1385`).
  - **Recovery** becomes live at N >= 4 in a branch that is dead at 3: TryPreAccept
    (`:2111`, `preAcceptCount >= (N/2+1)/2`, with `handleTryPreAccept`/`findPreAcceptConflicts`,
    `:2233-2340`).
    - At N = 3 the model marks this branch dead, because count 1 implies the Accept branch
      (`Model/StepRecovery.lean:146-148`).
    - At N = 4 and 5, the Accept branch needs a count of `N/2` = 2, so a count of 1 reaches
      TryPreAccept.

**So the maximum is N = 5, and the target range is 2 <= N <= 5.**

## 2. The 4-bit ballot packing: tested, and it stays a non-issue

`nonissues/gryff-ballot-replica-id-four-bits.md` records the details.

- **The EPaxos handler**, which is the deployment's: N >= 17 is unreachable, because N >= 6 panics
  first (section 1).
- **The SDP handler** (`-rmwHandler sdp`, upstream only): N = 17 runs, and the collision shows up on
  upstream `faea8bf`.
  - Replicas 0 and 16 both commit different proposals for one key at ballot 16.
  - Two concurrent `CAS(k,5,_)` both succeed within about 11 rounds in every run.
  - With 16 replicas, the same race failed once in 1400 rounds.
- **But SDP is not linearizable at 3 replicas either.** Concurrent CASes both succeed within a few
  hundred rounds, because a commit erases the acceptor's accepted proposal and a retrying
  coordinator re-proposes its stale one. That is now
  `issues/gryff-sdp-rmw-concurrent-cas-both-succeed.md`, with its test.
- So the collision only raises the rate of an existing bug, and the ballot finding stays in
  `nonissues/`.
- **For the proof:** ballots never collide at N <= 5, since ids stay below 16. Nothing in this plan
  depends on the packing beyond `replicaIdFromBallot b = b % 16` being the owner when `N <= 16`.

## 3. Where the 3 is in the proof

`Gryff/Proof/gryff/` is about 125.5k lines in 470 files. The number 3 enters in four ways:

1. **The register frontier.** `median3` (`Proto/Model.lean:43`), used 61 times in 12 files: `Proto/
   InvSteps` 17, `Proto/TagOrder` 11, `Proto/InvPure` 9, `PureL/Store` 7, `StartInit` 3, `PureLc/F1` 3,
   `PureL/L1` 2, `Pure/LinDefs` 2, `Proto/Model` 2, `PureLb/L2` 1. Its law is "a tag is on a quorum
   (2 of 3) iff it is at most the median".
2. **`Fin 3` indexing:** 1636 occurrences in 224 files.

   | Directory | Occurrences | Files |
   |---|---|---|
   | `PureA` (EPaxos agreement) | 461 | 39 |
   | `PureT` (EPaxos steps and recovery) | 161 | 13 |
   | `Replica2` | 151 | 4 |
   | `PureLb` | 141 | 22 |
   | `Proto2P` | 117 | 11 |
   | `N` | 99 | 15 |
   | `H1` | 86 | 28 |
   | `B` | 82 | 11 |
   | `PureL` | 77 | 7 |
   | `Proto2` | 57 | 4 |
   | `PureLc` | 32 | 12 |
   | `X` | 25 | 9 |

   Beyond these:
   - `[0, 1, 2]` appears in 30 files.
   - Literal `< 3`/`= 3` and similar appear in about 1.5k lines of 94 files: the listeners and
     registry over three ports (`Proto/Wire.lean:69` `portAddr` with `k < 3`, `Rpc/Defs.lean:146`)
     and the instance box's three rows.
   - Three-way case splits are discharged by `decide`, which appears 1630 times.
3. **The quorum arithmetic as numbers:** `NHALF` = 1, the fast quorum `2F` = 2, the majority 2
   (`Model/StepBase.lean:105-110`, `Model/StepExec.lean:103`).
4. **The model's N <= 3 branch.**
   - `Model/StepEpaxos.lean:177-222`: `allCommitted` stays true, and `PreAcceptReply.CommittedDeps`
     is dropped (`Model/Msg.lean:111`, `Model/Types.lean:170`).
   - Recovery's TryPreAccept is `dead` (`Model/StepRecovery.lean:146`).

To check: the budget comment "every tag's timestamp, at most three times the budget"
(`deployment.go:34`). Is the 3 there the replica count or something else? If it is N, the `int32`
tag bound scales with it, and the client budget may need to shrink by 5/3.

## 4. Plan

Every step keeps the proof green. A step lands alone when it leaves `WellFormed` as it was or widens it.

**Step 0: Go evidence first (1-2 helper-days).**
- Before any Lean, test the fork at N = 4 and 5 under adversarial schedules that force recovery: a
  slow or partitioned command leader, competing recoveries, and TryPreAccept.
- This is the code the N > 3 proof must cover. Its lineage carries EPaxos's known recovery problems
  (Sutra 2020; the lab's FINDINGS name a TryPreAccept buffer bug that the fork's G-fixes may or may
  not cover).
- Use a deterministic harness like epaxos's (`issues/epaxos-even-replicas-disjoint-fast-quorums/
  cluster_test.go`), on the fork's handler.
- A failure here means a fork fix (or an issue) before step 3, not a proof attempt.

**Step 0 results (2026-12-02, helper h74): done; it failed, so step 3 needs a fork fix first.**

- **Harness** (`issues/gryff-epaxos-trypreaccept-crash/`): `cluster_test.go`, an in-memory cluster
  of the fork's EPaxos RMW handler, configured as `gryffnet.go` configures it (not thrifty, exec,
  dreply, no broadcast optimization). Each link is a FIFO byte stream. A delivery decodes the message
  by the receiver's RPC table, as `replicaListener` does, and runs one iteration of
  `EPaxosRMWHandler.Loop`. A panic kills that replica. Recoveries go in through `instancesToRecover`,
  and execution runs the real executor. The package's message buffers (`pa`, `tpa`, ...) are swapped
  per replica, since in a deployment each process has its own.
- **Checks:** no panic; agreement (every replica commits the same command, seq, deps and base); the
  dependency invariant (of two interfering committed instances, one depends on the other); and
  execution (per key, the replicas apply the same overwrites in the same order). The last check
  stands in for the register's linearizability, since an RMW reply does not say whether its CAS
  succeeded.
- **Tests** (`recovery_test.go`; `run.sh fork|fixed|upstream DIR`, using `go test -overlay`, so the
  tree is unchanged):
  - deterministic: fault-free; a slow leader whose recovery takes the Accept branch; competing
    recoveries; a slow leader whose recovery reaches TryPreAccept (N = 4, 5); and
    `scan-below-row/scan_test.go`.
  - `TestGExplore`, a random schedule explorer:
    - up to 8 CASes on 2 keys, at random replicas;
    - links held and released, and whole replicas isolated;
    - recoveries started where a replica's executor would start them (the unknown instances of a row
      and its first uncommitted one);
    - executors run at random, and Gryff write overwrites land at single replicas;
    - then every link heals, recovery runs until every known instance commits, and the executors run.
- **The fork at N = 2, 3:** clean. 3000 and 5000 explorer runs, with every instance committed and
  executed, and no TryPreAccept ever sent. This matches the proof's `dead` branch.
- **The fork at N = 4, 5:** crashes.
  - In 1000 runs each: at N = 4, 152 runs crash at the TryPreAccept's receiver and 78 at the
    recovering replica; at N = 5, 230 and 137.
  - [`issues/gryff-epaxos-trypreaccept-crash.md`](../issues/gryff-epaxos-trypreaccept-crash.md): the
    handler registers `epaxosproto.TryPreAccept` while the run loop asserts `gryffproto.TryPreAccept`,
    so every TryPreAccept kills the replica that receives it.
  - [`issues/gryff-epaxos-trypreaccept-scan-below-row.md`](../issues/gryff-epaxos-trypreaccept-scan-below-row.md):
    `findPreAcceptConflicts` scans from `ExecedUpTo = -1` (the lab's G7).
  - Both reproduce on upstream `faea8bf`. Upstream, the explorer also finds agreement violations and
    executor panics that the fork's G-fixes already cover.
- **Behind them, with fixes applied** (`fixes.py`, F1-F12; `fork-fixes.patch` is the diff): six more
  defects, each reached by the explorer once the ones before it were fixed. All are recorded in
  `nonissues/`, because no upstream test reaches them past the first crash:
  - `wrong-buffer` (F2, the lab's G6);
  - `lower-ballot` (F5, with the lab's G8);
  - `base-refusal` (F7, F9; Gryff's base check in TryPreAccept);
  - `stale-attributes` (F10);
  - `unrecorded-conflicts` (F11; a deterministic test shows a CAS that succeeds at one replica and
    fails at another);
  - `trusts-uncommitted-deps` (F12).

  The last three break the dependency invariant, so execution order diverges. F10, F11 and F12, and
  the lab-noted F5, are in upstream's own EPaxos package too (`src/epaxos/epaxos.go`).
  - F4 and F6 (the lab's "compares with its own last TryPreAccept" and "`notInQuorum` counts the
    wrong replica") showed no harm in the explorer and are kept as hygiene.
  - The lab's "empty command in `handleTryPreAccept`" is a consequence of F10.
- **The patched TryPreAccept is still wrong:**
  - With F1-F11, a 20000-run sweep (500 steps) is clean at N = 4, and at N = 5 six runs violate
    dependencies (which led to F12).
  - With F1-F12, the same sweep still has 4 of 20000 runs at N = 5 that violate dependencies (first
    seed 508527, `GRYFF_STEPS=500`, not traced).
  - So patching the TryPreAccept path defect by defect has not converged; the alternative below
    avoids it.
  - None of these fixes changes behavior at N <= 3: the explorer at N = 2, 3 gives identical totals,
    since every fixed line is on the TryPreAccept path.
- **Found on the way:** at N = 4 and 5 the fork never commits on the fast path. The leader takes the
  slow path at its second PreAccept OK (`N/2 = 2`), before the fast quorum's third reply (`2F - 1 =
  3`), and since G18 a reply counts only while the instance is pre-accepted (`TestGNoFastPath`). So
  the `committedDeps`/`allCommitted` gate (`:1393-1409`, `:1533-1549`) is dead code at N > 3, and
  step 3 needs no fast-path recovery argument. Every commit at N = 4, 5 goes through an Accept round,
  or through recovery's Accept or TryPreAccept branch.
- **Sutra 2020** (an acceptor must report the ballot of the value it accepted, not only its
  promise): the fork's G16 (`vbal`) covers it. The explorer runs about 50 recoveries per schedule,
  many concurrent, with no agreement violation outside the TryPreAccept defects.
- **What step 3 needs:**
  - **A fork fix first,** a change to the Go under proof (the lead's call), followed by translating
    the fork again (N = 3 behavior is unchanged). Either:
    - keeping TryPreAccept: F1-F12 and whatever the remaining failures need. F9 and F12 are candidate
      rules that make most runs pass, not derived ones, and step 3's agreement proof would have to
      justify the conflict check and the base-refusal rule it ends with; or
    - the alternative below.
  - **The recommended alternative, tested:** never take the TryPreAccept branch, and restart phase 1
    instead (`fixes.py`'s `NOTPA`, one condition). That is safe because no fast commit happens at
    N = 4, 5, so a recovery that sees no accepted copy in a majority may choose fresh attributes. It
    makes every defect above unreachable (`findPreAcceptConflicts` and the TryPreAccept handlers are
    then never called). It is a one-line fork change, and step 3 then needs no TryPreAccept proof:
    its model can keep the branch `dead` at every N. With `NOTPA` alone the explorer is clean: 5000
    runs at each of N = 2, 3, 4, 5, and the 20000-run, 500-step sweep at N = 4, 5 that F1-F12 failed
    (every instance committed, no panic, no agreement, dependency or execution failure). At N = 2, 3
    its totals equal the unpatched fork's. The deterministic TryPreAccept tests fail under it only because they
    expect a TryPreAccept. What NOTPA costs is liveness only: a recovery whose candidate sits at a
    single replica re-runs phase 1.
  - **Until then,** `WellFormed` stays at `N <= 3`.

**Step 1: the register layer over n (4-7 helper-days, 1.5-2.5k lines changed). Lands alone, with
`WellFormed` unchanged.**
- Replace `median3` with an order-statistic frontier: `frontier n (st : Fin n → PTag)`, the
  `(n/2+1)`-th largest tag.
- Its law: `tagLe t (frontier st) ↔ (n/2+1) ≤ #{i | tagLe t (st i)}`. Prove it with a general
  quorum-intersection lemma for `Finset (Fin n)`: `q₁.card + q₂.card > n → (q₁ ∩ q₂).Nonempty`, with
  majorities `n/2+1` as the instance.
- Restate `Proto/{Model,InvPure,InvSteps,TagOrder}`, `PureL/{Store,L1,WRec}`, `PureLb/{L1Read,L2}`,
  `Pure/LinDefs`, `PureLc/F1` and `StartInit` over `n`.
- Instantiate at `n = 3`, where `frontier 3 = median3` (a `decide`-level lemma keeps the old
  statements as corollaries while the callers move).
- This is the frontier and intersection work Upamanyu named. It needs nothing from EPaxos, so it
  can run in parallel with epaxos's section 9 steps.

**Step 1 as done (2026-12-02, helper h76): done, `lake build Gryff` green; the step's `Fin 3`
work beyond the frontier (the invariant's three stores as `Fin 3 → _`) is left to step 2.**
- **No Mathlib, so no `Finset`.** A quorum is a decidable predicate on `Fin n`, and its size is
  `qcard n p = (List.finRange n).countP p` (`Proto/Model.lean`). The intersection lemma is
  `qcard_inter : n < qcard n p + qcard n q → ∃ i, p i ∧ q i`: on a list where no element satisfies
  both, `countP p + countP q ≤ length` (induction on the list).
- **The definition** (`Proto/Model.lean`): a replica `i` *qualifies* when a majority reach its tag,
  `n/2+1 ≤ qcard n (fun j => tagLe (st i) (st j))`; `frontier n st` is the greatest qualifying tag
  (a `foldl tagMax` over the qualifying replicas' tags, `tag0` when none: only at `n = 0`). That is
  the `(n/2+1)`-th largest tag.
- **The law** (`Proto/TagOrder.lean`, `le_frontier_iff`, for `0 < n`):
  `tagLe t (frontier n st) ↔ n/2+1 ≤ qcard n (fun i => tagLe t (st i))`.
  - Some replica qualifies: one with the least tag is reached by all `n ≥ n/2+1`.
  - (→) the frontier is a qualifying `st i`, and every replica reaching `st i` reaches `t ≤ st i`.
  - (←) among the replicas reaching `t` (a majority, so some) take one, `m`, with the least tag:
    all of them reach `st m`, so `m` qualifies, and `t ≤ st m ≤ frontier`.
- **Its corollaries over n:** `frontier_mem` (it is some replica's tag), `frontier_mono` (it grows
  when every tag grows: the law at `t := frontier st`), `frontier_le_of` (if `n - n/2` replicas are
  at most `t`, so is the frontier: else they and the majority at or above the frontier, `n+1` in
  all, share a replica, by `qcard_inter`), `frontier_const`.
- **At n = 3**, `qcard 3 p` is the sum of three indicators, and the old `median3` lemmas become
  corollaries over `st : Fin 3 → PTag` (`frontier3_mem`, `frontier3_mono`, `le_frontier3_of_two`,
  `frontier3_le_of_two`, and the pair forms `le_frontier3_of_pair`, `frontier3_le_of_pair`); the
  invariant, whose three stores are separate variables until step 2, names its frontier
  `frontier 3 (tags3 a.2 b.2 c.2)` (`tags3 a b c : Fin 3 → PTag`). `median3` is deleted.
- **Files:** `Proto/{Model,TagOrder,InvDefs,InvPure,InvSteps,Inv}`, `Pure/LinDefs`
  (`front l k = frontier 3 (fun r => (cutSt l k r).tag.toP)`), `PureL/{Store,L1,WRec}`,
  `PureLb/{L1Read,L2}`, `PureLc/F1`, `StartInit`. No statement of a top-level result changes, and
  `WellFormed` stays at 3.

**Step 2: `Fin 3` becomes `Fin n` for 2 <= n <= 3 (3-5 helper-weeks, about 4-8k lines touched).
Widens `WellFormed` to `2 <= len(d.Replicas) <= 3`.**
- Use a section variable `n` with `2 ≤ n ≤ 3` in every unit (`PureA`, `PureT`, `PureLb`, `PureLc`,
  `PureLa`, `Proto2`/`Proto2P`, `Replica2`, `N`, `H1`, `B`, `X`, the `Model` steps). Then:
  - **Indexing:** `Fin 3` becomes `Fin n`, and `[0, 1, 2]` becomes `List.finRange n`.
  - **Constants:** `NHALF := n/2`; the fast quorum is `2*(n/2)`.
  - **Three-way splits:** each `decide` split becomes an argument over `Finset`, mostly the quorum
    lemma of step 1 and "every replica" (the fast quorum is all of them at n = 2).
  - **Wire:** the ports, the listeners and the master's registry over `n` (`Proto/Wire`,
    `Rpc/Defs`, `Server/*`).
  - **Driver:** `c mod n`.
- N = 2 and N = 3 run the same Go branch (`N <= 3`, TryPreAccept dead because `(n/2+1)/2 = n/2 = 1`),
  so the EPaxos agreement argument changes only in its counting, not in its cases.
- This is the bulk of the mechanical work. `PureA`'s 461 occurrences are most of the risk: if its
  unit-AE argument leans on `decide` over three replicas, parts need rewriting rather than
  renaming.
- The top-level statement's text changes only in `WellFormed`'s Go (the deployment check) and the
  header's numbers.

**Step 2 survey (2026-12-02, helper h78).** Counts over `Gryff/Proof/gryff/` at `gryff-s1`
(`2d0ca745f0`), comments excluded: `Fin 3`; other literal `3`s; `[0, 1, 2]`/`[0, 1]` lists;
three-way splits (`fin3_cases`, `rfl | rfl | rfl`, `⟨_ | _ | _`); lemmas proved by `revert …; decide`
over replicas.

| Unit | files | `Fin 3` | other `3` | lists | 3-way splits | decide lemmas |
|---|---|---|---|---|---|---|
| `Model` | 9 | 3 | 17 | 8 | 0 | 0 |
| `Pure` | 5 | 26 | 1 | 0 | 0 | 0 |
| `PureA` | 45 | 504 | 56 | 10 | 0 | 14 |
| `PureT` | 14 | 261 | 7 | 4 | 2 | 16 |
| `PureP` | 4 | 11 | 8 | 0 | 2 | 0 |
| `PureL` | 12 | 79 | 3 | 0 | 0 | 2 |
| `PureLa` | 8 | 21 | 4 | 0 | 0 | 0 |
| `PureLb` | 24 | 153 | 8 | 0 | 5 | 1 |
| `PureLc` | 13 | 33 | 3 | 0 | 0 | 1 |
| `Proto` | 13 | 11 | 27 | 1 | 1 | 0 |
| `Proto2` | 4 | 59 | 13 | 0 | 0 | 0 |
| `Proto2P` | 12 | 133 | 7 | 2 | 7 | 1 |
| `Replica2` | 4 | 154 | 38 | 0 | 1 | 0 |
| `N` | 31 | 117 | 54 | 1 | 7 | 0 |
| `H1` | 38 | 86 | 26 | 9 | 2 | 0 |
| `H2`, `H2a`, `H2b`, `H2c`, `H2c2`, `H3` | 46 | 81 | 112 | 4 | 5 | 2 |
| `B` | 15 | 83 | 90 | 5 | 3 | 0 |
| `X` | 15 | 26 | 52 | 0 | 0 | 0 |
| `S` | 1 | 7 | 6 | 1 | 3 | 1 |
| `Server`, `Rpc`, `Client`, `Cfg`, `Start`, `StartInit`, `Names`, `examples` | 57 | 2 | 203 | 20 | 2 | 0 |

- **The thresholds do not move.** For n ∈ {2, 3} every quorum constant of the code is the same:
  majority `n/2+1 = 2`, `NHALF = n/2 = 1`, `FPQ = 2F = 2`, TryPreAccept's `(NHALF+1)/2 = 1`, the
  executed majority 2. Only the replica *lists* change: `[0, 1, 2]` loops (`Model/StepBase.lean:152,
  187`, `StepGryff.lean:174, 207, 253, 278`, `StepEpaxos.lean:129`), `peerOrder` (`n - 1` peers,
  `% n`), `numRead2Replies := 3 - len` (`StepGryff.lean:208`, becomes `n - len`), the bounds `< 3`
  (`dstOf`, `inBox`, `rowOk`, `StepExec.lean:38, 54`), `Out := kahn.Out 3`, `gNet.n := 3`, and
  `RState`'s per-row lists (`crt`, `conf`: n entries). About 20 spots in `Model`, all mechanical.
- **PureA does not lean on three replicas beyond four lemmas.** Its quorums are pairs of distinct
  replicas (`a1 ≠ a2`), which is a majority for n = 2 and n = 3 alike, and its only 3-specific
  arguments are `pigeon` (`Abstract.lean:116`), `fin3_pigeon` and `fin3_other` (`IntfDefs.lean:67,
  71`) and `others` (`Decide.lean:547`), each `revert …; decide`. All four stay true at n = 2
  (`pigeon`: two pairs of `Fin 2` are the same pair; `others`, `fin3_other`: their premises need
  three distinct replicas, so they hold vacuously). The rest of PureA's 14 decide lemmas are copies
  of `rid32`/`dstOf`/`rowOf` facts, true for any n ≤ 3. So the 504 `Fin 3`s are signatures, the
  proofs need no new argument, and a case split `n = 2 ∨ n = 3` before each `decide` proves the
  lemmas over `Fin n`. By reading (not checked in Lean), the recovery branches whose proofs name
  two distinct non-leader members (`decide_acc`, `decide_eq`: `R ≠ Y`, both `≠ L`) are unreachable
  at n = 2, since the only peer is the leader; their proofs should stay as they are, the two members'
  existence being what is vacuous there.
- **The spots that need more than renaming** (in dependency order):
  - `PureT/Basic.lean:233` `peers r = [r + 1, r + 2]` and `peerOrder_eq`/`bcast_eq` (exactly two
    sends; `r + 2 = r` in `Fin 2`): becomes `(List.range (n-1)).map (fun j => r + 1 + j)` with the
    generic broadcast lemma; its 12 uses in `PureT/{EpSteps,EpReplies}` follow.
    `PureT/StepCoord.lean:100, 422, 428` (`others`, `[0, 1, 2].mapM`) likewise.
  - **Fin numerals** `(2 : Fin n)`, `k + 2` wrap at n = 2: every literal `Fin` index (12 in `N`,
    the `⟨0|1|2, by …⟩`s) must be checked, not renamed.
  - Three-variable state: `Proto2P` (`sum3`, `traces3`, `ws3 ws0 ws1 ws2`, `fin3_cases` ×6),
    `PureLb/ExBase.lean:35` (`upd3`, `fin3_cases_lb`), `S/Mono.lean` (`finRange3`, `fin3_cases`),
    `Names.lean:55` (`trace : Fin 3 → GName`), `StartInit` (`stores0`, `lbs0`, `preds0`, `claims0`,
    `cur0` over keys 0..2): become functions or big separating conjunctions over `List.finRange n`.
  - The Go proofs (`Replica2`, `N`, `H*`, `B`, `X`): Go's loops over replicas are already proved with
    `wp_for` invariants, but their element lemmas are unrolled for 3 (`H2b/Bcast.lean:45`
    `ppo_elem`, `fin3_add`; `PreferredPeerOrder` as a 3-element list; `PeerWriters`/`Alive` of length
    3; `W64 3`/`(3 : w64)` for `R.N`, about 70 spots). Each needs the n-general element lemma (`(k + 1 + j) % n`), as
    epaxos's `cyc_peers` (`Epaxos/.../Model/State.lean`).
  - Wire and start (`Proto/Wire.lean:69` `portAddr` `k < 3`, `Rpc/Defs.lean:146`, `Server/*`'s 107
    literal 3s, `Cfg.lean`'s 37, `Start.lean`): the listeners and the master's registry over n, the
    driver's `c mod n`.
- **The n carrier: a class, as epaxos's `EpN`.** `class GrN where n : Nat; two_le : 2 ≤ n; le_three
  : n ≤ 3` and `nR [GrN] : Nat` (the Go `R.N`), with `NeZero nR`, `nR_cases : nR = 2 ∨ nR = 3`, and the
  decide lemmas proved as `have h := nR_cases; revert …; generalize nR = m at h ⊢; rcases h with rfl
  | rfl <;> decide`. As an instance argument it changes no call site: only `Fin 3` becomes `Fin nR`
  and each section gains `variable [GrN]`.
- **Order, so that each increment builds.** The model is the pivot: once `Model` is over `[GrN]`,
  every importer (about 400 files, `gNet` alone in 88) needs an instance. The transition:
  1. `GrN`, `nR` (reducible while the transition lasts), and a **temporary global instance**
     `GrN.three` declared next to the class, with `@[simp] nR_three : nR = 3 := rfl`; the decide
     lemmas' generic copies (one `rid32`/`dstOf`/`rowOf`/pigeon/others each, replacing about 12
     duplicates in `PureA`, `PureT`, `PureL`, `PureLc`).
  2. `Model` over `nR` (the 20 spots). Unconverted importers keep `Fin 3`, which is defeq to
     `Fin nR` at the global instance; the proofs that unfold the model (`inBox` 240 lines in 70
     files, `bcast` 281/48, `rowOk` 56/23, `dstOf` 48/26, `peerOrder` 10/6, `updateAttributes` 62/17,
     `mergeAttributes` 39/12) get `simp only [nR_three]` where a computation stalls. This is the
     largest single increment (estimate 2-4 helper-days).
  3. Bottom-up, unit by unit, `Fin 3` → `Fin nR` and `variable [GrN]` (the local instance takes
     precedence over the global one): `Pure` → `PureT`/`PureP` → `PureA` → `PureL`/`PureLa`/`PureLb`/
     `PureLc` → `Proto2P`/`Proto2` → `Proto` (laws, `Wire`) → `Replica` → `H1`, `H2*`, `H3` → `X`, `B`,
     `S` → `Replica2` → `N` → `Server`/`Rpc`/`Client`/`Cfg` → `StartInit`/`Start` → `examples`.
     (Directory imports are cyclic, e.g. `Proto` ↔ `Proto2`, `Replica2` ↔ `H*`: go by file, with
     `etc/importers.py`.) Each unit drops `GrN.three` from its own reasoning; the unit's callers
     still instantiate at the global instance.
  4. Remove the global instance; the deployment provides `GrN` from `len(d.Replicas)` at the top
     (`examples/gryffnet`), `WellFormed` takes `2 <= len(d.Replicas) <= 3`; make `nR` irreducible if
     `omega`/`word` time out on it (epaxos did).

**Step 2 progress (2026-12-02, helper h78, branch `gryff-s2/2026-12-02`).**
- **Done: the register invariant over n.** `invFactsCore`, `invFactsB`, `invFacts`, `bookFacts`
  (`Proto/InvDefs.lean`), `invFactsR` (`InvPure`) and `allFacts` (`InvSteps`) take the replica count
  `nr` first; the three stores `a b c` are `st : Fin nr → w64 × PTag` with `∀ i, stores.lookup i =
  some (st i)`, the frontier `frontier nr (fun i => (st i).2)`, the store keys `k < nr`. Every law of
  `InvPure`/`InvSteps` is over `nr` (`store_update_pure` takes `0 < nr`; `frontier_ge_of_two`,
  `opDone_update_pure`, `opDone_read_pure` take `nr ≤ 3`: two stores are a majority). New in
  `TagOrder`: `two_le_countP`, `two_le_qcard`, `le_frontier_of_pair`, `frontier_le_of_pair` (n ≤ 3).
  `tags3` and its four lemmas are deleted. `gryffInvBody` still uses `invFacts 3`, and `StartInit`'s
  `invFacts_init` is at 3: both move to `nR` in item 4 above.
- **The transition checked (a scratch module, not committed):** with `class GrN`, `abbrev nR`, the
  global `instance GrN.three` and `@[simp] nR_three`, an unconverted client's `Fin 3` is accepted
  where a generic definition takes `Fin nR` (`rw` with a generic lemma, `simp [def]`, `decide`,
  and `simp only [nR_three]` then `omega` all work), and `have h := nR_cases; revert …; generalize
  nR = m at h ⊢; rcases h with rfl | rfl <;> decide` proves `fin_pigeon` and `others` over
  `Fin nR`. What breaks in item 2 is `simp only [inBox, …]`/`rowOk` followed by `omega` (the atom
  `nR`): add `nR_three` to those `simp only`s (`inBox` is in 240 lines of 70 files, `rowOk` 56/23).
- **Next:** items 1 and 2 together (the class alone would be dead code): `Model/GrN.lean` (the
  class, `nR_cases`, `NeZero nR`, `GrN.three`, `nR_three`, the generic decide lemmas), imported by
  `Model/Types.lean`; then the model's 20 spots (`inBox`, `rowOk`, `dstOf`, `Out`, `peerOrder`,
  the `[0, 1, 2]` loops, `3 - len`, `RState.init`'s `crtInstance`/`conf` as `List.replicate nR`,
  `stepR`/`gStep`/`gNet`), and `lake build Gryff` to list the importers that break.

**Step 2 progress, items 1-2 done (2026-12-02, helper h80, branch `gryff-s2b/2026-12-02`).**
- **`Model/GrN.lean`:** `class GrN` (`n`, `2 ≤ n ≤ 3`), `abbrev nR`, `nR_two_le`/`nR_le_three`/
  `nR_pos`/`nR_cases`, `NeZero nR`; the replica lists `replicaNats := List.range nR`, `replicaIds`
  (their `w32`s), `peerOffsets := List.range (nR - 1)`; the **temporary** `instance GrN.three` with
  its `rfl` lemmas `nR_three`, `nR_three_int` (`((nR : Nat) : Int) = 3`, the form the model's
  bounds take), `replicaNats_three`, `replicaIds_three`, `peerOffsets_three` (all `@[simp]`), and
  `initDeps_three` (`Model/StepBase.lean`).
- **The model over `nR`** (every `Step*` file has `variable [GrN]`): `inBox`, `rowOk`, `dstOf`,
  `committedCopy`, `depR` bounded by `nR`; `Out := kahn.Out nR`; `peerOrder` = `peerOffsets.map
  ((id + 1 + i) % nR)`; `updateAttributes`/`mergeAttributes`/the uncommitted-deps check loop over
  `replicaNats`; `stepClientRead`'s and `stepWrite1Reply`'s/`stepClientWrite`'s sends over
  `replicaIds`; `numRead2Replies := N - len` (`c.numReplicas - len(replicas)`);
  `RState.init`'s `crtInstance`/`conf` are `List.replicate nR`; `startPhase1`'s deps are
  `initDeps` (`nR` times `-1`, then `0`s: found beyond the survey's list); `stepR`/`gStep` over
  `Fin nR`, `gNet.n := nR`.
- **What broke, and the transitional fixes** (about 45 places in 50 files, all marked by the names
  of the `_three` lemmas, to go when each unit is converted):
  - `omega` after unfolding a bound: `nR_three_int` added to the `simp only` (or `simp only
    [nR_three_int] at h` after `split`/`rename_i`/`of_decide_eq_true`), or the fact `have _hn3 :
    ((model.nR : Nat) : Int) = 3 := rfl` in context (also at the top of `X/SC`'s `wp_sc` and
    `X/ExecCmds`'s `wp_executeCommands`, where `word`/`omega` meet `nR` in many places).
  - `rw [dif_pos h]` with `h` at `< 3` against `< ↑nR`: `show … < (nR : Int) from h`.
  - Lemmas stated over the old literal lists (`forIn_three`, `[0, 1, 2].mapM`, `[-1, -1, -1, 0,
    0]`): `rw [replicaNats_three]`/`initDeps_three` first. `PureT`'s `tsimp`/`tsimpd` carry
    `nR_three_int`, `replicaIds_three`, `peerOffsets_three`, but **not** `nR_three` or
    `replicaNats_three`: rewriting `replicaNats` inside an `if` condition, or `nR` inside the
    types, leaves goals `split` cannot split (`PureT/Ghost`).
  - **Matchers.** A model function whose `match` scrutinizes a type mentioning `Out` now has a
    matcher with a `GrN` parameter; a module restating such a function at `GrN.three`
    (`PureA/PrepareReply`'s `prDecide`/`prMain`, `H3/Pure`'s `prMain`/`prStage2`,
    `PureA/StepRecover`'s `stepRecover'`) gets its own matcher, and `rfl` between the two fails.
    Fix: give the restating definitions `variable [GrN]`, so that they reuse the model's matchers.
    The unit conversions do this anyway.
- **Next: item 3**, the units bottom-up, each removing its transitional fixes.

**Step 2 progress, item 3 begun (2026-12-02, helper h80, same branch, head `a00b588da8`).**
- **The order is the import graph's, not the plan's unit order.** `PureT/Basic` imports
  `Pure/Agree`, which imports all of `PureA`; `Pure/Run` is below everything. A converted module
  (`variable [GrN]`) can use only converted lemmas (a lemma stated at `GrN.three` does not apply
  at the section's instance), so a file converts only after all its imports. Order (the model's
  importers, each after its imports): `Pure/Run`, `PureL/Run`, `PureA/{Decide, PrepareReply,
  Concrete, Exec, StepBase, StepSim, StepExec, StepExecuted, StepExecuteOverwrite, StepHelp,
  StepRecover, StepRmw, StepPrepare, StepPrepareReply, StepFrame, StepAccept, StepCommit,
  StepAcceptReply, StepPreAcceptFrame, StepPreAcceptCases, StepPreAccept, StepPreAcceptReplyCases,
  StepPreAcceptReply, Inv, WitDefs, IntfDefs, IntfInv, IntfFun, IntfFrame, WitShapes, WitSteps,
  IntfSteps, IntfConf, IntfSteps2, IntfSteps3, IntfSteps4, IntfQuiet, IntfStep, IntfRun, AEStep,
  AEList, AEChain}` (**done**: all of `PureA` but `WitStep`/`WitRun`), then **next** `Pure/Agree`,
  `Pure/LinDefs`, `PureL/{F4, StoreSteps, Store, Frame, …}`, `PureA/{WitStep, WitRun}`, then
  `PureL`, `PureLa`, `PureLb`, `PureT`, `PureP`, `PureLc`, ... interleaved (compute it from the
  imports: a depth-first walk of each module's `Gryff.*` imports). Non-model files with `Fin 3`:
  `PureA/Abstract` (done), `Proto/TagOrder` (the `frontier3_*` instances), `S/Mono`, `Names`.
- **Done (all `lake build Gryff`-green):** the files above; `Pure/Run` has the generic replica-id
  and broadcast lemmas every unit should use instead of its own `revert …; decide` copy:
  `ridN_toNat`, `ridN_sint`, `ridN_inj`, `dstOf_ridN`, `sendTo_ridN`, `sendPeer_ridN`, `peersN`
  (the peers `(a + 1 + i) % N`) with `peerOrder_peersN`, `mem_peersN` (`d ∈ peersN a ↔ d ≠ a`),
  `peersN_nodup`, `count_peersN`, `bcast_peersN`, `sentTo_bcastN` (one copy to each peer: this
  replaces `PureT/Basic`'s `peers`/`peerOrder_eq`/`bcast_eq` and the `fin3_add`-style element
  lemmas of `H2b/Bcast`); `Model/GrN`'s `nR_decide` decides a closed statement over `Fin nR` (revert
  its variables first) by `nR = 2 ∨ nR = 3` (`pigeon`, `others`, `fin3_pigeon`, `fin3_other`).
  Invariant fields that said 3 say `nR`: `CInv.crtLen`, `Loc`'s id and length, `MsgOk`'s rows
  `nR ≤ k`, `updAttr_deps`' rows `nR ≤ k`, `crt1_eq`.
- **Recipe per file:** `Fin 3` → `Fin nR` and `variable [GrN]` after each `namespace … open …`
  (a 30-line script did it: `/shared/tmp/zeldovich-proving-3/i76/h80/bin/conv.py`); then
  `etc/lean-check.py -a` and fix: a `revert …; decide` over replicas → the generic lemma or
  `nR_decide`; `omega`/`word` that used `a.isLt` for `a < 3` (`< 16`, `< 5`) → `have :=
  nR_le_three`; a transitional `nR_three_int` → delete it (and add `nR_le_three` if a bound is
  needed); `[0, 1, 2]` membership → `replicaNats` (`simpa [replicaNats]`); a fact of
  `RState.init` by `rfl` → `simp [RState.init, List.getD_eq_getElem?_getD, List.getElem?_replicate]`.
  A file that states facts about model functions needs `variable [GrN]` even without any `3`
  (`IntfConf`, `IntfRun`: otherwise its lemmas are at `GrN.three` and a converted importer cannot
  use them); only a file of model-free facts (`PureL/Peel`) stays without it.
  Invariant and lemma statements say `nR` where they said 3 about replicas (`nR ≤ deps.length`,
  `k < nR`, `n.1 < nR`, `confLen = nR`); deps arrays keep their 5 (`initDeps_length`,
  `nR_le_five`). `Replica/ExecModel`'s `boxList` (rows 0..2) stays at 3: the executor's filter
  is correct for N ≤ 3 (rows ≥ N hold no copy); converted users pass it `nR_le_three`.
- **Matchers again:** a restated `match` on a model value (`outsOf`'s `match stepR …`) in an
  unconverted file is not `rfl` to the converted original; prove it by `rcases stepR … with _ |
  ⟨_, _⟩ <;> rfl` (`PureLa/ExecCount`, `Proto2P/Ops`). An unconverted file whose statement says
  `Fin 3` where a converted lemma says `Fin nR` may fail to `simp`/`rw` with it: write `Fin nR` in
  the unconverted file (it elaborates at `GrN.three`; `PureLb/WPlace`).
- **Transitional fixes still in converted files: none.** The ones left (`nR_three_int`,
  `_hn3`, `replicaNats_three`, `initDeps_three`, the `rcases` for matchers) are all in unconverted
  files and go with them.

**Step 2 progress, item 3: the pure layer done (2026-12-02, helper h85, same branch, head after
this entry).** Every module of `Pure`, `PureA`, `PureT`, `PureP`, `PureL`, `PureLa`, `PureLb`,
`PureLc` (and `B/Pure`, `H2/PreAcceptModel`, `H2b/Phase1Model`, `H2c/{Commit,Accept,Leader}Model`,
`H2c2/{Exec,PAOK,PAR}Model`) has `variable [GrN]` and no `Fin 3`; `lake build Gryff` green at each
commit. The order tool: `/shared/tmp/zeldovich-proving-3/i76/h85/bin/order.py WORKTREE` lists the
unconverted modules (a `Fin 3` or the word `model`, in `Model/GrN`'s import cone) in import order,
`READY` when all their imports are converted (`skip.txt` beside it: model-free modules, `Model/Codec`,
`N/Wire{Defs,Inj,Laws}`, `H1/SortPure`, `PureLa/Count`); `bin/conv.py` is h80's plus `List.finRange 3`,
`frontier 3`, `q < 3 → ∀ hi`; `bin/step.sh N` converts the READY ones and lean-checks them.
- **What needed more than renaming** (each now generic, for the next units to use):
  - `Pure/Run`: `sendAll m` (a send to every replica, `(finRange nR).map (.send · m)`) with
    `mapM_sendTo_replicaIds` (the model's `replicaIds.mapM (sendTo · m)`), `sentTo_sendAll`,
    `replicaIds_eq` (`= (finRange nR).map rid32`), `mapM_sendTo_ridN`. The client write's and the
    Write1Reply's three sends (`stepClientWrite_spec`, `stepWrite1Reply_some`, `w1postB`) say
    `o = sendAll (.write1 m)`; a member is `List.mem_map.1 hx`; `PureL/WRec`'s `sentR_sendAll` (via
    `sentR_eq`: `sentR` is `kahn.sentTo`, proved by cases since the matchers differ).
  - `PureT/Basic`'s `peers`/`peerOrder_eq`/`peers_ne`/`bcast_eq` are `Pure/Run`'s `peersN` and
    lemmas; `PureT/StepCoord`'s `others r` is `(finRange nR).filter (· ≠ r)`,
    `mapM_sendPeer_others` proved over `replicaIds_eq`.
  - `Pure/LinDefs`: `front` is `frontier nR`, `rmwPlace` over `finRange nR`, and **`frontVal` is the
    value of the first store (`find?` over `finRange nR`) whose tag is the frontier** (it was store
    0, else 1, else 2); `PureLc/F1`'s `hFv` from `frontier_mem`, `Proto2P/Init`'s `frontVal_nil` by
    cases.
  - `PureLa/Inv`: `Tc`/`El` are sums over `finRange nR` (`sumL_nonneg`, `sumL_zero`, `sumL_le`,
    `sumL_upd`); their bounds unchanged (`≤ 3 · 2^20`, `≤ 9 · 2^21`).
  - `PureLb/ExBase`: `phCnt` is a `countP` over `finRange nR`; `cnt_le3`, `cnt_le2` (a replica not
    in the phase: `≤ nR - 1 ≤ 2`), `cnt_pos`, `cnt_two` (two members of the filter), `cnt_upd3`
    (by `cnt_upd3_list`) proved generically, their statements unchanged.
  - `PureT/Inv`'s `SI.lcrt`/`lconf`, `PureLc/Chain`'s `proj_id`: lengths `nR`; `PureP/Deps`'s
    `DB_deps0 : DB initDeps` (DB stays at rows `< 3`, which `initDeps` keeps below `SLOTS`);
    `H2b/Phase1Model`'s `sp1Deps0` and `H2/PreAcceptModel`'s `paUnc`/`paReplyCond` over
    `initDeps`/`replicaNats`; hconf premises `q < nR`; `PureLb/Steps1`'s `dstOf_eq` over `ridN_sint`.
- **Pitfall: two atoms for one term.** In an unconverted file, a term built from a converted
  lemma's statement (`Fin nR` at `GrN.three`) and the same term written locally (`Fin 3`) are
  defeq but different atoms for `omega` (`PureLb/Steps4`, `L1Read`: `(C.filter (·.2)).length`).
  Converting the file fixes it; until then `exact_mod_cast` bridges.
- **Transitional fixes left:** the `_three` lemmas in `Model/GrN.lean`/`initDeps_three` and their
  uses in unconverted files (`H*`, `B`, `N`, `X`, `Proto*`, `Replica2`); none in a converted file.
- **Next: `Proto2/InvDefs` (the only READY module), and with it the three-variable ghost state.**
  `Names.lean`'s `Proto2Names.trace : Fin 3 → GName` must be indexed over `nR`: either `trace : Nat →
  GName` used at `k.val`, or kept with a cast. The invariant's three `monoListAuthOwn (γ.s2.trace i)`
  halves (`Proto2/InvDefs.gryffInv2Body`, `Proto2P/Ghost.traces3` with `fin3_cases`/`traces3_update`,
  `Start.lean:353`) become `[∗list] k ∈ List.finRange nR, …` with a lookup/update lemma, and
  `List.range 3` (`idNode`) `List.range nR`. Then `Proto2P` (`sum3`, `ws0 ws1 ws2`), `Proto2`,
  `Proto`, `Replica2`, `N`, `H*`, `B`, `X`, `S`, `Server`/`Rpc`/`Client`/`Cfg`, `StartInit`/`Start`,
  `examples` (plan item 3's order), then item 4 (the global instance removed, `WellFormed`).

**Step 2 progress, item 3: Proto2, Proto2P, Replica2/State (2026-12-02, helper h99, branch
`gryff-s2c/2026-12-02`).** Scope (the i76 lead, after #76 7340296203): convert only what EPaxos*'s
recovery rebuild (milestone G1) will not replace: `Names`, `Proto2`, `Proto2P`, `Start` and the Go
proofs; `PureT`/`PureA` stay as they are (already converted). `WellFormed` stays at 3 (item 4 not
done: Upamanyu, #76 7338550652, 7339708466). `lake build Gryff` green at each commit.
- **Ghost names:** `Proto2Names.trace : Nat → GName` (a `Fin nR` index coerces); the invariant's
  three halves are `tracesAuth γ T := [∗list] k ∈ finRange nR, monoListAuthOwn (γ.s2.trace k) ½ (T k)`
  (`Proto2/InvDefs`, with `tracesAuth_acc`: one replica's half out, back with any `T'` equal
  elsewhere, and `tracesAuth_timeless`); `Proto2P/Ghost`'s `traces3` lemmas are
  `tracesAuth_update`/`_agree`/`_lb`, generic; the 11 destructurings of `gryffInv2Body` take one
  `Htr3` (no more re-packing). `Start` builds it with the transitional `tracesAuth_three`.
- **Predictions:** `predsSet γ := ∃ ws : Fin nR → List w64, [∗list] i ∈ finRange nR, predIdIs γ i
  (ws i)`; `preds_lookup`/`preds_get` generic (`ws3`, `fin3_cases` gone); `predsSet_intro` (three
  named predictions) moved to `Server/Deploy`, transitional. `ids_update` over `List.range nR`.
- **Converted (`[GrN]`, no `Fin 3`):** `Proto2/{InvDefs, Laws, Wire, Replica}`, all of `Proto2P`,
  `Proto/{Wire, ClientLaws}` (`portId`/`peerRole` ids `< nR`; `ClientLaws` had no `Fin 3` but states
  facts over `Label`: the order tool misses such files), `N/NetDefs`, `Replica2/State`, `S/Mono`
  (`monos_lb`/`monos_le` for any `Fin n`, by `bigSepL_mem_acc`). `Proto2/Wire`'s `rid3` is `ridOfW`
  (`% nR`). `Replica2/State`: `epaxosOwn`'s crt authorities over `finRange nR`, `crtInstance`/`conf`
  of length `nR`, `aliveList k := (finRange nR).map (· ≠ k)` (`aliveList_length`), `recoverChanP`'s
  `q < nR` (`X/Defs`' copies follow).
- **Left at 3 in `Replica2/State`, for the Go-proof pass** (each a Go value the deployment sets from
  `R.N`, so each changes with its users in `H*`/`B`/`N`/`X`/`Server`): `numReplicas`/`N ↦□ W64 3`,
  `PreferredPeerOrder` as the 3-element list (N-9), `PeerAddrList`/`delayRPC` of length 3, the
  `InstanceSpace` and `conflicts` rows (`isp`/`cfs` length 3).
- **Transitional fixes added in unconverted files** (to go with them): `N/ConnSlots` and `B/BootLem`
  rewrite `peers`/`aliveList` at `model.nR` by `decide`/`rfl`; `H2b/Bcast`, `H3/Bcast` use
  `aliveList_length, model.nR_three`; `B/Loop` adds `nR_le_three` to an `omega`.
- **Tools:** `/shared/tmp/zeldovich-proving-3/i76/h99/bin/{conv.py,order.py,lc1.sh,bg.sh}` (h85's,
  `conv.py` no longer takes `open … model (names)` for an open of `model`).
- **Next** (`order.py`): `N/StateLaws` (`dms.length = 3`, `nodup_finRange 3`), `N/SpecsDefs`,
  `N/{Register, SendMsg, Recv, Listener, Reply}`, `B/{Resolve, Step, LockBoot, Loop, Run}`,
  `Replica2/Specs`, `B/{Handler, BootLem}`, then `H*`, `X`, `Server`/`Rpc`/`Client`/`Cfg`, `StartInit`/
  `Start`. The Go literals above are best done together with `R.N` in `B/NewReplica` (where the
  replica is built) and its readers.

**Step 2 progress, item 3: the Go configuration values, N, B, X, H1 (2026-12-02, helper h105, branch
`gryff-s2d/2026-12-02`).** Same scope as h99's (`PureT`/`PureA` and the recovery handlers `H3` left as
they are; `WellFormed` at 3). `lake build Gryff` green at each commit.
- **`Replica2/State`'s Go values over `nR`:** `numReplicas`/`N ↦□ W64 nR`; `allReplicas ↦*□ replicaIds`;
  `PreferredPeerOrder ↦*□ ppoList k` (`ppoList k := (range nR).map ((k + 1 + m) % nR)`, with
  `ppoList_length` and the transitional `ppoList_three`); `PeerAddrList`, `delayRPC`, `InstanceSpace`,
  `conflicts` of length `nR`; `Replica/ExecDefs`' `euOwn` (`ExecedUpTo`) of length `nR` (it takes
  `[model.GrN]`). The `simp` lemmas `sint_W64_nR`, `sint_nat_W64_nR`, `sint_ofNat64_nR`,
  `sint_nat_ofNat64_nR`, `sint_W32_nR`, `sint_W32_sint_W64_nR` read `N` back (by `nR_decide`), and
  `sdiv_nR_two : N / 2 = NHALF`.
- **`Proto2/InvDefs`' `idSlotRes`:** its receive cursors are `[∗list] q ∈ finRange nR, rxCurTok γ q i 0`.
  They were three `Fin nR` literals `0 1 2`, which at `nR = 2` wrap (`2 = 0`): a statement wrong at
  N = 2 that h99's conversion compiled. Check other converted definitions for `Fin nR` numerals.
  `B/BootLem`'s `rxCur_split` is generic, by `finRange nR ~ i :: peers i`.
- **Converted (`[GrN]`, no `Fin 3`):** `B/{Ctor, Resolve, Step, LockBoot, Loop, Run, Handler, BootLem}`
  (`Ctor`'s `allReplicas` loop by `prefixN`; `Handler`'s `r.N` rows loop; `BootLem`'s `ppo_list` by the
  closed `ppoVal_small`), `N/{StateLaws, SpecsDefs, Register, SendMsg, Handshake, Recv, Reply, ConnLaws,
  Listener, Serve, ClientConn}`, `Replica2/Specs` (`h2Fixed`'s `PreferredPeerOrder = ppoList k`),
  `X/*` (the executor's replica loops to `r.N`; `X/Pure`'s `committedCopy_boxN`, rows `< nR`),
  `Proto/{WireDefs, WireLaws}`, `WS/Ports` (missed by the order tool: they state facts over
  `portId`/`peerRole`), all of `H1` (`replAfter`/`r2After` over `replicaIds.take`, `takeN_succ`,
  `replAfter_end`/`r2After_end` at `iv = N`; `r2Y`'s `numRead2Replies := N - len`), `H2/{Base, EpState,
  Env}` (`crt_monos_update` by `bigSepL_bupd`), `Replica2/SpecsN`, `H2a/{AttrEnv, Conf, EpAt, Equal}`
  (`attrEnv`'s `N` is `W64 nR`, `updateConflicts`' row `replica < nR`).
- **Pitfalls met:**
  - A loop on `i < N` whose condition reads `sint.Z (W64 ↑nR)`: in the body `Hif` is a `Prop` with that
    atom (`simp only [sint_W64_nR] at` it, or `sint_W32_sint_W64_nR` for `int32(N)`); where
    `wp_if_destruct` leaves `#(decide P) = #true` (`B/Handler`, `B/Ctor`), `rw [sint_W64_nR]` right after
    `wp_for` makes the condition `sint.Z j < ↑nR` and the old proof works; this did NOT work in
    `X/ExecCmds` (it changed the shape of a later inner loop): there `Hif` was usable as is.
  - `simp only [lemma]` on an Iris goal also rewrites the hypotheses in the context (they are part of
    the goal term); `rw [show nR = … ]` there rewrites every `nR`, the hypotheses' too.
  - Facts like `sint.Z (W64 ↑nR) = ↑nR` kept in the context make `simp … at *; omega` time out
    (`X/ExecCmds`): rewrite at the use instead.
  - **Kernel "application type mismatch" on an `_proof_N` auxiliary** (omega's abstracted proofs) after
    a conversion added a hypothesis (`H2b/Bcast`, `X/SC`): give the term directly
    (`Int.natCast_nonneg j` for `0 ≤ ↑j`), or keep the new hypothesis local to the `have` that uses it.
  - `simp only [sint.nat]` alone turns `sint.nat x` into `x.toInt.toNat` while other hypotheses keep
    `sint.Z x`: two atoms for omega; unfold `sint.Z` together with it.
- **Transitional fixes added in unconverted files** (marked `transitional`, to go with them):
  `H2a/H2b/H2c/H2c2` `rw [Hf.1, model.nR_three]` (epFacts' lengths are `nR`), `H2a/{UpdAttr, Merge}`'s
  loop-exit `hqv`, `H2b/Bcast`'s `ppo_elem`
  over `ppoList_three`, `H2b/Phase1`'s and `H2b/Propose`'s loop facts, `H2c*`'s `N / 2` by `sdiv_nR_two`,
  `B/Registry`, `N/WaitPeers`, `Start`'s `idSlotRes` at `[0, 1, 2]`, `B/NewReplica`'s `delayRPC` length.
- **Next** (`/shared/tmp/zeldovich-proving-3/i76/h105/bin/order.py`): `H2a/{UpdAttr, Commit, Merge,
  Reply, Results}` (`UpdAttr`'s and `Merge`'s loop exits carry a transitional `hqv` over `nR_three_int`), `H2/{Attr, InstOpen,
  PreAccept}`, `H2b/{Bcast, Phase1, Propose}`, `H2c/*`, `H2c2/*`. The real work there: the loops
  over the replicas written for three (`H2a/UpdAttr`'s `forIn_three`/`stq` and `H2a/Merge`'s
  `List.range 3` fold become a fold over `List.range q`; `H2b/Phase1`'s `depsInit`; `H2b/Bcast`'s
  broadcast loop `j ≤ 1` over `ppoList`'s first `N - 1` entries, `peersN`). Then the connection layer
  `N/{ConnDefs, WaitPeers, ConnSlots, Connect}` (`slots`/`tri` are three explicit slots; `connectRes`'s
  `nodes.length = 3` and the `List.replicate 3` peer slices go to `nR` with them), `B/{Registry,
  NewReplica}` (the `crt` names `gc0 gc1 gc2` become `nR` allocations), `Server`/`Rpc`/`Client`/`Cfg`,
  `Proto2P/Init`, `StartInit`/`Start` (remove `tracesAuth_three`, `predsSet_intro`). `H3/*` (Prepare,
  recovery) stays for G1 and keeps its transitional fixes.

**Step 2 progress, item 3: H2, H2a, H2b, H2c, H2c2 (2026-12-02, helper h113, branch
`gryff-s2e/2026-12-02`).** Same scope (`PureT`/`PureA`/`H3` left; `WellFormed` at 3). Every module of
`H2`, `H2a`, `H2b`, `H2c`, `H2c2` has `[model.GrN]` and no `Fin 3`, no `nR_three`, no transitional fix;
`lake build Gryff` green.
- **`H2a/UpdAttr`:** the model's `updateAttributes` is `foldRows (uaG …) st0 nR` then `uaH`
  (`foldRows g init n`: the row steps `g 0 … g (n-1)`, `forIn_range_rows` from Lean's `forIn` over
  `List.range n`); the loop invariant holds `rowSt g init q` (the state after `q` rows), stepped by
  `rowSt_step` and closed by `rowSt_of` (no more `forIn_three`/`stq`).
- **`H2a/Merge`:** the fold over `List.range nR` (`mergeAttributes_eq`), the loop exit at `q = nR`.
- **`H2b/Bcast`:** `bcast_eq'` is `pure.bcast_peersN` (the pending outs are
  `(pure.peersN k).map (.send · M)`); `ppo_elem k j` (`j + 2 ≤ nR`): `PreferredPeerOrder[j]` is the
  `j`-th of `peersN k`; the loop invariants `j + 2 ≤ nR` (PreAccept/Accept: `sent < N - 1`) and
  `j + 1 ≤ nR` (Commit), the exits by `List.drop_eq_nil_of_le` (`peersN_length = nR - 1`);
  `drop_cons_of_getElem?` replaces `fin3_add`; `sint_nR_sub1` reads `N - 1`. `bcFixed`'s and
  `fastPathQuorum_wp`'s `N ↦□ W64 nR`.
- **`H2b/Phase1`:** `depsInit_succ` for `j < 5`, `depsInit_nR : depsInit nR = initDeps`.
- **`H2c2`:** the `if e.R.N > 3` (committed-deps merge) and `e.R.N <= 3` gates of
  `handlePreAccept{OK,Reply}` by `nR_gt3_dec`/`nR_le3_dec` (`H2c2/Base`); `H2c/Helpers` takes
  `H2a/Reply`'s generic `sendPeer_some` instead of `H3/Pure`'s.
- **The connection layer (same helper, later commits):** `N/ConnDefs`' `slots γ k S P cs` is
  `[∗list] j ∈ finRange nR, if P j then slotOwn … else True`, `slots_acc` by
  `bigSepL_lookup_acc_impl`; generic helpers there: `finRange_getElem?_val`, `finRange_acc` (one
  element out, back with a predicate equal elsewhere), `bigSepL_congr_len` (two big seps over lists
  of one length, equal element by element), `bigSepL_exists_getD` (a per-element existential gathered
  into a list of witnesses). `N/ConnSlots`: `tri P` is `[∗list] j ∈ finRange nR, P j` (`tri_acc`,
  `tri_sep`, `tri_merge`), `peers_tri` by `bigSepL_filter_ite`, `slices_split`/`slices_join` for any N
  (`bigSepL_len_finRange`, `getD_map'`). `N/WaitPeers`: `cnt` a `countP` over `finRange nR`
  (`countP_lt_of_missing`, `countP_above` by `nR_decide`, `cnt_full`, `cnt_upd`), `cS ↦* (finRange
  nR).map cs` (`set_cs`). `Replica2/Specs.connectRes`: `nodes.length = nR`, the four peer slices
  `List.replicate nR`. `B/NewReplica`: `crt_alloc` allocates the `nR` crt authorities (`ρ.crt` the
  function `gs.getD · 0`).
- **Left, all tied to the deployment's replica count** (so with item 4, "the deployment supplies n"):
  `B/Registry` (`addrOf_mem`, `portAddr_lis_ok`: `k < 3` over the deployment's three
  `replicaAddrs`), `B/NewReplica` (the registry's `nodes.length = 3`, `hN : nN = W64 3`, the
  PreferredPeerOrder loop at 3), `Server/Deploy` (the master registry's `k < 3`, `predsSet_intro`),
  `StartInit` (`stores0`, `lbs0`, `invFacts 3`, `preds0`/`claims0`/`cur0` over keys 0..2: these become
  `List.range nR` folds, `Proto2P/Init`'s `preds0_lookup`/`cur0_lookup` then over `Fin nR`), `Start`
  (`tracesAuth_three`, `idSlotRes` at `[0, 1, 2]`), `Server`/`Rpc`/`Client`/`Cfg`,
  `Replica2/Results` (44 `Fin 3`, the per-replica linking). `H3/*` keeps its transitional fixes for
  G1 (EPaxos*).

**Step 2 progress, item 4: done, `WellFormed` takes 2 ≤ N ≤ 3 (2026-12-02, helper h120, branch
`gryff-s2f/2026-12-02`).** The global `GrN.three` and every `_three` lemma are gone; the deployment
supplies `n`: `GryffCfg` takes `[model.GrN]` and carries `cfg_nr : cfgD.replicas.length = nR`, and
`gryff_robust` builds `⟨d.replicas.length, hD.nr_two, hD.nr_le⟩`. `Deployment.WF`'s `nr_eq` is
`nr_two`/`nr_le`; Go's `WellFormed` checks `n < 2 || NReplicas < n` (`NReplicas` = 3 is now the most).
`Cfg`'s facts are over `k < nR` (`replicaAddrs`/`replicaRpcAddrs` = `(range nR).map`,
`mem_replicaAddrs`); `Server/*` (the master's `N`, slices of capacity `nR`, `deployInv` over `nR` slots,
`predsSet_of_regPreds` gathers the `nR` registered predictions), `Client/*` (`c % nR`), `Rpc/Defs`,
`Shares`, `B/{Registry,NewReplica}`, `StartInit` (`stores0`, `lbs0`, `preds0`, `claims0` folds over
`range nR`; `cur0` over `curKeys`, grouped by receiver), `Start` (`gryffLas`/`gryffWild` over `nR`,
`mono_list_alloc_halves`, `bigSepL_fupd_pers`; `gryff_start`'s server shares over `range (nR + 1)`),
`Replica2/Results`, `examples/gryffnet/{ServerSpec,ServerProof,ProgsLinked,TopLevelRobustness}`.
**H3 at n = 2 needed no new fact**: its transitional fixes went (`bcastPrepare`'s loop over
`peersN`, `sendPeer_some` over `Fin nR`, `N/2` by `sdiv_nR_two`) and every recovery proof checked
unchanged otherwise. `Server/MasterRun`'s `wp_Master_Run'` needs `maxHeartbeats 4000000` (52s).
Go evidence: `TestDeployment` (`GRYFFNET_NREP`) at N = 2 and N = 3, porcupine Ok on every run, every
operation answered; the test now kills each run's machines when the run returns (before, they lived
until the whole test ended, ~1300 processes for 200 runs). No axiom, `sorry` or premise added; the
statement's text changed only in its comments' bounds.

**Step 3: the N > 3 branch, for n ∈ {4, 5} (5-10 helper-weeks, 3-8k new lines, uncertain). Widens
`WellFormed` to `2 <= N <= 5`, the code's maximum.**
- **Model** (`Model/Step*`, about 0.5-1k lines; the Go model's proofs in `H*`/`X` follow, about
  1-2k):
  - `PreAcceptReply.CommittedDeps` on the wire and in `Model/Codec` (5 entries, as the `[5]int32`
    codec already reads).
  - The handler's `committedDeps` merge and `allCommitted` gate (`:1393-1409`, `:1533-1549`).
  - The conflict count after the first reply (`:1385`).
  - The live TryPreAccept branch: `bcastTryPreAccept`, `handleTryPreAccept`,
    `findPreAcceptConflicts`, `handleTryPreAcceptReply` (`:740-768`, `:2233-2340`). These are now
    reachable and need their `H*` proofs.
- **Agreement (`PureA`, `PureT/EpRecovery`):** a fast-path commit with a fast quorum of
  `2F` < N (at N = 5) must be recovered by any majority. This is EPaxos's recovery argument, with
  TryPreAccept and the committed-deps condition, and it is the delicate part (the epaxos example's
  N = 5 model, `examples/dsverify/epaxos`, is the closest reference: reuse its ideas, not its code).
- **Sequencing:** after epaxos's section 9 steps. Its N = 5 recovery proof and its tests are the
  experience this step needs, and step 0 must have passed first.
- **Order inside the step:** N = 5 first, since it is the stated goal (`WellFormed` could take
  `{2, 3, 5}` in between). N = 4 should follow from the same argument with `F = 2` (fast quorum = all
  4, so it is the easier case).
- **Fallback:** if the recovery argument fails at 5 because of a real bug, step 0's test is the
  issue, the fork gets a fix, and the statement stays at `2 <= N <= 3` until it is fixed.

**Not planned:** N >= 6 (the code panics, `issues/gryff-epaxos-rmw-six-replicas-panic.md`) and N = 1
(no read is ever answered; it could be added to `WellFormed` cheaply after step 2 if wanted, since it
is safe).

## 5. Summary of estimates

| Step | What | Widens `WellFormed` | Estimate |
|---|---|---|---|
| 0 | Go recovery-stress test of the fork at N = 4, 5 | no | 1-2 helper-days |
| 1 | `median3` becomes an order-statistic frontier, plus a general quorum-intersection lemma (done 2026-12-02) | no (lands alone) | 4-7 helper-days |
| 2 | `Fin 3` becomes `Fin n`, 2 <= n <= 3 | 2 <= N <= 3 | 3-5 helper-weeks |
| 3 | The N > 3 branch: committed deps, TryPreAccept, EPaxos recovery at fast quorum 2F < N | 2 <= N <= 5 (5 first) | 5-10 helper-weeks, uncertain |

Total: about 2-4 helper-months to the code's maximum. Steps 1-2 are mostly mechanical and can run in
parallel with epaxos's section 9. Step 3 is new protocol proof and follows epaxos.
