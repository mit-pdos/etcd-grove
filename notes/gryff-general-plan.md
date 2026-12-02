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
| 1 | `median3` becomes an order-statistic frontier, plus a general quorum-intersection lemma | no (lands alone) | 4-7 helper-days |
| 2 | `Fin 3` becomes `Fin n`, 2 <= n <= 3 | 2 <= N <= 3 | 3-5 helper-weeks |
| 3 | The N > 3 branch: committed deps, TryPreAccept, EPaxos recovery at fast quorum 2F < N | 2 <= N <= 5 (5 first) | 5-10 helper-weeks, uncertain |

Total: about 2-4 helper-months to the code's maximum. Steps 1-2 are mostly mechanical and can run in
parallel with epaxos's section 9. Step 3 is new protocol proof and follows epaxos.
