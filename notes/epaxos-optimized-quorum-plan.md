# EPaxos's optimized fast quorum with a correct recovery, in the epaxos and gryff forks: scope and plan (2026-12-02)

Upamanyu's direction (#76, comments 7338550652, 7338594935, 7338610649): restore EPaxos's optimized
fast quorum `F + floor((F+1)/2)` with a correct TryPreAccept recovery in both forks instead of
proving the de-optimized code (epaxos's `2F` fast quorum and simplified recovery; gryff at 3
replicas, TryPreAccept dead), and treat "can it be done at all" as a research question. Written by
helper h91 of track i76 before any proof work: no Lean was changed. Go evidence: the tests and
patches under `issues/`, scratch `/shared/tmp/zeldovich-proving-3/i76/h91/` (`runs/` the explorer
logs, `lit/` the papers as text).

## 0. The answer

**The optimized fast quorum can be implemented safely; EPaxos's published TryPreAccept recovery is
not the way to do it.**

- **Yes, there is a correct protocol with exactly this quorum:** EPaxos* (Ryabinin, Gotsman, Sutra,
  "Making Democracy Work: Fixing and Simplifying Egalitarian Paxos", OPODIS'25, arXiv 2511.02743).
  Its Theorem 14: f-resilient and e-fast for `n >= max(2e+f-1, 2f+1)`; with `n = 2F+1` and
  `e = ceil((F+1)/2)` the fast quorum `n - e` is `F + floor((F+1)/2)` for every F (checked: 2, 3, 5, 6
  at F = 1..4). Theorem 15 covers the thrifty variant. The proofs are on paper (App. D), against
  pseudocode (Figs. 3, 5, 6, 7), not machine-checked.
- **Its recovery replaces TryPreAccept** by a *Validate* phase that asks the recovery quorum for
  (potentially) invalidating commands without making anyone pre-accept anything, and a *Waiting*
  message that breaks wait cycles. The paper's §6 explains why it does not repair TryPreAccept
  itself: (i) the single-ballot bug (Sutra 2020) "can be easily fixed for the simple version ... with
  fast quorums of size n-1 ... fixing it for the full version ... is nontrivial": when a replica
  *tentatively pre-accepts*, it is unclear whether its accepted ballot (`abal`) moves; (ii) the tech
  report's recovery is specified only for the thrifty version, and its conditions 7(c)-(d) ("a command
  leader that must have been part of γ's fast quorum") cannot be evaluated in the non-thrifty one;
  (iii) a liveness bug: two recoveries tentatively pre-accepting different attributes block each
  other forever (App. E, n = 9).
- **No protocol-level safety counterexample to the thrifty TryPreAccept (with two ballot
  variables) is known**, and none was found here. But it has no proof either (the tech report's
  §6.2 proves only progress, Lemma 2), the published descriptions are ambiguous, and our own evidence
  says patching it does not converge: gryff's TryPreAccept with all twelve local fixes still breaks
  the dependency invariant in 9 of 1000 thrifty runs at N = 5 (§3.3), and SwiftPaxos's TryPreAccept is
  dead code with five more defects (§2.2).
- **Recommendation:** in both forks, replace the recovery by EPaxos*'s (non-thrifty fast rule: every
  reply equal to the leader's initial attributes; the leader may still send its PreAccept only to a
  fast quorum, which is message loss to the non-thrifty protocol), keep the optimized quorum, and
  prove that. It is a "correct TryPreAccept" in substance: the Validate message takes TryPreAccept's
  place (dsverify-lab's implementation reuses its RPC slot). dsverify-lab already implemented EPaxos*
  in SwiftPaxos (§2.4), tested it, and measured it at 0.98-1.16 of released SwiftPaxos's throughput
  without conflicts. If Upamanyu wants the published TryPreAccept itself kept, §5.3 says what that
  costs and why we advise against it.

No impossibility was found, so nothing was posted on #76 as a counterexample.

## 1. The protocols

**EPaxos tech report** (Moraru, Andersen, Kaminsky, CMU-PDL-13-111, §6.2), recovery of instance Q.i
by R: (1) Prepare at a higher ballot, wait for F+1 replies; (2) nobody knows Q.i: Accept a no-op;
(3) a commit seen: commit it; (4) an accepted tuple: Accept the one of the highest ballot; (5) at
least `floor((F+1)/2)` replicas pre-accepted the same tuple at the default ballot: go to 6, else
Phase 1 again; (6) send TentativePreAccept(γ, deps, seq) to the respondents that have not
pre-accepted γ; a receiver pre-accepts unless it recorded an interfering γ' with `γ ∉ deps(γ')` and
(`γ' ∉ deps` or `seq(γ') >= seq`), else NACKs with γ''s instance, leader and status; (7)(a) F+1
pre-accepts (Q counted): Accept; (b) a NACK with status committed: Phase 1; (c) a NACK for γ' ∉ deps
whose leader must have been in γ's fast quorum: Phase 1; (d) a deferred γ' whose leader must have
been in γ's fast quorum: Phase 1; (e) else defer γ and recover a conflicting command. (7' adds the
Accept-Deps variant for F >= 3.)

**Sutra 2020** ("On the correctness of Egalitarian Paxos", IPL; arXiv 1906.10917): EPaxos's TLA+
spec and Go code keep one ballot variable per instance; a replica that accepted at b and later
joined b' > b reports itself as accepted at b'. Counterexample at N = 3 (Fig. 1). Fixed in our epaxos
fork (R-VBAL, `fix_vbal_test.go`, `fix_vb_test.go`) and gryff fork (G16).

**EPaxos\*** (Figs. 3, 5): commit at ballot 0 as EPaxos, but the fast path needs `n - e` replies all
equal to the initial dependencies; recovery (Recover = Prepare, RecoverOK carries `abal`, `cmd`,
`dep`, `initDep`, `phase`): from the highest-`abal` replies commit/accept as Paxos (l. 54-55); if the
initial coordinator answered, Accept a Nop (l. 56, the optimization: it cannot have taken or take the
fast path); if at least `|Q| - e` replies pre-accepted with `dep = initDep`, send Validate(c, D) to
Q; each replica stores c as `initCmd` and returns the conflicting commands not in D that do not
depend on id (committed ones, and uncommitted ones by their initial dependencies); none: Accept
(c, D); a committed invalidating one, or `|Rmax| = |Q| - e` and one whose coordinator is outside Q:
Accept Nop (Lemma 11); else broadcast Waiting(id, |Rmax|) and wait for: an invalidating commit (Nop),
all committed and none invalidating (Accept (c, D)), a Waiting(id', k') with `k' > n-f-e` (Nop, Lemma
12), or a late RecoverOK that settles it (l. 76). No Phase 1 at a ballot above 0: recovery only
Accepts a value or a Nop, and a Nop-ed command is resubmitted by its coordinator.

**EPaxos Revisited** (Tollman, Park, Ousterhout, NSDI'21) was not checked here (no copy fetched); the
OPODIS'25 paper is the later and more specific source on recovery.

## 2. epaxos (SwiftPaxos)

### 2.1 What the fork (`71d99d4`) changed from upstream `35c6936`

The fork is dsverify-lab's run `epaxos-e1nogs-1` (`notes/dsv-epaxos.md`, "What changed against the
lab"): `epaxos/epaxos.go` +200 lines net (412 changed lines), `defs.go`, `exec.go`, `replica`, `state`.
Each fix has a regression test `fix_*_test.go` in `examples/dsverify/epaxos/{epaxos,replica,state}`
that fails on the fork's parent commit (the tests say "on the parent ..."). By kind:

| kind | fixes (test) |
|---|---|
| recovery safety (Paxos) | single ballot variable: own reply's vbal (`fix_vbal`), `PrepareReply.VBallot` not marshaled (`fix_vb`); fresh recovery ballot (`fix_bal`); promises respected by the leader (`fix_lead`) and by a recovery (`fix_prom`, the model prover's G1); an Accept rejection is not a vote (`fix_arep`); a committed reply decides recovery (`fix_prep`); Accept carries the command (`fix_acc`); executed status not copied (`fix_final`); committed is final (`fix_final`) |
| dependencies | leader's row merged / covered (`fix_row`, `fix_row2`, `fix_row3`); batch deps (`fix_e3`); SCAN ranges (`fix_scan`, the lab's S1) |
| the fast quorum | **R-FQ** (`fix_fq`): fast path on `2F - 1` replies (`fastQuorumReplies`) instead of `F + (F+1)/2 - 1`, because the recovery is the simplified one |
| execution | SCC order deterministic (`fix_e2`); data race run loop/executor (`fix_e1`) |
| robustness | row capacity (`fix_cap`); ballot overflow (`fix_ovf`); PreAcceptReply unmarshal (`fix_pareply`), command unmarshal errors (`fix_unm`); `handlePreAccept`'s instance index (`fix_rowcmd`, unreachable, documents a verification workaround) |
| translation only | `SLEEP_TIME_NS` an integer (`fix_sleepconst`), local `varint`, `hex`, `formatint` (replace library calls) |

**Only R-FQ is a de-optimization**; the rest are bug fixes or translation workarounds, and none
touches TryPreAccept (dead upstream, §2.2). R-FQ fixes a demonstrated upstream bug
(dsverify-lab's D2 review, `kits/epaxos-net/dev/d2-review/review_fq_test.go`), now
[`issues/epaxos-optimized-fast-quorum-recovery-diverges.md`](../issues/epaxos-optimized-fast-quorum-recovery-diverges.md),
reproduced on `35c6936` today: with the fast quorum 3 of 5 and the simplified recovery, a fast commit
is recovered by a new Phase 1 with other dependencies, and the store diverges (`k1 = "z"` at replica
0, `"a"` elsewhere). The fix chose the `2F` quorum over repairing TryPreAccept, which the user
accepted at the time (2026-11-14, `notes/epaxos-net.md`, "D2"); Upamanyu now asks for the other
branch.

The other recovery tests were run against the fork's parent commits, not upstream; whether each also
reproduces on `35c6936` was not checked here. Helper h93 is reducing upstream's N = 3 recovery
failures (40-60% of h88's explorer runs at `35c6936`: a fixed recovery ballot per replica, the
recovering replica reporting its own state at the new ballot, no leader guard in the reply handlers;
`/shared/tmp/zeldovich-proving-3/i76/h88/`) to a minimal upstream issue: a known upstream problem,
not duplicated here. On the fork at N = 3, the slow path lowers the promise (`inst.bal = lb.ballot`,
`epaxos.go:1056,1089`): `issues/epaxos-three-replicas-slow-path-lowers-promise.md` (branch
`epaxos-f2/2026-12-02` @ `38f2a5a943`), a real agreement violation, fixed by `inst.bal =
lb.lastTriedBallot`. EPaxos* removes that line altogether (its recovery runs no Phase 1 above ballot
0; dsverify-lab's patch 0002 deletes both assignments).

### 2.2 Upstream's TryPreAccept

Dead: `handlePrepareReply`'s sub-case 4 (TryPreAccept) has sub-case 3's condition
(`epaxos.go:1269-1272`). Enabling it is not enough (dsverify-lab's D2 review, by reading):
`handleTryPreAccept` never sets `vbal`; `confStatus` is always NONE; `possibleQuorum` is never
initialized for the round; `notInQuorum` counts `possibleQuorum[tpar.AcceptorId]` for every q; the
deferral map (`deferMap`) is a package global, unsynchronized and never resumed. And step 7(c)-(d)'s
"must have been in γ's fast quorum" is implemented only through `possibleQuorum`, which is
meaningless for a non-thrifty leader and is not the thrifty leader's actual quorum either. These are
defects of dead code: recorded here, no issue filed.

### 2.3 What a correct recovery is, step by step against the tech report

EPaxos* keeps steps 1-4 (Paxos), with two variables (`bal`, `abal` = our `vbal`). It replaces step 5's
threshold `floor((F+1)/2)` by `|Q| - e` replies with `dep = initDep` (the same number at `|Q| = F+1`,
`n = 2F+1`: `F + 1 - ceil((F+1)/2) = floor((F+1)/2)`), plus l. 56 (the initial coordinator answered:
Nop; our fork's sub-case 5 runs Phase 1 there instead). Step 6's TentativePreAccept becomes Validate:
the receiver *does not pre-accept*, it records the payload as `initCmd` (so later conflicting commands
depend on id, which is what step 6's side effect was for) and reports invalidating commands (step 6's
NACK condition without the `seq` clause, dependencies only). Step 7(a) ("F+1 pre-accepts") becomes
"no invalidating command" (l. 63); 7(b) is l. 65's first disjunct; 7(c) is l. 65's second disjunct
(Lemma 11: with exactly `|Q| - e` copies every replica outside Q is in the fast quorum, so a
coordinator outside Q must be); 7(d)-(e) (defer and recover the other) become the wait (l. 68-79) with
Waiting(id, k) and `k > n-f-e` (Lemma 12; needs `n >= 7` to occur). The `seq` attribute: EPaxos* has no
seq; SwiftPaxos's (seq, deps) pair is "D" (dsverify-lab's choice, `notes/epaxos-star.md`, design
point 1), with union the pointwise max and equality including seq.

### 2.4 dsverify-lab's EPaxos* in SwiftPaxos (2026-11-15, unverified)

`/shared/dsverify-lab/notes/epaxos-star.md` and `notes/epaxos-star-net.md`; patch series
`/shared/dsverify-lab/notes/epaxos-star-patches/0001-0010` (+ `kits/epaxos-star-net`'s 0011
`SetThrifty`), on epaxos-net-2's final fork `e7c8041` (not `71d99d4`; a rebase onto the final verified
fork was measured on 2026-11-20, its source is not in the lab repo). About +1.4k/-0.8k lines of
`epaxos/` (0002 alone rewrites 1200 lines of `epaxos.go`), +1.1k lines of tests: Validate,
ValidateOK, Waiting messages (TryPreAccept's RPC slots), `initCmds/initSeq/initDeps`, the wait as an
event-driven fixpoint (`checkWaiting`), Nop = `state.NOOP()` with resubmission, the fast quorum
`config.FastQuorum` (default the optimized `n - e`), the coordinator's timeout taking the slow path
(liveness), the executor recovering dependencies it never heard of (liveness). Tests: every scenario
of the paper (Fig. 4/Example 6, Lemma 11, the waits, App. E, Sutra 2020) as deterministic tests, a
mutation check (each of 9 mutations caught), a randomized simulation (1000 runs, n = 3, 5, 7, every
valid e, crashes, loss, premature suspicions; agreement, Visibility, execution order, porcupine):
no safety violation. Its "open question for the proof": a Nop is not registered as conflicting with
later commands (believed harmless: the paper uses `Nop ▷◁ c'` only in Lemmas 9 and 11). Not
implemented: App. B's thrifty recovery (so the fast rule is the non-thrifty one: thrifty sending only
loses messages, which the non-thrifty protocol tolerates).

## 3. gryff

### 3.1 The configuration question

Gryff's EPaxos RMW handler already has the optimized quorum: `fastPathQuorum()` is `F + (F+1)/2`
when thrifty, `2F` otherwise (`epaxosrmwhandler.go:1226` at `faea8bf`), and Gryff's NSDI'20
experiments run thrifty (`experiments/nsdi20/*.json`: `server_thrifty: true`, 3 and 5 replicas). Our
deployment runs non-thrifty (`gryffnet.go`, as the server's default flag). So "restoring the optimized
quorum" in gryff means **turning thrifty on**, which also changes N = 3: the fast path ignores the
first reply's equality (the thrifty rule, `(N <= 3 && !Thrifty) || preAcceptOKs > 1`), and recovery's
Accept branch no longer needs PREACCEPTED_EQ (`Thrifty || EQ`). The harness has the knob now:
`GRYFF_THRIFTY=1` (`issues/gryff-epaxos-trypreaccept-crash/cluster_test.go`); `TestGNoFastPath` fails
under it on the fork (the leader fast-commits at N = 4 and 5), as expected.

### 3.2 Crash fixes against upstream, and the logic bugs on upstream with them

`issues/gryff-epaxos-trypreaccept-crash/upstream-crash-fixes.patch`: F1 (register
`gryffproto.TryPreAccept`), F2 (send `&tpa`), F3 (scan from `ExecedUpTo + 1`), 6 changed lines on
`faea8bf`; with it `TestGTryPreAccept` and `TestGTryPreAcceptAfterDependency` pass on upstream. `run.sh
upstream DIR` now takes `FIXES` (fixes.py applied to upstream's handler; `F11u` is F11 for upstream's
text) and `GRYFF_THRIFTY`. With F1 and F3 alone, `TestGTryPreAccept` crashes at the wrong buffer, so
F2 belongs to the crash set. Explorer (`TestGExplore`, 1000 runs per cell; failures by kind;
`runs/cascade.txt`):

| upstream + fixes | N = 4 | N = 5 | thrifty N = 4 | thrifty N = 5 |
|---|---|---|---|---|
| F1,F3 | wrong-buffer 84+45, base-refusal 388, other 482 | wrong-buffer 158+108, base-refusal 382, other 351 | wrong-buffer 173+36, base 305, nil-inst 293+29, other 164 | wrong-buffer 354+43, base 160, nil-inst 298+82, other 63 |
| F1,F2,F3 | base-refusal 687, stale-attr 18, other 295 | base-refusal 737, stale-attr 36, other 227 | base 861, nil-inst 20, stale-attr 2, other 117 | base 716, nil-inst 253, other 31 |
| + F7,F9 | stale-attr 36, other 964 | stale-attr 82, other 918 | nil-inst 32, stale-attr 10, other 958 | nil-inst 557, stale-attr 3, other 439 |
| every fix | other: agreement 351, panics 648 | agreement 276, panics 724 | agreement 339, dependency 1, panics 660 | agreement 363, panics 634 |
| NOTPA alone | agreement 246, panics 754 | agreement 163, panics 837 | agreement 205, panics 795 | agreement 404, panics 595 |

"Other" is upstream's non-TryPreAccept recovery and execution bugs (panics at `:2181`/`:2187`
`completeRMWWriter`, `epaxos-exec.go:139`, `:1599`, `:1286`, and agreement violations), which the
lab's G-fixes remove in our fork: they occur at the same rates with TryPreAccept disabled (`NOTPA`).
So on upstream only the TryPreAccept *crashes* can be attributed, and each is now an issue with a
seed or a deterministic test, on upstream with only the fixes of the crashes before it:
`issues/gryff-epaxos-trypreaccept-wrong-buffer.md` (F1,F3), `-base-refusal.md` (F1,F2,F3),
`-stale-attributes.md` (F1,F2,F3,F7,F9; its empty-command crash), `-nil-instance.md` (new, split from
the lower-ballot nonissue: the lab's G8, frequent when thrifty). The logic defects (lower-ballot,
unrecorded-conflicts, trusts-uncommitted-deps, and stale-attributes' dependency violation) stay
nonissues: on upstream they drown in its other agreement failures, and `TestGTryPreAcceptRecordsConflicts`
passes on upstream + F1,F2,F3 (upstream takes another path through that schedule). On our fork,
which carries the G-fixes (`runs/cascade-fork.txt`):

| fork + fixes | N = 4 | N = 5 | thrifty N = 4 | thrifty N = 5 |
|---|---|---|---|---|
| F1,F3 | 108 crashes | 209 crashes | 279 crashes, agreement 1 | 598 crashes, agreement 1 |
| F1,F2,F3 | 213 crashes | 314 crashes | 358 crashes, agreement 1 | 684 crashes, dependency 1 |
| + F7,F9 | 6 crashes | 12 crashes, dependency 1 | agreement 1 | 255 crashes, dependency 6, agreement 2 |
| + F5 | 7 crashes | 11 crashes, dependency 1 | agreement 1 | dependency 15, agreement 3 |
| + F10 | clean | clean | agreement 1 | dependency 15, agreement 3 |
| + F11 | clean | clean | agreement 1 | dependency 6, agreement 3 |
| F1-F12 (all) | clean | clean | agreement 1 | dependency 9, agreement 2 |
| NOTPA alone | clean | clean | agreement 1 | agreement 7 |

### 3.3 What the fast path adds

Non-thrifty, the fork with F1-F12 (or NOTPA) is clean, because no RMW commits on the fast path at N =
4, 5 (G18, §4). Thrifty, the fast path is back, and:
- **A fast-path bug independent of TryPreAccept**: the thrifty fast path counts a reply with an
  *older* base as equal (`mergeAttributes` plus `pareply.Base.T.GreaterThan(inst.Base.T)`), so the
  leader fast-commits with two replies that differ in their base, while a recovery that sees both
  copies (correctly) concludes no fast commit and runs Phase 1: the RMW is committed with two values.
  `TestGThriftyFastPathOlderBase` (N = 4, deterministic, new) on the fork; explorer seed 74, under
  every fix set and NOTPA. Upstream fails the same test with another agreement violation, untraced:
  [`nonissues/gryff-epaxos-thrifty-fast-path-older-base.md`](../nonissues/gryff-epaxos-thrifty-fast-path-older-base.md).
- **TryPreAccept with all twelve fixes still breaks the dependency invariant**: 9 of 1000 thrifty runs
  at N = 5 (first seed 10; `GRYFF_THRIFTY=1 GRYFF_N=5 GRYFF_SEED=10 RUN=TestGSeed run.sh fixed`:
  0.0 and 2.1 interfere, committed with neither in the other's deps; trace `runs/seed10.txt`, not
  reduced). With NOTPA these become agreement violations (the fast path without any recovery for
  it). This is the strongest evidence that the patched TryPreAccept is not a correct protocol yet; we
  did not determine whether it fails at a step of the tech report or at a gryff deviation (Gryff's
  base check in TryPreAccept, F9's restart, the seq clause).

### 3.4 The proposed fixes, against the tech report

| fix | defect | tech report |
|---|---|---|
| F1 register the type | crash | (implementation) |
| F2 send `&tpa` | wrong message | step 6 sends (γ, deps, seq) of Q.i |
| F3 scan from `ExecedUpTo+1` | crash | (implementation) |
| F4 compare with arguments | wrong comparison | step 6's conflict test is on the TPA's tuple |
| F5 return after refusing a lower ballot; reply with the message's ballot | promise broken; nil instance | step 1's ballots: a replica takes no part in a lower ballot |
| F6 `notInQuorum` over q | miscount | 7(c)-(d)'s quorum reasoning |
| F7, F9 refusal for a newer base | crash; then restart Phase 1 | not in EPaxos: Gryff's base. **Unjustified with the fast path on**: a refusal for a base is not a step-7 case |
| F10 send the candidate | unchecked value accepted | steps 6/7(a) are about the same tuple |
| F11 record the pre-accepted copy (`updateConflicts`) | later commands miss it | step 6: the receiver *pre-accepts* (it then counts as having recorded γ) |
| F12 trust a dependency only if committed | an accepted dependency is replaced | step 6's conflict test reads the receiver's recorded attributes, which may not be final; the report does not say. EPaxos*'s Validate uses initial dependencies for uncommitted commands (l. 86), which are final |

F9 and F12 are the two that are not read off the report; with both, thrifty still fails (§3.3).

## 4. G18 in the gryff fork

Upstream's `handlePreAcceptReply` keeps counting replies after the leader has sent its Accept
(status ACCEPTED), "because we're still waiting for a fast path quorum" (its comment). Non-thrifty at
N = 4, 5 the slow path fires at reply `N/2 = 2`, before the fast quorum's `2F - 1 = 3`; each later
reply either fast-commits or, if the merge changed, **sends a second Accept with other attributes
at the same ballot** (two values per ballot: the lab's G18, a real Paxos violation). The fork's fix
counts a reply only while PRE-ACCEPTED: a bug fix, but broader than needed, since it also drops the
late fast commit, which is safe (a fast commit needs all counted replies equal, so the Accept already
sent carried the same value). The minimal fix: an ACCEPTED leader counts a late reply only toward
the fast path, and never re-Accepts. Restoring the fast path above 3 replicas takes either that, or
thrifty (`F + (F+1)/2 - 1 = 2 = N/2` at N = 4, 5: the fast and slow thresholds coincide, so G18 costs
nothing; verified: `TestGNoFastPath` fails, i.e. the fast path runs, with `GRYFF_THRIFTY=1`). Either
way the fast path at N >= 4 needs the optimized recovery: NOTPA is safe only without it (§3.3).

## 5. Plan and cost

### 5.1 The route (recommended): EPaxos* recovery in both forks

**epaxos.**
1. Go (2-3 helper-days): port dsverify-lab's series 0001-0011 onto `71d99d4` (the lab did it once;
   redo, keeping 0002's removal of `inst.bal = lb.ballot`), `config.FastQuorum` fixed to the optimized
   `n - e` in our deployment (or a `WellFormed`-checked choice), our `fix_*` tests adapted (the lab
   adapted five), its scenario tests and simulation, h88's explorer at N = 3, 5, 7 over it, the
   deployment test; retranslate (`etc/goose.py --project epaxos`; the lab's goose run translated every
   new function).
2. Model (the critical path): the recovery part of `Model/` is rewritten (HPrepare, HPrepReply,
   HRecover, RecPhase1, RecAccept, RecCommit(New), Decide, HDecide, NoneRec, Safe: about 10k of the
   31k lines); the commit path changes in its fast rule (equal to `initDeps`), `initCmd/initDeps`, and
   loses recovery's Phase 1 above ballot 0 (which removes the N = 3 lowered-promise case and §9.6's
   redesign). New: Validate/ValidateOK/Waiting steps, the invalidation sets, Nop and resubmission, the
   wait. The invariants: Agreement as Paxos with `abal` (the model has `vbal`), the fast path's
   recoverability from `n - e`, and Visibility (Invariant 2) through Lemmas 9, 11, 12 and App. D's
   Lemmas 19-20. Estimate 12-20k lines new or rewritten, 5-8 helper-weeks.
3. Iris (2-4 helper-weeks, 6-10k lines): `HandlePrepareReply.lean` (1846 lines) rewritten; new
   handlers `handleValidate`, `handleValidateOK`, `handleWaiting`, `checkWaiting`/`endWait` (a
   fixpoint that mutates what it iterates over), `invalidating` (a scan of every row past D);
   marshaling of three new messages and the changed PrepareReply; `HandleTPA.lean` goes.
4. Total: 20-30k lines, 8-12 helper-weeks; it subsumes §9 step 2 and 3 of `epaxos-plain-plan.md`
   for F's range, since EPaxos* is stated for every (n, f, e) and the lab's code handles any N (the
   `allCommitted` gate survives in 0002 and still needs its step-3 argument, or removal: EPaxos* does
   not need it).

**gryff.**
1. Go (3-5 helper-days): the same recovery in `epaxosrmwhandler.go` (its EPaxos is a copy with
   Gryff's base), thrifty on, the base made part of D (fast rule: every reply's (seq, deps, base) equal
   to the leader's initial ones, which also fixes §3.3's older-base bug), G18 kept; explorer and
   deterministic tests (the lab's EPaxos* scenarios rewritten for RMWs). **Open design question**:
   Gryff's base check in TryPreAccept (a newer write at the receiver) has no EPaxos* counterpart;
   Validate must say what a replica that has seen a newer write reports, and the RMW's linearizability
   argument (Gryff's carstamps) must cover a recovered RMW whose base is older than a write that
   completed meanwhile. Gryff's paper argues recovery only by reference to EPaxos.
2. Proof: gryff's model (`PureT` 4.4k lines of EPaxos steps and recovery, `PureA` 13.7k of agreement,
   at `Fin 3`) gets the same recovery and invariants; best done after the general-N step 2 of
   `gryff-general-plan.md` (Fin 3 → Fin n), since the optimized quorum only differs from 2F at N >= 4.
   Estimate 15-25k lines, 8-12 helper-weeks, plus the base question.

### 5.2 Order relative to epaxos's F-generalization

Steps 1 (N = 5, 7) landed on the de-optimized code. Recommended: **do not continue steps 2-4 on the
de-optimized code**. Step 2 (N = 3) is blocked on a fork fix anyway (the lowered promise), and the
recovery whose N = 3 arguments §9.5-9.6 found missing is exactly the part EPaxos* replaces; step 3's
`allCommitted` work is in the commit path and survives. Keep `epaxos_robust` (N = 5, 7) as landed,
port EPaxos* on a branch, and rebuild the Model's recovery for general (n, f, e) once; the F-generic
counting lemmas of step 1 (`ar_chosen`, quorum intersections, `EpN`) carry over. If a proof of N = 3
is wanted sooner, the one-line fix (`inst.bal = lb.lastTriedBallot`) plus §9.6's (1)-(2) is the
cheaper interim, but it is work on code the plan then replaces.

### 5.3 If the published TryPreAccept must be kept

Then the work is research before proof: fix the ballot ambiguity (does a tentative pre-accept set
`vbal`?), make 7(c)-(d) decidable (thrifty only: the leader's fast quorum must be recorded and
reported, as EPaxos* App. B does with `initDep` and `notOK`), fix the App. E livelock, and find the
cause of §3.3's residual failures; then a proof with no published argument to follow (the tech report
proves only progress). We would expect it to converge on EPaxos*'s Validate anyway, and estimate it at
least 1.5x §5.1.

## 6. Open questions and next steps

- Trace and reduce gryff's thrifty seed 10 (all F1-F12): a step of the tech report, or a gryff
  deviation? (`runs/seed10.txt`.)
- Trace upstream's failure of `TestGThriftyFastPathOlderBase` and move the nonissue to `issues/`.
- Whether the other recovery fixes of `71d99d4` reproduce on `35c6936` (after h93's reduction).
- Gryff's base under EPaxos*'s Validate (§5.1).
- EPaxos Revisited (NSDI'21): check what it says on recovery.
- Before any Lean: Upamanyu's choice between §5.1 (EPaxos*) and §5.3 (TryPreAccept as published).
