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
  **Decided 2026-12-02: §5.1, route (A)** (#76, 7339708466); the staged plan is §7.

## 7. Staged plan (approved route A)

*Written 2026-12-02 by helper h97 of i76, after Upamanyu approved (A) (#76, 7339708466: "I want a
fixed up epaxos implementation, and then a full proof of it"). Plan only: no Go or Lean changed.*

The rules this plan keeps: every fork change is justified by a failing test (upstream where the bug is
upstream's); the fixed fork passes the Go evidence gate before any model is rewritten; the proof is
for general N and rebuilds recovery once; epaxos's F-generalization on the old recovery (§9.3 steps
2-4 of `epaxos-plain-plan.md`) stops; `epaxos_robust` (N = 5, 7) stays on `lean` until a milestone
replaces it.

### 7.1 Where the new code and proof live (so that every milestone can land)

The epaxos fork is not a separate repository: `etc/goose.py`'s project `epaxos` translates
`examples/dsverify/epaxos` (dsverify-lab's `71d99d4` plus our driver, `repo=None`). Patching it in place
would break `epaxos_robust` until the whole proof is redone, so nothing could land in between.
Proposed instead, as `RaftWitness/` did:

- **Go**: `examples/dsverify/epaxos-star`, a copy of `examples/dsverify/epaxos`, made in one commit with
  no changes. The EPaxos* patches then go on top, one commit each, so the series reads as a diff
  against the verified fork. It keeps the same Go module path. Project `epaxos-star` in `etc/goose.py`.
- **Lean**: the part `EpaxosStar/` (`{Code,GeneratedProof,Spec,Proof}`). It declares the same names as
  `Epaxos/`, so nothing outside it imports it (`RaftWitness`'s rule). The modules recovery does not
  touch (driver, `replica`, `master`, `NetRpc`, the executor, the client path) start as copies of
  `Epaxos/`'s, made by `etc/copy-part.py` (as `RaftNoAx/`), and become the part's own once they
  change. Trust base: `etc/tcb-collections/epaxos-star.txt`.
- **The swap (M3)**: once `EpaxosStar/` proves the top level, `Epaxos/` and
  `examples/dsverify/epaxos` are deleted, as in the raft retarget's R6. The project `epaxos` then
  points at the EPaxos* tree. Whether the part is renamed back to `Epaxos/` is decided then: the
  rename is mechanical, but every module name changes.
- **gryff**: the same pattern (`examples/dsverify/gryff-star`, part `GryffStar/`), with one difference:
  where gryff's general-N work (§7.5) has already landed, the copy starts from it.

### 7.2 Milestones

| | what | lands | the landed theorem after it | Lean lines | helper-days |
|---|---|---|---|---|---|
| **M0** | epaxos fork: EPaxos* patches + Go evidence gate | Go series, tests, issues, the `EpaxosStar/` translation | none new; `epaxos_robust` (N = 5, 7, old fork) unchanged | 0 hand-written (translation generated) | 4-6 |
| **M1** | EPaxos* model: state, steps, the invariant *stated*; paper-to-model map | `EpaxosStar/.../Model/{State,Msg,Sys,InvDefs}` + `inv_init` + scenario replays | `inv_init` and replays only (a check that the model is not vacuous: it reaches a Validate, a Waiting, a Nop) | 3-5k | 6-10 |
| **M2** | the model's invariant proved, every valid (n, f, e) | `EpaxosStar/.../Model/Proof/*`, `Results` | **`epaxosStar_model_safe`**: every reachable state of the EPaxos* model of the fork satisfies Agreement (App. D Inv. 1), Visibility (Inv. 2) and the execution invariants, for all n, f, e with `n ≥ max(2e+f-1, 2f+1)`. Pure Lean, about the model only. As far as we know, the first machine-checked proof of EPaxos* (the paper's App. D is on paper; dsverify-lab never verified its port) | 12-18k new or rewritten | 25-40 |
| **M3** | the code refines the model; top level | `EpaxosStar/` Iris proofs, driver, `TopLevelRobustness`; swap (§7.1) | **`epaxos_robust` over the EPaxos\* fork, N ∈ {5, 7}, with the optimized fast quorum** `F + ⌊(F+1)/2⌋` (3 of 5, 5 of 7). Replaces the old theorem; the statement's text is the same apart from its header (which protocol, which quorum) | 6-10k | 15-25 |
| **M4** | every odd N | `EpN` widened, `WellFormed` | `epaxos_robust` for every odd N from 1 to 2^31 - 1 (`epaxos-plain-plan.md` §9.1's range) | 1.5-3k | 5-10 |
| **G0** | gryff fork: EPaxos* recovery in `epaxosrmwhandler.go`, the base in D; Go gate | Go series, tests, issues | none new; `gryff_robust` (N = 3) unchanged | 0 | 8-15 |
| **G1** | gryff over its EPaxos* fork at N = 3 (2 and 3 if gryff's step 2 has landed) | `GryffStar/`; swap | `gryff_robust` over the EPaxos* gryff fork, N = 3 (or 2 ≤ N ≤ 3) | 10-15k | 25-40 |
| **G2** | gryff at N = 4, 5 (the optimized quorum differs from 2F only from N = 4 on) | `GryffStar/` | `gryff_robust`, 2 ≤ N ≤ 5 (1 ≤ N ≤ 5 if N = 1 comes along) | 4-8k | 15-25 |

**Totals.** epaxos: 22-36k Lean lines, 50-90 helper-days (10-18 helper-weeks). That is more than §5.1's
8-12 helper-weeks, because M0 and M4 are counted here. gryff: 15-25k lines, 50-80 helper-days. These
are estimates of new protocol proof, and this project's earlier estimates of that kind ran over.
§9.3's step 2 was estimated at 200-500 lines, 1 day; it ended in a redesign and a fork bug (§9.5-9.7).
Treat the upper ends as likely, and budget one round of "an invariant is false of the code: a fork
fix, then a re-proof" inside M2 and one inside G1.

### 7.3 epaxos, milestone by milestone

**M0: the EPaxos* fork and its evidence.** The starting point is dsverify-lab's series
(`/shared/dsverify-lab/notes/epaxos-star-patches/0001-0010`, plus 0011 `SetThrifty`). It is re-derived
and re-tested, not trusted: it was written against `e7c8041`, not `71d99d4`, and the source of its
rebase onto the final verified fork is not in the lab repository (§2.4). Each patch is checked hunk by
hunk against the paper's pseudocode and the fork's `fix_*` tests. The patches:

| patch | from the lab | justified by (a test that fails without it) |
|---|---|---|
| E1 messages: Validate, ValidateOK, Waiting; RecoverOK (PrepareReply) carries `initSeq/initDeps` | 0001 | none by itself: infrastructure for E2. Lab test `TestStarMessagesRoundTrip` |
| E2 EPaxos*'s commit path and recovery: Phase 1 above ballot 0 and the dead TryPreAccept go; `initCmd/initDeps` recorded; Validate stores the payload; the wait; Nop resubmission through `committedHere` | 0002, 0007, 0010 | **`issues/epaxos-optimized-fast-quorum-recovery-diverges`** (upstream `35c6936`; with the quorum at 3 of 5, the fork with R-FQ reverted must fail it too, which shows the fork's recovery is what needs changing). **`issues/epaxos-three-replicas-slow-path-lowers-promise`** (`inst.bal = lb.ballot` is gone with Phase 1 above 0; shown on the fork only, §9.7). Sutra 2020's single ballot (`fix_vbal`, `fix_vb`; lab's `TestStarTwoBallotVariables`). TryPreAccept is dead upstream (§2.2), so no upstream test fails *in* it |
| E3 fast quorum `n - e`, e defaulting to EPaxos*'s optimum (`config.FastQuorum`) | 0003 | the same issue test, now passing at 3 of 5 (lab's `TestStarFastPathRecoverableWithOptimizedQuorum`); `fix_fq` keeps passing at 2F, which the configuration still allows |
| E4 the coordinator's timeout takes the slow path | 0008 | liveness only, with no upstream safety test. Kept only if `TestDeployment` without it fails to answer clients (the lab's simulation: 114 Nops for 10 operations with one silent crash). Otherwise dropped, which means less code to verify |
| E5 committed deps raise `crtInstance` | 0006 | liveness; the same rule as E4 |
| E6 executor's recovery stagger | 0004 | liveness; the same rule as E4 |

The tests come with them: the lab's scenario tests (0005: Fig. 4/Example 6, Lemma 11, each wait exit,
App. E, two ballot variables) and its randomized simulation (0009). Our `fix_*` tests are adapted where
the protocol changed, as the lab adapted five.

**The Go evidence gate**, before any Lean (each result goes in this note and is reviewed by a helper
who did not write the patches):
- every `fix_*` test, the lab's scenarios and its mutation check (each of the 9 mutations is caught),
  `go test -race`;
- h88's and h93's explorers (`issues/epaxos-three-replicas-slow-path-lowers-promise/explore_test.go`,
  `issues/epaxos-own-instance-recovery-loses-put/explore_test.go`), adapted to the new messages, at
  N = 3, 5, 7 and every valid e, with 0 violations. Size: §9.7 used 400k runs at N = 3; at least that
  at N = 3, and 100k each at 5 and 7;
- `TestDeployment` at N = 3, 5, 7 (`EPAXOSNET_REPLICAS`, from the epaxos-f2 harness), at least 10 runs
  each, porcupine `Ok`, every operation answered; also 1 and 9 if the harness takes them, as evidence
  for M4;
- **a concordance table**: each line of Figs. 3 and 5 (and 8, for E4-E6) mapped to the Go function
  and line, and each departure listed with the reason it is safe (the lab's design points 1-12, §2.4:
  vector deps, `abal` as the normalized `vbal`, the commit precondition, Nop as `state.NOOP()` not
  registered as conflicting, the wait's case order, recovery start). Figs. 6 and 7 (the thrifty
  variant, App. B) are **not** implemented. The table says so and why SwiftPaxos's thrifty *sending*
  (PreAccept to `n-e-1` peers) is safe under the non-thrifty fast rule: it is message loss, which
  the non-thrifty protocol tolerates. Reconcile the line numbers: the lab's commits number Fig. 5
  from 1 (arXiv v3); the text in `h91/lit/epaxosstar.txt` numbers it 28-87;
- optional, if cheap: TLC on the paper artifact's `EPaxosCommitWithRecovery.tla` at n = 3, 5. The lab
  did not run it.

Then `etc/goose.py --project epaxos-star` translates it into `EpaxosStar/`, and the gates must pass
(the lab's goose run translated every new function, with no closures or float constants left).

**M1: the model, stated.** The existing model is 31k lines (`Epaxos/.../Model/`). What happens to it:
- **Rewritten (about 10k lines today)**: recovery: `Proof/{HPrepare (1.4k), HPrepReply (0.8k),
  HRecover (1.5k), RecPhase1 (1.3k), RecAccept (1.0k), RecCommit (0.7k), RecCommitNew (1.2k), Decide
  (0.6k), HDecide (1.0k), NoneRec (0.4k), Safe (0.3k), G1Replay}`. `RecPhase1` goes altogether (no
  Phase 1 above ballot 0).
- **Changed, in the fast rule and for the new fields**: `State.lean` (`hPreAcceptReply`'s fast rule
  becomes "every counted reply equal to `initDeps`"; `InstRec` gains `initCmd/initSeq/initDeps`, the
  bookkeeping its wait sets; new `hValidate`, `hValidateOK`, `hWaiting`, the `checkWaiting` fixpoint as
  one step), `Msg.lean` (TryPreAccept's two constructors become Validate, ValidateOK, Waiting), `Sys.lean`,
  `InvDefs.lean` (the fast-path conjuncts `fastReplies`, `fastLive`, `noPA`, `fastBlocked`, `safePh`
  replaced; see the map below), `Proof/{HPreAccept (2.2k), HPARFast, HPARSlow, HPARBase, FastPath,
  LbCount, HAccept (1.7k), HCommit (1.6k)}`.
- **Framing only**: the execution and client conjuncts (`InvExec`, `Exec*`, `HPropose`, `Kv*`).
  Their statements are unchanged, but every new step needs their frame lemmas.
- `EpN` gains `e` (`n - e` the fast quorum, with the validity condition), so that one model covers
  every valid (n, f, e). The deployment fixes e at the optimum. A `WellFormed`-checked fast quorum
  field (the lab's kit chose it at random, to cover both 2F and the optimum) costs little later.

**The paper's App. D invariants on the model** (Fig. 9, Props. 17-18, Lemmas 9, 11, 12), as far as can
be mapped before writing it:

| App. D | the model today | after M1 |
|---|---|---|
| Inv. 1 Agreement | `Inv.agreement` | kept (Nop is the value `state.NOOP()`) |
| Inv. 2 Visibility | `Inv.depsCover` | kept. To check: that `interfere` excludes the Nop pairs the paper excludes |
| Inv. 3 one pre-accept per process | `Inv.reports`' "one pre-accept value per (replica, instance, ballot)" | per instance (pre-accept only at ballot 0) |
| Inv. 4 accepted/committed is stable | `Inv.reports`' status conjuncts, `stGe` monotonicity | kept |
| Inv. 5 `abal > 0 ⇒` accepted or committed | (implicit in `Inv.ballots`) | new conjunct on `vbal` |
| Inv. 6 after pre-accept or Validate, `cmd` is c or Nop | `Inv.oneProposal`, `votesFollowProposals` | new: `initCmd` records, the Validate store |
| Inv. 7 fast path ⇒ line 57 holds only for D | `fastReplies`, `fastLive`, `noPA`, `fastBlocked`, `FastPath.fast_agree` | replaced by a count of `initDeps`-equal pre-accepts in any recovery quorum |
| Inv. 8 two PreAcceptOKs of conflicting payloads: one in the other's deps | `Inv.attrsCover`, `Inv.witnesses` | kept, extended to Validate's recorded payload |
| Inv. 9a/b slow-chosen at b ⇒ later Accepts and Commits equal | `Inv.chosenSafe`, `Inv.safe` (`safeAcc`, `blocked`) | kept; `safePh` goes (no Phase 1 above 0) |
| Inv. 10 fast commit ⇒ every Accept and Commit equal | `chosenSafe`'s fast branch, `Decide.decide_safe` | rewritten: through Validate's result, Lemma 11 (line 65's second disjunct) and Lemma 12 (Waiting `k > n-f-e`) |
| Props. 17-18 an accepted or committed value is a quorum's union, or a recovery Accept (l. 64/73) | `Inv.decidedChosen`, `Inv.witnesses` | refined with the recovery-Accept branch |
| Lemma 9 Validate finds the invalidating commands | none (TryPreAccept dead) | new conjuncts on ValidateOK messages and the `invalidating` scan |
| Lemmas 19-20 execution | `InvExec`, `Inv.execOrder` | kept (a Nop is never executed) |

**M2: the model proved.** Three helpers can split it, merging only in `InvDefs.lean`, which is frozen
at the end of M1:
- (a) the Paxos part: Inv. 4, 5, 9, Agreement;
- (b) the fast path and Validate: Inv. 6, 7, 10, Lemmas 9, 11, 12;
- (c) Visibility (Inv. 8, 2, Props. 17-18) and the framing of the unchanged conjuncts.

It is landable on its own: a pure theorem in the part's `Results`, with `#print axioms` (Lean's three
only). Step 1's F-generic counting lemmas (`ar_chosen`, the quorum intersections, `slow_wit`/
`slow_sup`) carry over, and its `EpN` class is the base.

**M3: the code.** The Iris side (`EpaxosStar/.../epaxos/`):
- `HandlePrepareReply.lean` (1.8k lines) and its helpers (`PRModel`, `PRDecide`, `RecModel`,
  `RecInst`, `RecHelpers`) are rewritten;
- new: `handleValidate`, `handleValidateOK`, `handleWaiting`, `checkWaiting`/`endWait` (a fixpoint
  that mutates what it iterates over), `invalidating` (a scan of every row past D), and
  `committedHere`;
- `HandlePreAcceptReply` gets the new fast rule; `HandleTPA.lean` goes;
- the codec of the three new messages and the changed PrepareReply (`NetRpc/CodecProof`,
  `Interface/Marshal`, the RPC table);
- `GhostDeliver` and `HandlersLink`;
- the driver copied (unchanged unless E4-E6 change the run loop).

The codec part can start right after M0. The handlers can start after M1, against the model's steps:
the invariant laws they use are statements, which M2 proves. The top level links once M2 lands.
Then comes the swap (§7.1).

**M4: every odd N.** `EpN`'s bounds go (`2 ≤ f ≤ 3` and `nR_cases`, which is used for division
arithmetic, are replaced by general lemmas: §9.4's experience with `word` over a symbolic `nR` applies).
- N = 3 no longer has the lowered-promise problem (§9.6-9.7): EPaxos* has no Phase 1 above ballot 0.
- N = 1 has e = 0 (the fast quorum is the leader alone).
- N ≥ 9 keeps upstream's `allCommitted` gate on the fast path (lab's 0002 keeps it). Under EPaxos*
  it only makes the fast path rarer, so it costs the loop's Iris proof (§9.3 step 3's code part,
  200-400 lines) and no invariant.
- The Go side: `MinReplicas = 1`, `MaxReplicas` as §9.1, and `TestDeployment` at N = 1, 3, 9.

### 7.4 gryff, milestone by milestone

**G0: the gryff fork.** The same recovery goes into `epaxosrmwhandler.go`, whose EPaxos is a copy of
the original with Gryff's base added. D is `(seq, deps, base)`. The fast rule is EPaxos*'s non-thrifty
one (every reply equal to the initial attributes, base included), and the leader keeps sending
thrifty. G18's fix is kept. The patches and what justifies each:
- Γ1, TryPreAccept replaced by Validate/ValidateOK/Waiting: the upstream issues
  `issues/gryff-epaxos-trypreaccept-{crash,wrong-buffer,base-refusal,stale-attributes,nil-instance,scan-below-row}`
  (upstream `faea8bf`, each after only the crash fixes before it), plus §3.3's residual failures (all
  twelve local fixes, thrifty N = 5, seed 10).
- Γ2, the fast rule: `nonissues/gryff-epaxos-thrifty-fast-path-older-base` (`TestGThriftyFastPathOlderBase`;
  per §6, trace upstream's failure first and move it to `issues/`).
- Γ3, the optimized quorum with thrifty sending: `TestGNoFastPath` under `GRYFF_THRIFTY=1`.
- Γ4, **the base under Validate** (answered in §9: safe at N <= 4, not at N = 5 with e = 2): a design question, not a port (§5.1). What does a replica that has
  seen a newer write report? Gryff's carstamp argument must also cover a recovered RMW whose base is
  older than a write that completed meanwhile. First a Go scenario test of exactly that, then the
  design. If no clean design is found, the fallback is EPaxos*'s *baseline* protocol (Theorem 10) with
  e = 1, i.e. fast quorum n - 1. It is valid for n ≥ f + 3 with n ≥ 2f + 1 (N = 4, 5), so gryff gets a
  correct recovery without the optimized quorum. That is not what Upamanyu asked for, so it goes back
  to him first.

Gate: `TestGExplore` at N = 2-5, thrifty and not, at least 1000 runs per cell with 0 failures (today's
tables, §3.2-3.3, are the baseline to beat); `TestDeployment` at N = 3, 4, 5; the concordance table
against Figs. 3 and 5, with Gryff's base as a listed departure.

**G1 and G2: the proof.** Gryff's model is `Gryff/Proof/gryff/`:
- `PureT`, 4.4k lines: EPaxos steps and recovery; recovery is rebuilt there, as in M1-M2;
- `PureA`, 13.7k lines: agreement; its recovery part is rewritten;
- `Model`, 2.5k lines: the steps.

The epaxos M2 proof is the design to follow (gryff's model is a separate codebase, so its lemmas carry
over as arguments, not as Lean). G1's first task is to measure how much of `PureA` is recovery: that
is unknown today, and it is the biggest uncertainty in the gryff estimate.

**Interaction with `gryff-general-plan.md`.** Step 2 (`Fin 3` → `Fin n`, 2 ≤ n ≤ 3) is in progress
(h78, h80). Its register, `Proto` and `PureL*` layers survive route (A); converting `PureT`/`PureA`'s
recovery would be thrown away. Recommended: step 2 goes on for the layers recovery does not touch, and
pauses before `PureT`/`PureA` until G1. Step 3 (N > 3 on the TryPreAccept recovery) is replaced by G2.

### 7.5 Reuse from the epaxos-f2 branch

`origin/epaxos-f2/2026-12-02` (h68, h71, h88):
- **On `lean` already, and the base of everything above**: step 1's EpN generalization (the commits
  from `75dcfaa341` on: `EpN`, the F-generic counting lemmas, `nR` through the Iris proofs) and the
  branch's findings and tests (landed by h93: the lowered-promise issue with its explorer, the
  thrifty-off nonissue, §9.5-9.7 as text).
- **Its own WIP (`045ad8751c`, does not build) is N = 3-specific and mostly obsolete under EPaxos\***:
  `paOne`, `paCap`, the first-reply fast and slow paths, the floor `max 1 (2F-1)` in `fastReplies`,
  `nonleaders`/`three_le_of_nonleader`. All of these serve the old fast rule (counted replies agreeing
  with each other) and the old recovery's sub-cases 3-6, which EPaxos* replaces.
- **What to take from the WIP, by hand, in M0 and M4**:
  - the Go harness: `EPAXOSNET_REPLICAS` in `epaxosnet_test.go`, `MinReplicas = 1`, and what N = 1
    expects (no answers);
  - `EpN` with the wider `f` range and the four-way `nR_cases`/`fR_cases`, as a pattern for M4;
  - the lessons of §9.4's notes on symbolic `nR` (`word` blowups, `sintZ_nR`).
- The branch is h68's. It can be deleted once the lead agrees nothing more is needed from it.

### 7.6 Risks

1. **The paper's proof is on paper, and our code is not its pseudocode.** App. D omits the proofs of
   Invs. 3-6 ("easily follow"). The lab's port departs in vector deps, seq, the commit precondition
   (`Ballot ≥ bal` with committed final), the wait's case order, late RecoverOKs and recovery start.
   Any of these can make an invariant false of the code mid-M2, as §9.6 did. Mitigation: M1's map,
   M0's concordance table, and one re-proof round budgeted.
2. **The Nop question** (the lab's open question, §2.4): a replica that learns an instance only as a
   Nop does not register it as conflicting. This is believed harmless (the paper uses `Nop ⋈ c'` only
   in Lemmas 9 and 11), but if Lemma 9's model version needs it, it means a fork change (with a test)
   during M2.
3. **`checkWaiting`/`endWait`** mutate the bookkeeping they iterate over, and `invalidating` scans
   every instance past D: costly Iris loop invariants. Waiting is never exercised by the deployment
   (the lab's coverage: 0%), only by the scenario tests, so the code proof is its main check.
4. **Build cost**: the model is the critical path of every rebuild (31k lines; §9.4 recorded
   `word`/`omega` over a symbolic `nR` reaching 377 GB). A model split along M2's three parts helps
   parallel helpers.
5. **Fallback for epaxos** if Lemmas 11-12 (the lines only the optimized protocol has) resist: the
   baseline EPaxos* (Theorem 10) with e = 1 (2F) at N ≥ 5. This gives a correct recovery at today's
   quorum, which is less than what was approved, so it goes back to Upamanyu first.
6. **gryff's base** (G0's Γ4) may have no clean answer; the fallback is in §7.4. *Settled 2026-12-02 (§9): at N = 5 it has none with e = 2; N = 3, 4 are safe.*
7. **Estimates**: see §7.2.

### 7.7 Order and parallelism

- **Critical path**: M0 → M1 → M2 → M3 → M4 for epaxos, then G1 → G2.
- M0 and G0 run in parallel (separate forks, Go only, no VM builds needed beyond the translation's
  gate).
- M1 can start once E1/E2's message and state shapes are fixed (inside M0).
- M2: three helpers, as in §7.3.
- M3's codec runs alongside M1-M2; its handlers alongside M2, against the step definitions.
- G1 after M2, for the design.
- gryff's step 2 goes on, in the layers recovery does not touch.

Calendar, with three helpers on epaxos: M0 about 1 week, M1 1-2, M2 3-5, M3 2-3 after M2, M4 1-2:
**about 8-13 weeks to all odd N**. gryff, with two helpers starting G0 now: G1 lands about 4-8 weeks
after M2, G2 3-5 weeks later.

## 8. M0 done: the EPaxos* fork and its Go evidence (2026-12-02)

*Helper h100 of i76, branch `epaxos-star-m0/2026-12-02`. Go only: no Lean, no translation (the goose
project `epaxos-star` and the part `EpaxosStar/` are M1's first step, below).*

### 8.1 The series (`examples/dsverify/epaxos-star`, on `b816b84553`, the unchanged copy)

Each commit message cites the figure lines it implements (the paper's numbering: Fig. 3 l. 8-42,
Fig. 5 l. 43-87, Fig. 8 l. 88-94; §7.3's "28-87" was a slip). dsverify-lab's patches were applied and
then checked hunk by hunk against Figs. 3 and 5; two changes came out of that (E2 below).

| commit | what | justified by |
|---|---|---|
| copy | `examples/dsverify/epaxos` byte for byte, same module path, its own `go.mod`/`go.work` as the original | — |
| E3a | `config.FastQuorum`, `configureQuorums`, `fastFailuresFor`; default e = 1 (the old 2F): no behaviour change | infrastructure for the next test (split from the lab's 0003) |
| tests | the issue tests, failing at this commit: `TestOptimizedFastQuorumRecovery{Agreement,DivergentState}` at 3 of 5 (the fork with R-FQ undone: 0.0 committed with deps `[-1 ...]` and `[0 -1 -1 0 -1]`), `TestThreeReplicasSlowPathPromise` (bal 4 < vbal 8), `TestThreeReplicasStaleAcceptAfterLoweredPromise` (stores `["c" "c" "d"]`) | `issues/epaxos-optimized-fast-quorum-recovery-diverges`, `issues/epaxos-three-replicas-slow-path-lowers-promise` |
| E1 | Validate, ValidateOK, Waiting; RecoverOK with InitSeq/InitDeps (lab 0001 unchanged) | infrastructure; `TestStarMessagesRoundTrip` |
| E2 | Fig. 3's commit path and Fig. 5's recovery (lab 0002 + 0007, the paper's fast rule l. 22) | the four tests above now pass; `fix_vbal`/`fix_vb` (Sutra 2020) still pass |
| E3 | default e = min(f, floor((n-f+1)/2)): F + floor((F+1)/2) at n = 2F+1 | the issue tests at the default; `TestStarFastPathRecoverableWithOptimizedQuorum`; `TestStarQuorumSizes` |
| tests | the lab's paper scenarios (0005, 0010) | Fig. 4/Ex. 6, Lemma 11, each wait exit, App. E, Sutra 2020, Validate's store |
| tests | `TestStarExplore` (below) | the gate |
| comments | lab's per-figure numbering renumbered to the paper's | — |
| driver | `MinReplicas = 3`; `EPAXOSNET_REPLICAS` picks N for `TestDeployment` | §7.3's gate at N = 3 (the lowered promise is gone with Phase 1 above 0) |

**E2's changes to the lab's 0002**, from the check against Fig. 5: (1) the coordinator receives its own
Waiting (l. 68 sends "to all", self-addressed messages are delivered at once), so that its other
recoveries waiting on the instance see it at l. 74; the lab sent it to the others only (a liveness
restriction, not unsafe). (2) the quorums are E3a's n - f, n - e (the lab's 0002 had N/2+1 and e = 1,
the same at the default). Nothing else in 0002 was found to depart from the pseudocode beyond the
departures listed in §8.3.

**Dropped from the lab's series**: the liveness patches E4 (0008, the coordinator's timeout takes the
slow path), E5 (0006, committed deps raise `crtInstance`), E6 (0004, the executor's staggered recovery
grace): `TestDeployment` answers every operation without them (§8.2). The lab's randomized
simulation (0009) is not taken either: it needs E4's timeout and an execution counter added to
`exec.go` (instrumentation in the verified code); the explorer below covers what it checked except the
per-pair execution order (it checks the final stores instead) and porcupine (which `TestDeployment`
checks). 0011 (`SetThrifty`) is a kit knob, not needed (the driver runs thrifty, as before).

### 8.2 The gate

- **Package tests** (`go test ./epaxos ./replica ./state ./master`): pass, 54 tests in `epaxos` (one
  skipped: it runs only under `-race`); `go test -race` passes too.
- **Explorer** (`TestStarExplore`, adapted from h88's and h93's: FIFO links, proposals of puts, gets and
  scans on 1-2 keys, resubmissions, recoveries anywhere at any time, failure-detector flips, losses;
  agreement and Visibility after every step; then heal, execute, and compare the stores; e drawn per
  run among the valid ones). **0 violations, 0 stuck runs**:

  | N | runs | steps | losses | e per run | instances committed and executed (Nops) |
  |---|---|---|---|---|---|
  | 3 | 400,000 | 300 | half the runs | 0: 199,938, 1: 200,062 | 2,192,335 (665,709) |
  | 3 | 100,000 | 600 | every run | 0, 1 | 597,244 (211,172) |
  | 3 | 100,000 | 300 | none, no flips | 0, 1 | 531,166 (142,923) |
  | 5 | 100,000 | 300 | half | 0, 1, 2 (~33k each) | 570,144 (196,648) |
  | 5 | 50,000 | 600, one key | every run | 0, 1, 2 | 297,885 (111,482) |
  | 7 | 100,000 | 300 | half | 0, 1, 2 (~33k each) | 597,925 (220,341) |
  | 7 | 50,000 | 600, one key | every run | 0, 1, 2 | 303,408 (117,449) |

  (At N = 7, e = 3 is not valid: 7 < 2·3 + 3 - 1.) Sanity: with the fast quorum one too small the same
  explorer finds 175 (N = 3) and 292 (N = 5) violations in 2000 runs.
- **Mutation check** (each in a scratch copy, then the package's tests and 3000 explorer runs at N = 3, 5,
  7): all 11 caught. Validate skipped (9 scenario tests; explorer 75 at N = 5, 18 at N = 7); l. 56
  removed (7 tests); Lemma 11's disjunct removed (`TestStarLemma11`); l. 70 removed
  (`TestStarWaitInvalidatingCommit`; explorer 3, 1); l. 72 removed (2 tests); l. 74 removed
  (`TestStarWaitingAbort`); l. 76 removed (the two late-RecoverOK tests); one ballot variable
  (`TestStarTwoBallotVariables`, `TestPrepareReplyCarriesVBallot`; explorer 14, 1, 0); the thrifty
  fast rule (explorer 207, 50, 7); fast quorum one too small (14 tests; explorer 269, 425, 64); Validate
  not storing the payload (`TestStarValidateStoresPayload`). The explorer alone misses six of them
  (the paper's lines that only rare schedules reach); the scenarios cover those.
- **`TestDeployment`** without E4-E6 (`EPAXOSNET_REPLICAS`, 10 runs each, 3 at a time): N = 3: 10 of 10
  runs, 136 of 136 operations answered, porcupine Ok; N = 5: 10 of 10, 124 of 124; N = 7: 9 runs passed
  (126 answered) and one did not end. More N = 7 runs (`TestDeploymentRun`, 1 or 3 at a time): 103 of
  107 passed (every operation answered, porcupine Ok); the 4 others never ended, each in porcupine's
  check, not in the system: with the history recorded (a scratch copy of the test with porcupine under a
  40 s timeout, 45 runs), the 2 that timed out had every operation answered (22 and 18) and are
  linearizable (checked offline by a memoized search, `/shared/tmp/zeldovich-proving-3/i76/h100/tools/
  lincheck.py`). Porcupine's search over this model is exponential on some concurrent histories because
  the model's `Equal` is always false (no caching; `model.go` says why): a harness problem of the old
  driver too, not of EPaxos*. So E4-E6 are not needed for `TestDeployment` and are dropped. For M3 the
  driver test may want porcupine's timeout (an Unknown result reported, not waited on).

### 8.3 Concordance: the paper's lines and the Go (`examples/dsverify/epaxos-star/epaxos/epaxos.go`)

| paper | Go | notes |
|---|---|---|
| Fig. 3 l. 8-10 submit | `handlePropose`, `startPhase1`, `bcastPreAccept` | D = `updateAttributes` over the conflicts map (an over-approximation of `{id' : cmd[id'] ⋈ c}`) |
| l. 11-18 PreAccept | `handlePreAccept`; the coordinator's own in `startPhase1` | pre: the message's ballot is the initial one, `bal` initial, status NONE; no reply otherwise |
| l. 19-25 PreAcceptOK | `handlePreAcceptReply` | pre: `inst.bal` = the initial ballot (l. 20's bal[id] = 0); fast: every vote so far = initDep and n - e - 1 of them (and upstream's `allCommitted` gate for N > 7); slow: a quorum and a differing vote or every PreAccept answered |
| l. 26-33 Accept | `handleAccept` | also registers the payload for later deps (l. 30's cmd used by l. 16) |
| l. 34-36 AcceptOK | `handleAcceptReply` | own vote counted: `acceptOKs + 1 >= n - f` |
| l. 37-42 Commit | `handleCommit`, `committedHere` | pre `b >= bal` (departure 3) |
| Fig. 5 l. 43-45 recover | `startRecoveryForInstance`, `nextBallot`, `bcastPrepare` | joins its ballot and answers itself |
| l. 46-49 Recover | `handlePrepare`, `recoverOK` | pre `bal < b`; no reply otherwise |
| l. 50-51 | `handlePrepareReply`, `recoveryLB` | Q = the first n - f distinct acceptors |
| l. 52-56, 80 | `recoverFromQuorum` | abal = `vbal` with every initial ballot as 0 |
| l. 57-60 | `recoverFromQuorum` | R by `isPreAccepted` and (seq, deps) = (initSeq, initDeps); Validate to Q, own ValidateOK at once |
| l. 61-68 | `handleValidateOK`, `addInvalidating` | I kept with the highest reported status |
| l. 69-79 wait | `checkWaiting`, `endWait`, `handleWaiting` | event-driven, cases in the order 76, 70, 72, 74; `waitingK` the largest k received |
| l. 81-87 Validate | `handleValidate`, `validateHere`, `invalidating` | ValidateOK to the coordinator only (only it reads it) |
| Fig. 8 l. 88-90 | `executeCommands` → `instancesToRecover` | no Ω: each replica's executor recovers after `COMMIT_GRACE_PERIOD` (liveness only) |
| l. 91-92 | `committedHere` | the initial coordinator resubmits a proposal committed as a Nop |
| l. 93-94 TryRecover | — | not implemented |
| Figs. 6-7 (thrifty variant, App. B) | — | not implemented: the leader still *sends* thriftily (PreAccept to n - e - 1 peers, Accept to n - f - 1), which is message loss to the non-thrifty protocol it runs (its fast rule is l. 22's, not Fig. 6's) |

**Departures**, each a restriction of the paper's behaviours or an encoding of its state:
1. D is SwiftPaxos's (seq, deps) with vector deps (q.i ∈ D iff i <= deps[q], the executor's reading);
   union is the pointwise max, equality compares seq too; "id' ∉ D" (l. 86) scans each row past
   deps[q]. Extra dependencies only add edges (Visibility needs one).
2. abal is `vbal`, with every initial ballot (below N, or -1) read as 0; recovery ballots are >= N.
3. Commit is taken at `b >= bal[id]` (the paper: `= b`), and a committed instance is final (an Accept
   or Commit never overwrites it; the paper lets a higher Accept overwrite it with the same value).
   Safe by Agreement (every Commit carries the decided value); the proof must use that invariant here.
4. Nop is `state.NOOP()` (deps all -1, seq 0) and is not registered in the conflicts map (the paper:
   Nop ⋈ every command). The open question of §7.6 risk 2 stands: a replica that learns an instance only
   as a Nop does not make later commands depend on it. (Answered by the review, §8.5: safe, given the monotone conflicts
   map; M1's invariant is stated there.)
5. The fast path takes Q = every vote received so far (the paper lets the coordinator pick any Q).
6. The recovery quorum Q is exactly the first n - f distinct RecoverOKs; later ones (same ballot) serve
   l. 76 only.
7. The wait's cases are tried in a fixed order (the paper's are a nondeterministic choice).
8. No NACKs: a message whose precondition fails is dropped.

### 8.4 What M1 needs from M0

- **The translation**: a goose project `epaxos-star` in `etc/goose.py` with `local` =
  `examples/dsverify/epaxos-star` and root `EpaxosStar`, otherwise the `epaxos` project's
  configuration (the same `lean_roots` with `github.com/imdea-software/swiftpaxos-epaxos=EpaxosStar`,
  packages, `std_models`, `module_models`); `etc/gen-init.py`'s part inits; `lakefile.toml`'s lean_lib
  for the part. The lab's goose run translated every new function (no closures, no float constants).
  The Go module path is the old one, so `EpaxosStar/`'s module names are `Epaxos/`'s under another
  root, and nothing outside the part may import it.
- **Tooling with two copies of one Go module**: `etc/exit-check.py` now resolves a module path that
  two `examples/` directories declare to the one `etc/goose.py` translates (`local`); once
  `epaxos-star` is a project too, both are, and the check must tell them apart by the part
  (`TopLevelDefs.lean`'s root): to do in M1. `etc/gates.sh` checks the copy's net/rpc codec
  (`rpcgen.py --check`), as the original's.
- **The model's shapes** (M1 can start from them): `Instance` gains `initCmds`, `initSeq`, `initDeps`,
  `waitingK`; `LeaderBookkeeping` gains `allEqual`, `preparing`/`validating`/`waiting`, `qSize`,
  `rmax`, `validateOKs`/`nValidateOKs`, `inv{Replica,Instance,Status}`; `Replica` gains `quorumF`,
  `fastE`, `waitingRecoveries`; the messages Validate, ValidateOK, Waiting (TryPreAccept's RPC slots) and
  PrepareReply's InitSeq/InitDeps.
- **The deployment**: `WellFormed` now takes N = 3, 5, 7 (`MinReplicas` 3); `epaxos_robust`'s
  statement for the new part is M3's to write.

### 8.5 Review (h104) and the gate it led to (2026-12-02)

*Review: helper h104 of i76, independent, at `13a3b78ba5`; the record is
`notes/epaxos-star-m0-review.md` (its divergence table, attacks and mutation check in full). Gate
additions: helper h106, test-only (no change to a non-test file of `examples/dsverify/epaxos-star`).*

**Verdict: SOUND with caveats.** No safety bug: the handlers match Figs. 3 and 5 line by line up to the
encodings and restrictions of §8.3, each checked against App. D's proof; about 900,000 adversarial runs
(crash-stop, non-FIFO links, race-focused schedules, N = 3 to 9) found no violation. §8.3's departure 4
(Nop not registered as conflicting with everything) is safe: App. D uses "Nop ⋈ every command" only with
Inv. 6, and in Go a process that pre-accepted or validated c keeps c's registration in the monotone
conflicts map, so later conflicting commands still depend on the instance.

**The caveats, and what was done:**
1. **Gate gap at l. 74** (`k' > n - f - e`, the line that separates the optimized protocol from the
   baseline): two unsafe mutants passed the whole package, `MU` (abort on any Waiting, the baseline's
   rule) and `MA` (`>=`). **Fixed**: the review's scenario `TestH104WaitingThreshold` (N = 5, e = 2: both
   mutants commit 0.0 as a Nop at p1 after p0 committed its payload on the fast path) is in
   `epaxos/star_review_test.go`.
2. **Liveness under crash-stop needs the lab's E5** (committed deps raise `crtInstance`; dropped in
   §8.1): an instance only a crashed replica knew, on which a committed instance depends, is never
   recovered (the executor recovers up to `crtInstance[q]` only), so the dependent never executes. The
   M0 explorer missed it because its heal revives every replica. Measured with the new fault explorer
   and `XNOE5`: 4 stuck runs in 2,000 at N = 3, 6 in 10,000 at N = 5 (the review: 14 in 5,000 and 2 in
   5,000); with E5 applied by the harness, 0. **Decision for the lead / Upamanyu, not taken here**:
   M3's statement either lets machines stop for good (then E5, a code change of the fork, is needed)
   or does not let a replica stop while others depend on its instances. No code change now.
3. **The explorer barely reaches the subtle recovery lines** (N = 5, 3,000 runs: l. 74-75 0 hits, l.
   70-71 3, l. 76-79 117), so they rest on scenarios; `MG` (l. 57's R ignoring seq) was caught by
   nothing. **Fixed**: `TestReviewRecoverySeqInR` (N = 5, e = 2: a replica whose vote has the initial
   deps but a higher seq, from a slow-path Accept of an earlier conflicting batch, is not in R; with `MG`
   the recovery commits the higher seq against p0's fast-path commit). l. 76's initial-coordinator case
   (`MT`) and l. 70-71 are caught by the existing `TestStarWaitLateRecoverOKFromInitialCoordinator`
   and `TestStarWaitInvalidatingCommit`, l. 74-75 now by the two l. 74 tests.
4. **Replies counted per message, not per sender**: PreAcceptOK and AcceptOK are counted per message
   (RecoverOK and ValidateOK per acceptor); with duplicated deliveries agreement breaks (the review: 30
   violations in 3,000 runs at N = 3). Safe over TCP streams (no duplicates, no resend in the code).
   **Decision for M1, not taken here**: M1 gets "at most one PreAcceptReply per (sender, instance) and
   one AcceptReply per (sender, ballot)" from the stream model, or the code deduplicates by sender (a
   per-sender bitmap: cheap, and it removes the dependency). No code change now.

**New explorer modes** (`epaxos/star_explore_faults_test.go`, the review's `TestH104Explore`):
`TestStarExploreFaults` (crash-stop of up to f replicas, their in-flight messages still delivered, heal
among the live ones; non-FIFO links; a recovery weight; losses in half the runs) and
`TestStarExploreRace` (each run starts with 2-3 conflicting PUTs at distinct coordinators, partial
PreAccept and reply delivery, coordinators crashed, then concurrent recoveries); knobs `XCRASH`, `XFIFO`,
`XREC`, `XRACE`, `XNOTHRIFTY`, `XNOE5`. The harness applies E5 at heal (caveat 2); `XNOE5` counts the runs
it leaves unexecuted as stuck. On the code: 20,000 runs each at N = 3, 5, 7, both tests: 0 violations,
0 stuck. **Not brought**: the review's per-pair execution-order check (it needs an execution log appended
in `exec.go`, instrumentation in non-test code) and its duplication knob `XDUP` (it shows caveat 4's
violations by design).

**Mutation table** (each mutant in a scratch copy: the package's default `go test` run, then 3,000 runs
each of `TestStarExplore` (losses in half), `TestStarExploreFaults` and `TestStarExploreRace` at N = 3,
5, 7; "v/s" are violations/stuck at N = 3, 5, 7; tools `/shared/tmp/zeldovich-proving-3/i76/h106/tools/`).
**Every mutant is caught by the default `go test ./epaxos`.** The unmutated code: nothing fails, 0/0
everywhere.

| mutant | failing tests in the default run | explore | faults | race |
|---|---|---|---|---|
| `MA` l. 74 `>=` | `TestH104WaitingThreshold` | 0 | 0 | 0 |
| `MU` l. 74 the baseline's rule | `TestH104WaitingThreshold` | 0 | 0 | 0 |
| `MG` l. 57's R ignores seq | `TestReviewRecoverySeqInR` | 0 | 0 | 0 |
| `MT` l. 76's initial-coordinator case removed | `TestStarWaitLateRecoverOKFromInitialCoordinator` | 0 | 0 | 0 |
| `MI` Validate does not register the payload | `TestStarValidateStoresPayload` | 0 | 0 | 0 |
| `MB` Lemma 11 `rmax <= \|Q\|-e+1` | `TestStarWaitingAbort` | v 0, 14, 2 | v 0, 2, 0 | v 0, 1, 0 |
| `MC` l. 86 current deps for initDep | `TestStarExploreFaults` | v 6, 10, 4 | v 5, 1, 0 | 0 |
| `MD` l. 86 ignores `id' ∉ D` | 2 explorers, `TestReviewRecoverySeqInR` | v 139, 40, 12 | v 14, 1, 2 | 0 |
| `ME` fast path after joining a recovery | 3 explorers, 1 scenario | v 49, 99, 99 | v 64, 32, 13 | v 14, 8, 2 |
| `MF` PreAccept after joining | 2 explorers | v 31, 16, 8 | v 5, 0, 1 | 0 |
| `MK` Accept without the promise check | 3 explorers | v 154, 194, 271 | v 17, 22, 42 | v 10, 11, 32 |
| `MQ` fast rule ignores seq | `TestStarExplore` | v 20, 22, 18 | v 4, 2, 0 | 0 |
| `MR` l. 56 removed | 7 scenarios | 0 | s 263, 69, 20 | s 644, 193, 27 |
| `MS` l. 57 threshold - 1 | `TestFastPathNeedsRecoverableQuorum`, `TestStarAppendixE` | 0 | s 0, 6, 22 | s 0, 71, 139 |
| `MV` coordOutside inverted | 7 scenarios, 3 explorers | v 42, 18, 0 | v 22, 3, 0; s 0, 8, 5 | v 6, 0, 0; s 0, 13, 23 |
| validate skipped | 10 scenarios | v 0, 75, 18 | v 0, 66, 14 | v 0, 147, 59 |
| Lemma 11's disjunct removed | `TestStarLemma11` | 0 | s 0, 13, 5 | s 0, 93, 46 |
| l. 70 removed | `TestStarWaitInvalidatingCommit` | v 0, 3, 1 | v 0, 3, 1 | 0 |
| l. 72 removed | 2 scenarios | 0 | 0 | 0 |
| l. 74 removed | `TestStarWaitingAbort` | 0 | 0 | 0 |
| l. 76 removed | the two late-RecoverOK scenarios | 0 | 0 | 0 |
| one ballot variable | 2 scenarios, `TestStarExplore` | v 14, 1, 0 | 0 | 0 |
| the thrifty fast rule | 3 explorers | v 207, 50, 7 | v 67, 4, 0 | v 32, 0, 0 |
| fast quorum one too small | 13 scenarios, 3 explorers | v 269, 425, 64 | v 94, 84, 5 | v 12, 56, 1 |
| `MW` Commit at a lower ballot (control: expected safe) | `TestThreeReplicasStaleAcceptAfterLoweredPromise` panics in its own code (`z.lb` nil: the instance is already committed), a harness artifact | 0 | 0 | 0 |

**What M1-M3 must watch** (the review's list, in short):
1. Reply counting relies on no duplication (caveat 4): from the stream model, or a per-sender bitmap.
2. `handleAccept` on a committed replica replies AcceptOK with `inst.bal` without accepting: sound only
   because a committed (c, seq, D) equals every Accept at a ballot at least the replica's promise, so
   Inv. 1, 9 and 10 come before AcceptOK counting.
3. The conflicts map is monotone (it stands for Inv. 6 and for Nop ⋈ everything); also `initDep ⊆ dep`
   (vector <=), and every non-⊥ initCmd/initDep of id equals the original PreAccept's (App. D's remark
   for Lemma 11). Invariant: pre-accepted or validated id with c implies the map covers id for c's keys.
4. Two conflict relations: l. 16 uses the map's T, l. 86 and l. 70 `state.Conflict` C, T ⊇ C;
   agreement and Visibility are stated for C (the Nop's key-0 `NONE` is C-conflicting with a PUT on key
   0, excluded where it matters).
5. The fresh-instance invariant at the owner: `startPhase1` overwrites `InstanceSpace[r.Id][crt+1]`
   (resetting `bal`), safe only if `InstanceSpace[r.Id][k] = nil` for `k > crtInstance[r.Id]`.
6. Ballots: the encoding of 0 (every ballot below N), recovery ballots >= N owned by `b mod N`, `bal`
   never lowered (`recoveryAccept`, `recoveryCommit` against `recoveryLB`'s `bal <= lastTried`).
7. Liveness (M3): E5, or a statement that keeps a replica from stopping for good while others depend
   on its instances (caveat 2); l. 70-79 rest on scenarios.

## 9. G0 stopped at Γ4: Gryff's base allows the optimized quorum only where it is n - 1 (2026-12-02)

*Helper h103 of i76, branch `gryff-star-g0/2026-12-02`. Paper analysis only, as §7.4 asked for Γ4
before any patch: no Go or Lean changed, no `examples/dsverify/gryff-star` made. The task said to stop
and report if the only safe way is EPaxos\*'s e = 1 (fast quorum n - 1); at N = 5 it is, so this goes
back to Upamanyu.*

### 9.1 What the base must satisfy

Gryff's RMW executes `CAS` on `vt = max(base, PrevValTag[k])` (`epaxos-exec.go`), where `PrevValTag` is
the result of the RMW executed before it on the key (the same at every replica, by EPaxos's order) and
`base` is the committed `(value, carstamp)` of the instance. Writes and reads do not go through EPaxos:
a write (and a read's write-back) completes when a majority, `floor(n/2) + 1`, has a carstamp at least
its own (`coordinator.go`, `HandleWrite1Reply`/`HandleWrite2Reply`), and a replica's carstamp for a key
only grows (`participant.go`, `HandleOverwrite`). So, besides Agreement on the base (every replica
executes from the same one), linearizability needs

- **(B)** a committed RMW's base is at least the carstamp of every write (or read write-back) that
  completed before the RMW was invoked.

Gryff gets (B) from the attributes' merge: the leader's initial base is its own store's
(`startPhase1`), each pre-acceptor raises it to its own if newer (`handlePreAccept`), and the leader
keeps the largest (`handlePreAcceptReply`). A set of replicas whose stores were read after the
invocation and which meets every majority gives (B).

### 9.2 The design for N = 2, 3, 4: the base is part of D

- **D = (seq, deps, base).** PreAccept carries the initial base (the leader's store), a pre-acceptor
  replies with its raised one, `initDep` (Fig. 3 l. 15) records the leader's (seq, deps, base).
- **Fast rule (l. 22):** every reply equal to the initial attributes, the base compared for equality
  (so a reply with an older or a newer base is unequal: this also fixes
  `nonissues/gryff-epaxos-thrifty-fast-path-older-base`).
- **Slow path (l. 21):** the union, the base merged by max.
- **Recovery:** R at l. 57 needs `dep_q = initDep_q` on the base too; Validate (l. 81-87) stores
  (c, D) with its base and computes I over deps only (writes are not commands); no Phase 1 above
  ballot 0 (so no recovery ever reads a store again).

Agreement is EPaxos\*'s with D opaque (its App. D uses D's structure only for Visibility, through
deps). (B), by induction over the values a ballot accepts:
- ballot 0, slow path: the max over the n - f replies of l. 19 (the leader's included), a majority;
- ballot 0, fast path: n - e >= n - f replies equal to the initial base, so it bounds a majority's stores;
- a recovery's Commit or Accept of a reported value (l. 54, 55, 77, 78): (B) by induction;
- a recovery's Accept of (c, D) (l. 64, 73): every q in R replied to the PreAccept with the initial
  base, so its store was at most `initBase` after the invocation, and so was the leader's
  (`initCoord(id)` is not in Q, else l. 56 aborts). `|R| + 1 >= n - f - e + 1` stores after the
  invocation are at most `initBase`; this set meets every majority iff
  `(n - f - e + 1) + (floor(n/2) + 1) > n`.
- Nop executes nothing (and its clients are proposed again: the fork's G11).

The condition holds for (n, f, e) = (2, 0, 0), (3, 1, 1), (4, 1, 1), (5, 2, 1), and fails at (5, 2, 2).
At N = 3 and 4 the optimized quorum (Gryff's `F + (F+1)/2` with F = N/2, and EPaxos\*'s optimum) is
n - 1, i.e. e = 1: **there the design is safe with the optimized quorum.** At N = 5 the optimum is
e = 2 (fast quorum 3), and the condition fails. For n = 2f + 1 it holds only for e <= 1.

### 9.3 At N = 5 with e = 2 no recovery is both safe and 2-resilient

Not a gap in the proof above: two runs that the recovery cannot tell apart.
n = 5, f = 2, e = 2, replicas p1..p5, one key, initial carstamp t0; RMW r = CAS(v0 -> v2) at p1.

- **Run (i), the fast path.** A write w' is under way: its second phase reached p4 and p5 (carstamp
  t1 > t0), not yet a majority. r is invoked; p1 pre-accepts with base (v0, t0) and its PreAccept
  reaches p2 and p3 (thrifty sending, or the others' copies delayed), whose stores are at t0: both
  reply equal, and p1 **commits on the fast path** (3 = n - e replies) and may execute. p1 and p3
  crash. w', concurrent with r, is ordered after it by carstamp: linearizable.
- **Run (ii), no fast path.** A write w completed **before r was invoked**, at p3, p4, p5 (carstamp t1,
  a majority). r is invoked at p1, whose store is at t0; its PreAccept reaches p2 (reply equal) and
  p3 (reply with base t1: unequal), so no fast path. p1 and p3 crash.

In both, the recovery's quorum is Q = {p2, p4, p5}: p2 pre-accepted the initial attributes (base t0);
p4 and p5 never saw r, and hold (v1, t1). Nothing in Q distinguishes the runs, and the replicas outside
Q are the two crashed ones (f = 2), so a recovery that must end with n - f replies decides the same in
both. EPaxos\* takes l. 57 (|R| = 1 = |Q| - e), Validate finds no invalidating command (there is no
other RMW), and accepts (c, D) with base t0:
- in (i), any other decision breaks Agreement with p1's fast commit;
- in (ii), it breaks (B): r executes `CAS` on (v0, t0) though w (v1) completed before r was invoked,
  succeeds, and its result carstamp is below t1, so no replica stores it: the client is told the CAS
  succeeded, and later reads return v1.

The argument does not use EPaxos\*'s rules: it holds for any recovery of Gryff's fast path with a
leader-local initial base, majority writes, a fast quorum of 3 of 5, and recoveries that end with 3
replies. In general a run (ii) exists iff the f + e - 1 replicas outside the leader and R can hold a
majority, `f + e - 1 >= floor(n/2) + 1`: the converse of §9.2's condition, so §9.2's condition is
exact. Upstream Gryff runs this configuration (thrifty, 5 replicas, the NSDI'20 experiments): its
TryPreAccept refuses a newer base and restarts Phase 1 with a fresh base (§3.4's F7/F9), which avoids
(ii)'s stale base and breaks (i)'s Agreement. That is why F7/F9 read as "unjustified with the fast path
on" (§3.4): no rule is justified there. Recorded as
`issues/gryff-epaxos-five-replicas-fast-quorum-rmw.md` (formerly the nonissue `gryff-epaxos-thrifty-five-replicas-base-unrecoverable`).

### 9.4 The options (for Upamanyu)

| | what | cost |
|---|---|---|
| **(a)** | **e = 1 at N = 5**: fast quorum 4 of 5 (EPaxos\*'s baseline, n >= 2e + f + 1 holds at 5). N = 3, 4 keep the optimized quorum (it is n - 1 there) | the fast path needs 4 of 5 replies instead of 3 at N = 5. The rest of G0 (§7.4) unchanged |
| (b) | e = 2, with the RMW leader reading the key at a majority before its PreAccept (the initial base then satisfies (B) by itself) | one more round trip per RMW: Gryff's one-round RMW fast path becomes two, which is what the optimized quorum was for |
| (c) | e = 2, with writes and read write-backs completing at f + e = 4 of 5 | every write and many reads wait for 4 of 5; changes Gryff's register protocol, not only EPaxos |
| (d) | e = 2, with a recovery that does not decide when Q is ambiguous (waits for a reply from outside Q) | not 2-resilient: two crashes can block an instance, and every later RMW on its key, forever. Safety alone (what `gryff_robust` states) would hold |
| (e) | e = 2, with writes visible to recovery (a write records the pending RMWs it overtook, and Validate waits on writes as on potentially invalidating commands) | a new protocol, no paper proof; the largest of the five |

Recommendation: (a). It gives a correct recovery at every N of gryff's range (2..5, DS = 5), the
optimized quorum wherever it is n - 1 (N = 3, 4), and the paper's simpler baseline protocol at N = 5;
the waiting machinery (l. 65's second disjunct, l. 68-79) is still needed at N = 3 (n < 2e + f + 1).

### 9.5 What G0 needs once a choice is made

With (a), §7.4's patches stand, with Γ3's quorum `n - e` and e = `min(f, floor((n - f + 1)/2))` at
N <= 4, e = 1 at N = 5 (`fastPathQuorum` = n - e, replacing Gryff's thrifty/non-thrifty formula), Γ4 as §9.2, and a scenario
test of §9.3's runs at e = 2 (run (ii) must not accept the stale base, run (i) must commit p1's value)
to show why N = 5 takes e = 1: written once the copy exists, as the first failing test of Γ4.

### 9.6 Upamanyu's choice, the independent review and upstream at N = 5 (2026-12-02)

**Choice** (#76 7352274417): (a), e = 1 at N = 5 (fast quorum 4 of 5); N = 3, 4 keep n - 1. G0 proceeds per §9.5.

**Independent review of §9.1-9.3** (helper h132, who did not write them; read the Gryff paper with App. B,
the EPaxos TR's Theorem 7 and the EPaxos* paper first): **SOUND WITH CAVEATS**; none changes (a).
- §9.3's indistinguishability holds: p2's state is the same in both runs, p4/p5 can hold the same Write2,
  a carstamp says nothing about whether a write completed before the RMW's invocation; clients, timing,
  randomized recovery and thrifty sending do not separate the runs; App. B's own rmw wait-freedom
  assumptions force a decision from {p2, p4, p5}. Run (ii) is a real violation whatever carstamp `r`'s
  result gets.
- Gap in run (i): with crash-stop, contradicting a fast commit known only to the crashed p1, p3 is harmless
  unless it leaked. A leak exists: p1 executes `r` and applies v2; a reader's first round is answered by
  p1, p2, p3 (p2 unchanged); its write-back is acked by p1, p3 before they crash; the write-back copies to
  the recovery quorum arrive after recovery decides; the read returned v2. Any decision but base t0 then
  leaves a read of a value nobody wrote. With it, "any recovery" is airtight.
- Scope: the argument fixes Gryff's register protocol, apply-on-commit, execution from the committed base,
  and recoveries that decide from n - f replies. One more escape for §9.4: no replica applies an RMW until
  its commit is stored at a majority (as costly as the slow path, so (a) still wins). §9.4 (b): the fast
  RMW is already 2 round trips (Alg. 3 l. 19-21), so (b) makes it 3, not 2.
- §9.1's (B) is worded too weakly (it misses a write that reached a majority, had not returned, and was
  seen by a read that returned without a write-back): state it as App. B's Property B.1, for every
  majority, base ≥ the minimum store at invocation; §9.2's proof already proves that form.
- The TR's step 2.2.2 premise holds at N = 5 (step 7(a) finds F + 1 = 3 pre-acceptors, the leader
  counted); Gryff's Lemma B.11 reads it as "the base bounds that majority's stores", true for a PreAccept
  (which merges the store) and false for a TentativePreAccept, whose base handling B.2 leaves unspecified.
  Accepting regardless of the store breaks B.11 at 1.3.2.2 → 2.3.2 in run (ii); refusing a newer store
  (upstream's F7/F9) breaks the TR's Theorem 6 in run (i). So no instantiation of Gryff's Algorithms 1-6
  gives both linearizability with f = 2 of 5 and rmw wait-freedom at the 3-of-5 fast quorum.
- (a) is safe (3 + 3 > 5; n ≥ 2e + f + 1, so no waiting branch); §9.2's N = 2-4 design is sound. Code
  obligations for G0: a pre-acceptor records its raised base as its dep (else l. 57's equality check
  passes vacuously); the fast rule and the recovery rule are the same variant (non-thrifty l. 22/57 or
  thrifty 57t).
Full review: helper h132's `review.md` (i76 scratch).

**Upstream `faea8bf` at N = 5, thrifty** (helper h131, `issues/gryff-epaxos-five-replicas-fast-quorum-rmw`):
neither run reaches §9.3's dilemma: recovery stalls in the Prepare phase in both, identically. Thrifty
`bcastPrepare` (`epaxosrmwhandler.go:591-617`) targets the next N/2 replicas by id, a peer's `Alive` is
never cleared (`genericsmr.go:281/319/361`), so with replicas 0 and 2 crashed each round gets one reply
and `handlePrepareReply` returns at `:1885`; new RMWs stall too (one crash suffices for RMWs at replica 3).
With the survivors' `Alive` cleared by hand (not upstream behaviour), recovery takes TryPreAccept (`:1905`)
and then panics without fixes, or with F1-F3 panics at `:1991`, or with F1-F3, F7, F9 re-proposes the RMW
as a new instance (1.0) committed with the old base, its CAS write dropped as stale and invisible to the
client. So §9.3's run (i) prediction for upstream with F7/F9 is not what the code does (the nonissue
notes it). The upstream answer to Upamanyu's question: the NSDI'20 thrifty N = 5 configuration is not
live with two crashes, so the linearizability dilemma is not reached; by the review, any live
instantiation would hit it.

## 10. M1: model and invariant (2026-12-02)

*Helper h107 of i76, branch `epaxos-star-m1/2026-12-02` (off M0 at `ced566d9de`). Lean: the part
`EpaxosStar/` and its model; no `sorry`, no axiom, nothing of `Epaxos/` or `epaxos_robust` changed.*

### 10.1 Infrastructure (§8.4's list, done)

- `etc/goose.py`: project `epaxos-star` (`local` `examples/dsverify/epaxos-star`, root `EpaxosStar`,
  otherwise project `epaxos`'s configuration); its 21 translated files are in `EpaxosStar/{Code,
  GeneratedProof}/`. Goose translated every function of the series (no closures, no floats).
- `etc/gen-init.py`: `PLAIN_PARTS` entry `epaxos-star` (root `EpaxosStar`, the program `epaxosnet`'s
  `PkgTable`). Its configuration is epaxos's, except for `epaxos`: the series removed `deferMap`
  (TryPreAccept's), so `epaxos_star_special` replaces that package's configuration. `part_special`
  gives a part at another root its own configuration of a shared Go path (`PART_OWN_CFG`), where
  before a second configuration of a path was an error.
- `etc/copy-part.py`: part `EpaxosStar` (sources `Epaxos/`, then the main tree; roots the nine package
  facts `Proof/<pkg>/Base.lean`, which the generated initializers import). Nine copies, each with the
  script's first line. As M3 needs more of `Epaxos/`'s modules, add them to `epaxosstar_roots`. A copy
  that changes becomes the part's own (delete its first line).
- `lakefile.toml`: `lean_lib EpaxosStar` (glob `EpaxosStar.+`), in `defaultTargets`.
- `etc/exit-check.py`: a Go module path that two `examples/` directories declare now resolves per
  program. A program of part `R` gets the directory of the project translating into `R`. Today only
  `Epaxos/`'s programs exist, so the check reads `examples/dsverify/epaxos` as before.
- Not yet: `etc/tcb-collections/epaxos-star.txt`, a `Link`, `Results`. They come with M2's theorem.

### 10.2 The model (`EpaxosStar/Proof/github_com/imdea_software/swiftpaxos_epaxos/Model/`)

| file | what |
|---|---|
| `State.lean` (≈900 lines) | `EpN` (n, f, e with `n ≥ 2f+1`, `n+1 ≥ 2e+f`, `e ≤ f`), `EpCmd` (the command operations), messages, `LbRec`/`InstRec`/`RState` with M0's new fields, and the handlers. The handlers mirror `epaxos.go` statement by statement: `hPropose`/`startPhase1`, `hPreAccept`, `hPreAcceptReply` (EPaxos*'s fast rule), `hAccept`, `hAcceptReply`, `hCommit`, `committedHere`, `hRecover`, `hPrepare`, `hPrepareReply`, `recoverFromQuorum`, `invalidating`, `validateHere`, `hValidate`, `hValidateOK`, `addInvalidating`, `hWaiting`, `checkWaiting` (a fuel-bounded fixpoint: one pass per entry, plus one), `endWait`, `recoveryAccept[Nop]`, `recoveryCommit`, `recoveryLB` |
| `Sys.lean` | the system, `Step` (`propose`, `deliver`, `lose`, `recover`, `beLeader`), `Reach`, `Reachable` |
| `InvDefs.lean` | the invariant `Inv` (19 conjuncts, table below) and its vocabulary |
| `Init.lean` | `inv_init : Inv (Sys.init t)` |
| `Replay.lean` | `exec1` (an executable step, proved to be a `Step`) and three replays, each `∃ S, Reachable S ∧ chk S = true` by `decide +kernel`. **`replay_fast_validate`**: at n = 5, e = 2, a fast commit, then a recovery through Validate with an empty I (l. 64) that commits the same value. **`replay_waiting`**: M0's `waitSetup` at n = 5, ending with Waiting(0.0, 1) sent, `lb.waiting`, and I = {3.0}. **`replay_nop`**: at n = 3, the Nop of l. 56, committed at two replicas, then the coordinator's re-proposal (l. 91-92). `#print axioms` of all four theorems: propext, Classical.choice, Quot.sound |

**How it departs from `Epaxos/`'s model (for M2's sake):**
- **Ballots, seq, deps entries, `crtInstance` and `waitingK` are `Int`, not `w32`.** M3 shows they
  stay in range.
- **Commands are a type `C` with an `EpCmd` instance.** M3 uses `WCmd`; the replays use a three-case
  type.
- **The conflicts map is the list of its registrations (`regs`).** `updateAttributes` reads it through
  `lastOf`/`maxSeqKey`/`keyCand`, as the map's maxima. M3's representation invariant relates the two.
- **The ghost is a log of events and every message sent.** The messages travel on FIFO streams, one
  per ordered pair: no duplication. That is watch item 1, taken from the stream model: no per-sender
  bitmap was added to the code.
- **Excluded:**
  - the executor (`ExecedUpTo`, `CommittedUpTo`, the store);
  - `maxSeq` (written, never read);
  - `committedDeps` (read only when N > 7);
  - the handlers' client replies (the deployment's `Dreply` is true);
  - beacons.

**A model finding (no code change).** `Epaxos/`'s model lets any replica recover any in-range
instance at any time. EPaxos*'s model must not. Suppose an instance nobody has proposed is recovered:
its owner answers the Prepare with status NONE and then proposes the instance, and `startPhase1`
overwrites the promise (§8.5 watch item 5). At n = 3, e = 1 that breaks agreement:
- q recovers p.k with Q = {q, p}. Since p ∈ Q, l. 56 accepts a Nop at ballot b, and Q commits it.
- Meanwhile p overwrote its promise, proposes c in p.k, and takes the fast path with the third replica
  alone (n - e - 1 = 1 reply).

The code never does this: `executeCommands` recovers only instances up to `crtInstance[q]`, and a
replica raises its `crtInstance[q]` only on messages about instances q proposed. `Step.recover` now
requires `x.i ≤ crtInstance[x.q]` of the recovering replica. `Inv.ownRowFresh` states what makes the
overwrite safe.

### 10.3 The paper's App. D on the model (`InvDefs.lean`)

| App. D | `Inv` conjunct | stated as |
|---|---|---|
| Inv. 1 Agreement | `agreement` | every Commit sent and every replica's commit of `x` has one value (`commitIssued`) |
| Inv. 2 Visibility | `visibility` | committed non-Nop `x ≠ x'` with `conflictBatch` payloads: `inDeps` one way |
| Inv. 3 | `preAcceptOnce` | at most one `preAccepted` event per (replica, instance) |
| Inv. 4 | `stableDecided` | an `accepted`/`committed` event of p ⇒ p's instance status ≥ ACCEPTED now (also watch item 5) |
| Inv. 5 | `abalDecided` | `abal vbal > 0` ⇒ status ≥ ACCEPTED |
| Inv. 6 | `keepsPayload`, `initUnique`, `regCovers` | after pre-accepting or validating `c`: cmds = c, or Nop when no longer pre-accepted; all pre-accepts and validations of `x` carry one payload and one initial attribute pair (App. D's remark for Lemma 11; watch item 3); the conflicts map covers every such payload (Nop ⋈ everything, departure 4) |
| Inv. 7 | `fastSeen` | after a fast commit of `v`: every recovery quorum (`recQuorum`: n - f RecoverOKs at one ballot, distinct acceptors) that reaches l. 57 (`reaches57`) has `|R| ≥ |Q| - e` and every reply of R has `v` |
| Inv. 8 | `preAcceptsCover` | two pre-accepts by one replica of conflicting payloads: one in the other's reported deps |
| Inv. 9a/b | `chosenSafe` | `slowChosen x b v` (n - f distinct `accepted` events at b) ⇒ every Accept and Commit at `b' ≥ b` is `v` |
| Inv. 10a/b | `fastSafe` | a fast commit of `v` ⇒ every Accept and Commit of `x` is `v` |
| Props. 17-18 | `decidedOrigin` | an accepted or committed non-Nop value is a quorum's union of pre-accepts (`unionOfQuorum`) or a Validate-phase Accept (`recAccept`, l. 64/73) |
| Lemma 9 (code form) | `validateFinds` | a validation of `x` with `D` reports every earlier pre-accepted/validated `y` of the replica with a conflicting payload, `y ∉ D`, `x ∉ initDeps(y)`, unless `y` is committed there as a Nop or with `x` in its deps |
| Lemma 12 | `waitingExcludesFast` | Waiting(`x'`, `k'`) with `k' > n - f - e` excludes the fast path of a conflicting `x`, neither in the other's initial deps |
| Lemma 11 | — | M2's own lemma inside `fastSafe` (l. 65's second disjunct); no conjunct |
| watch item 2 | `ackSound` | an AcceptOK(`x`, `b`) comes from a replica that accepted at `b`, or committed the value every Accept at `b` carries |
| — | `stateRecorded` | a replica's ACCEPTED/COMMITTED instance is in the history at its `vbal` |
| watch item 5 | `ownRowFresh` | nothing in a replica's own row past its `crtInstance` |
| watch item 6 | `ballotsOwned` | an acceptance is at the initial ballot `x.q` or at a recovery ballot `≥ n` |
| Lemmas 19-20 | — | the executor's, framed over `Epaxos/`'s `InvExec` in M2 (§7.3, "Framing only") |

### 10.4 What M2 must prove

**The theorem.** `∀ S, Reachable S → Inv S`: `inv_init` and one preservation lemma per `Step`
constructor, i.e. per handler. Then `epaxosStar_model_safe` (Agreement and Visibility over every
reachable system, every `EpN`), in a `Results.lean` with `#print axioms`.

**Auxiliary conjuncts.** `Inv` is not inductive as stated. Expect to add these first, in
`InvDefs.lean` or a `Model/Proof/Aux*.lean`:
- one Accept value per (x, b) (one coordinator per ballot, and it sends at most once per ballot);
- RecoverOK soundness: a reply's `(vballot, status, command, seq, deps, initSeq, initDeps)` is the
  sender's state at the time, so it is backed by the sender's events;
- promises only rise: `bal` never lowered. The exception is `startPhase1`'s overwrite, which
  `ownRowFresh` excludes. That needs "every instance of row p named anywhere is ≤ p's
  `crtInstance[p]`";
- the bookkeeping:
  - `prepareReplies` have distinct acceptors, and its first `qSize` entries are the quorum;
  - `validateOKs` ⊆ Q;
  - `rmax = |R|`;
  - `lb.cmds/seq/deps` is the chosen reply's;
  - `waitingK` is monotone and ≤ some sent Waiting's `k`;
- the conflicts map only rises (`regs` only grows), and `initDeps ⊑ deps` pointwise for pre-accepts.

**Dividing the work.** M2 can split as §7.3 says, with one file per handler under `Model/Proof/`:
- (a) the Paxos part: Invs. 4, 5, 9, Agreement, `ackSound`;
- (b) the fast path and Validate: Invs. 6, 7, 10, Lemmas 9, 11, 12;
- (c) Visibility, Inv. 8, Props. 17-18.

`checkWaiting` is a fuel-bounded loop. Its preservation is an induction over passes and entries,
each `endWait` a `recoveryAccept`/`recoveryCommit`.

**What M3 inherits** (the refinement, not M2's concern):
- the w32 ranges;
- the map's representation;
- `seqAt` on a `nil` instance: the Go code would panic there, so M3 must show `updateAttributes`
  only names instances the replica holds;
- `Dreply`;
- N ≤ 7 (`allCommitted`);
- PreferredPeerOrder.

## 11. M2: the case table and the proof's progress (2026-12-02)

*Helper h108 of i76, branch `epaxos-star-m2/2026-12-02` (off M1 at `b57dc7d2df`). Written before any
preservation proof, so that a conjunct false of the model shows up here and not one build at a time.*

### 11.1 A finding: `EpCmd` has no law, so Visibility is false of the model as parameterized

`EpCmd` (`State.lean`) leaves `conflict` unrelated to `sameKey`/`isGet`/`isPut`/`isScan`, which
`updateAttributes` reads. With an instance whose `conflict` is `fun _ _ => true` and whose `sameKey` is
`fun _ _ => false`, two conflicting proposals at different replicas commit on the fast path with empty
deps: Inv. 2 (`visibility`), Inv. 8 (`preAcceptsCover`) and so Lemma 12 fail. Not a code bug: Go's
`state.Conflict` (`state/state.go:72`) is symmetric and holds only for (a) the same key, not both
reads (a `PUT` among them), or (b) a `SCAN` and a `PUT` in its range, which `updateAttributes` covers
with `last`/`lastWrite` (a) and `lastPut`/`lastScan` (b, fix S1). **Resolution, no change to M1's
files:** M2's theorems take a class `LawfulEpCmd C` (`Model/Proof/Laws.lean`):
- `conflict_symm : conflict c d = conflict d c`;
- `conflict_cover : conflict d c = true → (sameKey d c = true ∧ (isGet c = false ∨ isGet d = false))
  ∨ (isScan c = true ∧ isPut d = true) ∨ (isScan c = false ∧ isPut c = true ∧ isScan d = true)`
  (`d` registered, `c` new: the branch `updateAttributes` takes for `c`).

Added later (h126, h129):
- `conflict_symm`, `conflict_cover` (as before);
- **`noop_isNone : isNone (noopCmd : C) = true`** (h126's finding, folded in by h129): `state.NOOP()` is one
  command with op `NONE`, so `noop` is a Nop (`isNop_noop`, Laws.lean). Without it `validateFinds` is false
  (h126) and `decidedOrigin` needs it too (`recoveryAcceptNop`'s value must be excluded by `isNop`).
  **M3's `WCmd` instance must prove it from Go's `state.NOOP()` (op `NONE`)**; the replays' `TCmd` has no
  `LawfulEpCmd` instance (none is needed there), and its `noopCmd = .none_` satisfies it.

M3's `WCmd` instance proves it from `state.Conflict`'s translation (the replays' `TCmd` satisfies it).
`epaxosStar_model_safe` is stated for every `[LawfulEpCmd C]`.

No other conjunct was found false. Every conjunct below was argued against `State.lean`'s handlers.

### 11.2 The auxiliary conjuncts (`Model/Proof/AuxDefs.lean`, `Aux S`)

Grouped as §10.4 lists them. `owner(b)` is `x.q` for `b = x.q`, `b mod n` for `b ≥ n`.

**Identity and names.**
- **A-id**: `(rs i).id = i`, `peerOrder`/`thrifty` as `RState.init` (only `beLeader` writes `rs`
  outside `apply`, and it keeps them).
- **A-crt** ("instances ≤ the owner's `crtInstance`"): `(rs q).crtInstance p ≤ (rs p).crtInstance p` for
  `p < n`, `= -1` for `p ≥ n`; `crtInstance ≥ -1`.
- **A-named**: every instance named anywhere (a message of `sent`, an event, `inst`'s domain,
  `lb.inv`, `lb.prepareReplies`, `waitingRecoveries`, a registration) has `x.q < n` and
  `x.i ≤ (rs x.q).crtInstance x.q`. With A-crt this is what `ownRowFresh` needs: `hPrepare`,
  `hValidate` and `hWaiting` create instances by `getOrDefault` without raising `crtInstance`.
- **A-evInst**: an event of `p` about `x` ⇒ `(rs p).inst x ≠ none` (so `startPhase1`'s fresh
  instance has no event: `preAcceptOnce`).

**Monotone state, read as history facts** (each a "now vs. some past event" statement, so no two-state
invariant is needed):
- **A-status**: a `preAccepted` event of `p` for `x` ⇒ `status ≥ PREACCEPTED` (status only rises:
  `hPreAccept` needs `NONE`, `startPhase1` writes a fresh instance, `validateHere`/`hPrepare`/
  `hRecover` do not write it).
- **A-bal** ("promises only rise"): every message `p` sent about `x` at ballot `b` (PreAcceptOK,
  AcceptOK, RecoverOK, ValidateOK, and as a coordinator Prepare/Accept/Commit/Validate) and every event
  of `p` at `b` ⇒ `(rs p).inst x` has `bal ≥ b`; `vbal ≤ bal`.
- **A-regs**: `regCovers` (Inv. 6) is the only use of "the map only rises".
- **A-deps**: a `preAccepted x b c s d v` event ⇒ `d ⊑ v.deps` pointwise ("initial deps ≤ reported
  deps"), `|d| = |v.deps| = n`, entries `≥ -1`; the same lengths for every deps of a message.
- **A-init**: `inst x = some r` with `r.initDeps = some d` ⇒ `r.initCmds = some c` and `p` pre-accepted
  or validated `x` with `(c, r.initSeq, d)`; `isPreAccepted r.status` ⇒ `p` pre-accepted `x` with
  reported value `valOf r` and initial `(r.initSeq, r.initDeps)`.
- **A-commitEv**: `status ≥ COMMITTED` ⇒ `p` logged `committed x _ (valOf r)` (for `validateFinds`).
- **A-waitK**: `r.waitingK > 0` ⇒ some `waitingSent x k` with `k ≥ r.waitingK`.

**RecoverOK soundness** (A-rok; `m` a `recReply` of `p` for `x` at `b`; `p` answers only when `bal`
rises to `b`, and afterwards no event of `p` at a ballot `< b` can happen):
1. `m.status ≥ ACCEPTED` ⇒ `acceptIssued`/`commitIssued x m.vballot (m's value)`;
2. `p` accepted or committed `x` at `w < b` ⇒ `m.status ≥ ACCEPTED ∧ w ≤ m.vballot`;
3. `p` pre-accepted `x` with `(c, s, d, v)` ⇒ `m.status ≥ PREACCEPTED`, and if `m.status < ACCEPTED`,
   `m.command = c`, `(m.seq, m.deps) = (v.seq, v.deps)`, `(m.initSeq, m.initDeps) = (s, d)`;
4. `isPreAccepted m.status` ⇒ `p` pre-accepted `x` (3's values);
5. `abal m.vballot > 0` ⇒ `m.status ≥ ACCEPTED` (Inv. 5 on replies).

**Ballots and one value per ballot.**
- **A-own**: a Prepare, Accept, Commit or Validate at `b` for `x` is sent by `owner(b)`; a recovery
  ballot is `≥ n` (`nextBallot`'s `n0 ≥ n`).
- **A-one**: `acceptIssued x b v ∧ acceptIssued x b v' ⇒ v = v'` (the owner sends Accept at `b` at most
  once: slow path at `x.q`, or one `recoveryAccept` per ballot, its flags cleared).
- **A-ack** (`ackSound` strengthened): an AcceptOK `(x, b)` from `fr` ⇒ `fr` accepted at `b`, or `fr`
  committed `v` at `b' ≤ b` and every Accept at `b` is `v`.
- **A-chosen**: `commitIssued x b v ⇒ fastCommitted x v ∨ ∃ b₀ ≤ b, slowChosen x b₀ v`.
- **A-fastQ**: `fastCommitted x v` ⇒ `x.q` pre-accepted `x` reporting `v` with initial `(v.seq,
  v.deps)`, and `n - e - 1` distinct replicas `≠ x.q` pre-accepted `x` reporting `v`.
- **A-payload**: `acceptIssued ∨ commitIssued x b v ⇒ v.cmds = noop ∨` some replica pre-accepted or
  validated `x` with payload `v.cmds` (with `initUnique`: App. D's Inv. 6, "c or Nop").

**The leader's bookkeeping** (A-lb; `l = owner`, `(rs l).inst x = some r`, `r.lb = some lb`,
`β = lb.lastTriedBallot`):
- `β ≤ r.bal`; `owner(β) = l`; every Prepare/Accept/Commit/Validate `l` sent for `x` is at a ballot
  `≤ β`; `nextBallot` gives `β' > r.bal ≥ β`.
- PA phase (`lb.status ∈ {PREACCEPTED, PREACCEPTED_EQ}`, `β = x.q`): a list of `preAcceptOKs` distinct
  repliers `≠ l`, each with a PreAcceptOK delivered (sent, no longer in `net · l`), whose reported
  values merge with `l`'s own to `(lb.seq, lb.deps)`; `allEqual` ⇒ each equals `(r.initSeq,
  r.initDeps)`; `preAcceptsSent` = PreAccepts sent; no Accept/Commit at `β` sent.
- Recovery (`preparing ∨ validating ∨ waiting`): `prepareReplies` are RecoverOKs for `x` at `β`
  from distinct acceptors, the first `l`'s `selfReply`; no Accept/Commit at `β` sent.
- Past l. 57 (`validating ∨ waiting`): `qSize = n - f`, `Q = take qSize` is a `recQuorum` with
  `reaches57 Q x`; `rmax = |rset Q| ≥ qSize - e`; `(lb.cmds, lb.seq, lb.deps)` = the head of
  `rset Q`; `l` validated it at `β`; Validate at `β` sent only to `Q`; `validateOKs` distinct,
  `⊆ Q`'s acceptors, each with its ValidateOK delivered and its `inv` folded into `lb.inv`; no value
  is `slowChosen` below `β` (Q blocks it: none of Q accepted anything before answering, and none can
  at `< β` after); `waiting` ⇒ `validateOKs` = all of `Q`, `l` logged `waitingSent x rmax`,
  `x ∈ waitingRecoveries`.
- `lb.status = ACCEPTED`: `l` accepted `(lb.cmds, lb.seq, lb.deps)` at `lb.ballot = β`; if
  `r.bal ≤ β ∧ r.status < COMMITTED` then `r.vbal = β` and `valOf r` is that value; `acceptOKs`
  ≤ distinct AcceptOK senders `≠ l` delivered.

**The streams (FIFO; A-net).** `net fr to` is a suffix-closed part of what `fr` sent `to`, in order;
a Validate `(x, b)` in `net l p` with `(rs p).inst x` at `bal = b` ⇒ `status < ACCEPTED` (Accept and
Commit at `b` come from `l` after it, on the same stream); per `(x, b)` each replica sends at most one
PreAcceptOK, AcceptOK and ValidateOK to the owner.

### 11.3 How the steps decompose

Every `Step` is a composition of **atoms**, and `Sys.apply (Sys.apply S i σ₁ o₁) i σ₂ o₂ =
Sys.apply S i σ₂ (o₁ ++ o₂)` (`Basic.lean`, `apply_apply`), so a handler's preservation is the
preservation of each atom in turn on the intermediate system (the Go code holds the replica's lock
throughout, and every intermediate state is one the invariant describes):

| atom | where | writes |
|---|---|---|
| **local** (`bumpRecv`, `bumpCrt`, `getOrDefault`, `modLb` flags, `waitingK`, `waitingRecoveries`, `recoveryLB`'s flag clear, `committedHere`) | every handler | bookkeeping only; no event, no protocol message |
| **promise** (`bal := b`, a RecoverOK) | `hPrepare`, `hRecover` (with a new `lb`, `selfReply`, Prepares) | `bal`, `lb`, RecoverOK |
| **preAcc** | `startPhase1` (after `hPropose`'s `crtInstance`), `hPreAccept` | instance, regs, `preAccepted`, PreAccepts / PreAcceptOK |
| **acc** | `hAccept`, slow path of `hPreAcceptReply`, `recoveryAccept[Nop]` | `accepted` (+ `recAccept`), Accepts / AcceptOK |
| **commit** | `hCommit`, fast path of `hPreAcceptReply`, `hAcceptReply`, `recoveryCommit` | `committed` (+ `fastCommit`), Commits |
| **validate** | `validateHere` (`hValidate`, l. 58's own) | payload, regs, `validated`, ValidateOK |
| **count** | `hPreAcceptReply`, `hAcceptReply`, `hPrepareReply`, `hValidateOK` below their thresholds | `lb` counters |
| **wait** | `hValidateOK` l. 67-68 | flags, `waitingK`, `waitingSent`, Waitings |
| **checkWaiting** | after every commit, `hValidateOK`, `hPrepareReply`, `hWaiting` | induction over passes and entries: each entry is **local**, or `endWait` = **acc**/**commit** with l. 70-79's justification |
| **net** | `deliver` (head removed), `lose` | `net` only |

### 11.4 The case table (conjunct × atom)

"frame" = the atom does not touch what the conjunct reads. The justification column names what the
non-frame atoms need. *Ordering inside a step*: Visibility and A-chosen are proved for the post-state
before `fastSafe`/`chosenSafe` (the Lemma 11 case uses Visibility of the post-state).

| conjunct | atoms that touch it | why preserved |
|---|---|---|
| `agreement` (Inv. 1) | commit | a new commit's value: `hCommit` copies a Commit (`commitIssued`); fast path: `fastSafe` (post); `hAcceptReply`: `l` accepted `v` at `β` (A-lb ACCEPTED) and A-ack: each acker accepted at `β` (so `slowChosen x β v`, then `chosenSafe`) or is committed with the Accept value at `β` = `v`; `recoveryCommit` l. 53/77 copies a committed reply (A-rok 1) |
| `visibility` (Inv. 2) | commit | both values are, by `decidedOrigin`, a quorum's union or a `recAccept`. Union × union: the two quorums meet (`2(n-f) > n`) at `p`, `preAcceptsCover` at `p`, union ⊒ reported. `recAccept` × other: Lemma 9 (`validateFinds`) at a replica of `Q ∩ Q'`; the found `y` is in `I`, which l. 64 excludes (`I = []`) and l. 72 resolves (committed with `x` in its deps; Nop excluded by agreement); `x ∈ D'` gives `x ∈` the union (A-deps); a pre-accept after the validation sees the validated payload's registration (`regCovers`, law) |
| `preAcceptOnce` (Inv. 3) | preAcc | `hPreAccept` needs `status = NONE`, and A-status; `startPhase1`'s instance is fresh (`ownRowFresh`), so no event (A-evInst) |
| `stableDecided` (Inv. 4) | preAcc, acc, commit, validate, promise | status never falls (A-status's argument); `startPhase1` writes only a fresh instance; `validateHere` keeps status |
| `abalDecided` (Inv. 5) | preAcc, acc, commit | `vbal` is set to a recovery ballot only with status ≥ ACCEPTED; preAcc sets `vbal = x.q < n` (A-named) |
| `keepsPayload` (Inv. 6) | preAcc, acc, commit, validate | acc/commit write a value with `cmds ∈ {c, noop}` (A-payload, `initUnique`), and the noop with status ≥ ACCEPTED; validate writes `c` (`initUnique`) at status `< ACCEPTED` (A-net: a Validate meets an instance at its ballot only undecided) |
| `initUnique` (Inv. 6) | preAcc, validate | PreAccepts for `x` are `x.q`'s one `startPhase1` message (A-lb); a Validate's payload is the head of `rset Q`, whose `(command, seq, deps)` are a pre-acceptor's `(c, s, d)` (A-rok 3-4) |
| `regCovers` (Inv. 6) | preAcc, validate (and every `updateConflicts`) | the registration is appended in the same atom; `regs` only grows |
| `fastSeen` (Inv. 7) | commit (fast), promise (new RecoverOK) | A-fastQ: `n - e - 1` repliers `≠ x.q`; with `x.q ∉ Q` they meet `Q` in `≥ n - f - e` replicas; each answered after pre-accepting (its ballot then was initial, A-bal), at status `< ACCEPTED` (`reaches57`: none of Q decided, A-rok 2, 5), so with `v` (A-rok 3) and in `rset Q` |
| `preAcceptsCover` (Inv. 8) | preAcc | the earlier payload is registered (`regCovers`), law ⇒ `updateAttributes` raises `deps[x.q] ≥ x.i` (A-named: `x.q < n`, A-deps: `|deps| = n`) |
| `chosenSafe` (Inv. 9) | acc, commit | Paxos: a recovery at `β > b` copies the highest decided reply (A-rok 1-2, A-one, induction for `abal` between); l. 56-60 and the Validate phase run only when Q blocks every `b < β` (A-lb); `hAccept`/`hCommit` copy messages |
| `fastSafe` (Inv. 10) | acc, commit | l. 53-55: copy (induction); l. 56: `x.q ∈ Q` undecided ⇒ `x.q` never fast-commits (A-bal); l. 57/59: `fastSeen`; l. 64/72-73: `fastSeen`'s `v` is `rset`'s head; l. 65 (committed `y` in `I`): Visibility (post) contradicts a fast commit of `x`; l. 65 (`|R| = |Q| - e`, `coord(y) ∉ Q`): `Q ∪ fastQ` is everything, so `coord(y)` pre-accepted both (Inv. 8, contradiction); l. 74: `waitingExcludesFast`; l. 76-79: copy (A-rok 1, induction) or `x.q`'s late answer (undecided ⇒ never fast) |
| `decidedOrigin` (Props. 17-18) | acc, commit | slow path: A-lb PA's repliers + `l` (`n - f` of them, merge = `unionDeps`, A-deps entries `≥ -1`); fast path: the same quorum, all reporting `initDeps`; copies: induction; l. 64/73: the `recAccept` event in the same atom |
| `validateFinds` (Lemma 9) | validate | `invalidating` scans `D[q]+1 .. crtInstance[q]` (A-named: `y.i ≤ crtInstance`); for `y` committed: A-commitEv, A-payload (`cmds ∈ {c', noop}`), law `conflict_symm`; otherwise `initCmds`/`initDeps` are `y`'s (A-init) |
| `waitingExcludesFast` (Lemma 12) | wait, commit (fast) | `R` of the wait (`k = |R|`) and A-fastQ: `coord(x')` is not in `fastQ` (Inv. 8 at it, both initial deps exclude), `x'.q ∉ Q'`, so `|R| ≤ |Q' \ fastQ| ≤ e - 1 ≤ n - f - e` (`n ≥ 2e + f - 1`) |
| `ackSound` | acc (AcceptOK) | A-ack |
| `stateRecorded` | acc, commit, validate | the event is logged in the same atom; validate keeps status `< ACCEPTED` (A-net) |
| `ownRowFresh` | local (`getOrDefault`), preAcc (`hPropose`) | A-named + A-crt |
| `ballotsOwned` | acc | A-own |
| A-crt, A-named | local, every send | the message names an instance its sender holds or recovers (`Step.recover`'s premise) |
| A-lb | count, wait, acc, commit, promise (`hRecover`) | per phase above; counts by the stream model (one reply per sender, removed from `net` when counted) |
| A-net | deliver, lose, every send | FIFO; Accept/Commit at `β` follow the Validates at `β` on each stream |

### 11.5 Progress (h108, h109, h112, h114, h115, h116, h117, h118, h119, h121, h122, h123, h124, h125, h126, h128, h129, h134, h135, h136, h139, h142, 2026-12-02; every file below builds, no `sorry`, no axiom)

Files in `EpaxosStar/Proof/github_com/imdea_software/swiftpaxos_epaxos/Model/Proof/`:

| file | what is proved |
|---|---|
| `Laws.lean` | `LawfulEpCmd` (§11.1), `conflictBatch_symm` |
| `Basic.lean` | `upd` lemmas; `Sys.apply` field by field (`apply_rs/sent/evs/net/reproposed`); **`apply_apply`** (two atoms of one replica = one application, §11.3); `Grows` (the history only grows along `Step`/`Reach`); `reachable_induction` |
| `Mono.lean` | `Mono σ σ'` (identity, peer order, flags kept; `crtInstance`, `maxRecvBallot`, `regs` only rise; no instance deleted) for **every handler**, `checkWaiting` by `foldl_inv` over passes; the tactic `mono_close` |
| `Prim.lean` | field lemmas of `setInst`/`bumpRecv`/`bumpCrt`/`updateConflicts`/`getOrDefault`/`modLb`; `recoveryLB_some`/`recoveryLB_none` (its two outcomes) |
| `LbKeep.lean` | bookkeeping provenance: `LbKeep` (no handler but `hRecover`/`startPhase1` creates a bookkeeping or moves its `lastTriedBallot`) and `AccProv` (every acceptance and Accept is at a bookkeeping ballot the replica held before the step), as `KeepProv` for `committedHere`, `recoveryAccept`, `recoveryCommit`, `endWait`, `checkWaitingPass/N`, `checkWaiting`, and the handlers `hPrepare`, `validateHere`, `hValidate`, `hWaiting`, `hCommit`, `hAcceptReply`, `hPreAcceptReply`, `hValidateOK`, `recoverFromQuorum`, `hPrepareReply` |
| `Ballots.lean` | `nextBallot_range`; `hPreAccept_keep`, `hAccept_obl`, `hRecover_obl`, `hPropose_obl`; **`BallotInv`** (bookkeeping ballots, Accepts, acceptances owned; `netSent`) preserved by every `Step`; **`ballotsOwned_reachable`**: the `Inv` conjunct `ballotsOwned` holds of every reachable system |
| `Names.lean` (h109) | **`NamesInv`**: A-id (`(rs i).id = i`), `crtInstance ≥ -1`, A-crt and A-named as `NamesSt (ownerCrt S)` (every held instance, every message sent (`Msg.inst`) and every event (`Ev.inst`) names an `x` with `x.i ≤ crtInstance[x.q]` of the owner; every replica's `crtInstance[q]` ≤ the owner's), A-evInst (a pre-accepted instance is held at status ≠ NONE) and `preAcceptOnce` (as `paCount`); per handler `NKP` (right composition as `LbKeep`, the bound fixed at the step's start), `hPreAccept_facts`/`hPropose_facts` apart; **`ownRowFresh_reachable`**, **`preAcceptOnce_reachable`** |
| `Status.lean` (h109) | **`StatusInv`**: `AbalSt` (Inv. 5 per replica) and every `accepted`/`committed` event's instance held at status ≥ ACCEPTED (`heldDec`); per handler `SKP` (outputs judged at the final state; `commit_chain1/2` for a commit followed by `committedHere`/`checkWaiting`); `rs_high_reachable` (replicas ≥ n never step, so `okName` gives `x.q < n`); **`stableDecided_reachable`**, **`abalDecided_reachable`** |
| `Bal.lean` (h112) | **`BalInv`** (A-bal): per record (`RecBal`) `vbal ≤ bal`, the bookkeeping's `ballot ≤ lastTriedBallot ≤ bal` (equal once its status is ACCEPTED or above), a record at NONE has `bal = -1` or a recovery ballot; every message sent and every event logged at a ballot (`Msg.bal`, `Ev.bal`) leaves its sender holding the instance at `bal ≥` it (`heldAt`); every Prepare at a recovery ballot. Per handler `BKP` (outputs judged at the final state, `BalRaised` carries them forward); `recoveryAccept`/`recoveryCommit` take `liveAt` (`r.bal ≤ lastTriedBallot`, what `recoveryLB` checks just before every call, carried through `modLb` by `BK.LbFix`); `nextBallot_gt`; **`balInv_reachable`**, **`promises_rise`** |
| `Own.lean` (h112) | **`OwnInv`** (A-own): every bookkeeping's `lastTriedBallot` (and its `ballot` once ACCEPTED or above) is its replica's (`ownB i b`: `b % n = i`), and every Prepare, PreAccept, Accept, Commit and Validate (`Msg.obal`) is at a ballot of its sender's; per handler `OKP`; `nextBallot_own`; **`ownInv_reachable`**, **`ballots_owner`** |
| `Self.lean` (h114) | **`SelfInv`** (no self-sends): every message sent goes to another replica, and the sender a message names (`Msg.leader`: the `leaderId` of a Prepare/PreAccept/Accept/Commit/Validate, the `acceptorId` of a RecoverOK) is its sender; per replica `SelfSt` (`id < n`, the first `n - 1` of `peerOrder` exclude `id`); per handler `SO` (outputs only: the intermediate states through `Mono`, which keeps `id` and `peerOrder`), `hMsg_so` taking `LeadOther` (the request's sender is another replica, from the invariant at the delivered message); **`selfInv_reachable`**, **`no_self_sends`** |
| `Prep.lean` (h114) | **`PrepInv`** (the stream order): (`st`) a `preparing` bookkeeping has status NONE; (`msg`) no replica holds a bookkeeping of `x` still `preparing` at a ballot `b` at which it has sent an Accept or Commit `(x, b)` ("once `l` sent an Accept/Commit `(x, b)`, `lb` at `b` is past l. 58"); (`net`) no stream `net l p` holds a Validate `(x, b)` behind an Accept or Commit `(x, b)` (`BadStream`, as a sublist `[ma, mv] <+ net l p`). Per handler `PK` (`PrepKeep`: every `preparing` bookkeeping was one before, same ballot and status; every Accept/Commit output leaves its instance not `preparing`, `AccOut`; no Validate, `NoVal`); `hRecover_fresh` (its one new `preparing` bookkeeping is above the instance's promise, so above every Accept/Commit it sent, A-bal); `RQ` for `recoverFromQuorum`/`hPrepareReply` (outputs `A ++ B`: `A` has no Accept/Commit and its Validates are at a bookkeeping `preparing` before the step, `B` has no Validate); **`prepInv_reachable`**, **`validate_before_accept`** |
| `Reps.lean` (h114) | **`RepInv`** (`prepareReplies` provenance, A-lb's recovery item): for every bookkeeping `lb` of `x` at replica `i` (`RepOK`), each `e ∈ lb.prepareReplies` has `e.x = x`, `e.ballot = lb.lastTriedBallot`, and is `i`'s `selfReply` event with `e.acceptorId = i` or a RecoverOK `(e.acceptorId, i, e)` sent; the acceptors are distinct; the head is `i`'s `selfReply`; a bookkeeping at a recovery ballot holds at least one. Per handler `RKm mo` (new at the initial ballot with none, the same ballot and replies, or `hPrepareReply`'s `m` appended from a new acceptor at a recovery ballot), `hRecover_rk` (its fresh bookkeeping holds its own reply); a delivered RecoverOK's `acceptorId` is its sender by `no_self_sends`; **`repInv_reachable`** |
| `Valid.lean` (h115) | **VU** and **A-rok 5**: **`VInv`** = `rok5` (a RecoverOK, sent or `selfReply`, with `abal vballot > 0` reports status ≥ ACCEPTED), `vc` (a `preparing` bookkeeping with `bal ≤ lastTriedBallot` and its instance decided has a decided head reply), `rk` (a replica that sent an undecided RecoverOK `(x, b)` and now holds `x` decided at promise `b` owns `b`, or an Accept/Commit `(x, b)` was sent to it), `vs` (a Validate `(x, b)` from `l` to `p` follows a RecoverOK `(x, b)` from `p` to `l`), `vm` (a pending Validate `(x, b)` to `p` meets `p`'s instance undecided if `p` is promised `b`). Per handler `DK W τ σ` (every decided instance is the replica's own decision, `bal` = its non-`preparing` bookkeeping's `lastTriedBallot`; or decided in `τ` at the same promise with a compatible bookkeeping, `LbC`; or a handler's exception `W`: `Wa` for `hAccept`/`hCommit`, `Wp` for `hPrepare`, `Wr` for `hRecover`), `NoRok` outputs; `hPrepareReply_validates` (every Validate goes to a quorum acceptor ≠ the coordinator whose reply is undecided: `q_undecided`, l. 53-55 not firing with A-rok 5). "One RecoverOK per `(p, x, b)`" was not needed (`rk` with A-bal replaces it). **`vInv_reachable`**, **`rok5_reachable`**, **`vu_member`**, **`vu_coord`** |
| `Regs.lean` (h115) | **`RegInv`**: every pre-accept and validation event of a replica is registered in its conflicts map for every command of its payload (`updateConflicts` in the same atom, `regs` only grows by `Mono`); per block `NR` (no such event) or `RP` (`Mono` and the events registered in the final state). **`regCovers_reachable`** (the `Inv` conjunct) |
| `Recorded.lean` (h115) | **`SRInv`**: an instance at ACCEPTED has its replica's `accepted x vbal (valOf r)` event, one at COMMITTED or above its `committed` event; per handler `SRK` (undecided, as before, or recorded by an output event), `SameDec`; `validateHere` takes VU (`hValidate_sd` from `vm`, `recoverFromQuorum_sr`/`hPrepareReply_sr` from `vc` and `rok5`). **`stateRecorded_reachable`** (the `Inv` conjunct), **`commitEv_reachable`** (A-commitEv) |
| `Unique.lean` (h116) | **`InitInv`**: with `OwnInit S x c s d` ("`x.q` logged `preAccepted x x.q c s d _`"), every `preAccepted`/`validated` event, every PreAccept/Validate sent, every RecoverOK (sent or `selfReply`) at PREACCEPTED(_EQ) (as `(command, initSeq, initDeps)`) and every record at PREACCEPTED(_EQ) (`cmds = initCmds = some c`, `initDeps = some d`) carries an `OwnInit` triple (`IRec`/`IRep`/`IEv`/`IMsg`, parameterized by the predicate `P`, set to the final system's `OwnInit`); per block `IK P` (state predicate `IRecs P` and output facts, composing over `++` alone); `recoverFromQuorum`'s validated head of `rset Q` from `prepareReplies` (`RepInv`); `hPropose_pa` (its event is its replica's own at its initial ballot). **`initUnique_reachable`** (the `Inv` conjunct; uniqueness from `preAcceptOnce` at `x.q`), `ownInit_of` |
| `Payload.lean` (h118) | **`PayInv`**: with `Pay S x c := c = noop ∨ ∃ s d, OwnInit S x c s d`, per record (`YR`) every `cmds = some c` is `Pay`, `stPREACCEPTED ≤ status → cmds ≠ none`, `initCmds ≠ none → cmds ≠ none`; per bookkeeping (`YL`) `lb.cmds` is `Pay`, `validating ∨ waiting → lb.cmds ≠ none`, `stPREACCEPTED ≤ lb.status → lb.cmds ≠ none ∧ r.cmds ≠ none`, every reply of `prepareReplies` at ≥ PREACCEPTED has a `Pay` command; every Accept/Commit sent, `accepted`/`committed` event and RecoverOK (sent or `selfReply`) at ≥ PREACCEPTED carries `Pay`; every instance a replica pre-accepted or validated (`KOf`) is held with `initCmds ≠ none` (`Hd`). Per block `YB Q K` (state `YSt Q K`, outputs `YO Q`), `YK Q K` for the blocks logging a pre-accept/validation (`K` extended by their instances, `PEv`; the others composed through Regs's `NR`); `hValidateOK`'s `waiting := true` by `modLb_at` (the bookkeeping computed). **`keepsPayload_reachable`** (the `Inv` conjunct), **`payload_reachable`** (A-payload as §11.2 states it), `pay_reachable` (its `Pay` form), `ownInit_unique` |
| `InitRec.lean` (h118) | **`AInit`** (A-init): per record (`ARec E`, `E` the replica's events in the final system) `initDeps = some d ⇒ initCmds = some c` and a pre-accept or validation of `(c, initSeq, d)`; `isPreAccepted status ⇒` a pre-accept with reported value `valOf r` and initial `(initSeq, initDeps)`. Per block `AR E` (state only) for the blocks that do not write `init*`, `AK E` (`AO E os → AR E σ`: the block's events in `E`) for `hPreAccept`, `hPropose`, `hValidate`, `recoverFromQuorum`, `hPrepareReply`; `validateHere` at a PREACCEPTED(_EQ) record rewrites the same triple (`IRecs` of `Unique.lean` and `PUnique (OwnInit S')`, `S'` reachable). **`initRec_reachable`**, **`preAccRec_reachable`** |
| `One.lean` (h117) | **A-one**: **`One.OneInv`** = `msg` (every Accept `(fr, to, a)` sent has `fr`'s `accepted a.x a.ballot ⟨a.command, a.seq, a.deps⟩` event), `src` (every `accepted x b v` of `p` is at a ballot `p` owns, or copies an Accept `(x, b, v)` sent), `st` (per replica `l`, `OSt (ownAccs S l) (S.rs l)`: `ownAccs` its acceptances at ballots it owns; `Fl` a flagged bookkeeping (`preparing ∨ validating ∨ waiting`) is at status NONE; `Uniq` one value per `(x, b)`; `Held` each own acceptance's instance has a bookkeeping at `lastTriedBallot ≥ b`, at `= b` with status ≥ ACCEPTED). Per block `OKBu U σ (σ', os)`: for every list `E` of earlier own acceptances, `OSt E σ → U → OSt (E ++ accs os) σ'`, and the Accepts of `os` are logged in `os` (the accumulator carries the step's earlier acceptances to its later blocks; no state relation needed); preconditions `Undec` (`recoveryAccept`, `endWait`: status < ACCEPTED, from `Fl` and the flag seen) and `NoneAt` (`recoverFromQuorum`, carried from `hPrepareReply`'s `preparing` through its `modLb`s, `ON`). `hAccept` apart: its event is at the sender's ballot (A-own) and the sender is another replica (`no_self_sends`), so not own. **`oneInv_reachable`**, **`acceptIssued_unique`** (`acceptIssued S x b v → acceptIssued S x b v' → v = v'`; axioms propext, Classical.choice, Quot.sound) |
| `Rok.lean` (h119) | **A-rok 1-4** (RecoverOK soundness). **`RokInv`**: `st` (per record `RRec`: `vbal ≤ bal`; a bookkeeping at ACCEPTED or above only on a record at ACCEPTED or above; a PREACCEPTED(_EQ) record is backed by its replica's `preAccepted` event reporting its `seq`/`deps`), `dv` (an `accepted`/`committed` event of `p` at `w` ⇒ `p` holds the instance decided with `vbal ≥ w`), `rep` (a RecoverOK `m` of `p` (`RokBy`: sent by `p` or `p`'s `selfReply`): `p` still promised `≥ m.ballot`, its `vbal` reached `m.ballot` or is `m.vballot` with decidedness reported (`RepSt`); `m.acceptorId = p`, `m.ballot ≥ n`, and the four items `Rok1`-`Rok4`). Per handler `QKP E τ p` (`RSt` with the events `E` plus the outputs', `VRel`: `bal`, `vbal`, decidedness only rise, and `vbal` is kept with its decidedness or reaches the old promise; outputs: `LowOut` against the block's input (an acceptance/commit at `w ≥` the promise or at the decided `vbal`; a pre-accept only at an initial promise), `DvOut` at its final state, `NoRok`); `hPrepare`/`hRecover` apart (`QKQ`, `NewSt`), their replies' items from the pre-state: `stateRecorded` (1), `dv` (2), `evPA` + `RRec` + `IRec`/`initUnique` + `preAcceptOnce` (3, 4: `pa_eq`, `pa_triple`). `liveAt` threaded as in `Bal.lean`. **`rokInv_reachable`**, **`rok_reachable`** (items 1-4 for `recReply S m`, sender `m.acceptorId`), `rok1_reachable`..`rok4_reachable`. No A-one, no A-init needed (the record-level pre-accept fact is `RRec`'s third part). |
| `Deps.lean` (h121) | **A-deps**: `DLe d d'` (pointwise `getD _ (-1)` order), `DOk d` (`length = n`, every `getD j (-1) ≥ -1`). **`DepsInv`**: every `preAccepted x b c s d v` event has `DOk d ∧ DOk v.deps ∧ DLe d v.deps`. `updateAttributes` as two folds of named steps (`uaRow` = `kRaise` then `raise` at `d2Of`; `uaSeq`; `ua_eq` by `rfl`), `raise_urel`/`raise_hit`, `ua_dok` (a well-formed vector stays so and only rises), generic `foldl_rel`/`foldl_hit`. Per step (`step_evs`): no new event, or the events of one replica's outputs, which are `PAOK` (each pre-accept's reported deps are `updateAttributes` over the replica's conflicts map at the step's start, of well-formed deps) and `PAOne` (one pre-accepted instance per step); `hPropose_paok`, `hPreAccept_paok` (the PreAccept's deps are its owner's initial deps, `InitInv.msg`, so `DOk` by `DepsInv`), every other handler by `hMsg_nk`/`hRecover_nk` (`OutOK`: no pre-accept). **`depsInv_reachable`**, **`deps_reachable`** (A-deps as §11.2 states it, for events), **`preAcceptDeps_reachable`** (PreAccepts sent) |
| `Cover.lean` (h121) | **`preAcceptsCover`** (Inv. 8) under `[LawfulEpCmd C]`. **`ua_cover`**: `Registered σ y c'`, `conflictBatch c' cmds`, `y.q < n`, `|deps| = n` ⇒ `inDeps (updateAttributes σ cmds seq deps).2 y` (by `conflict_cover`: the key entry `keyCand_ge`, or `d2Of`'s `lastOf_ge`); `ev_row_lt` (an event's row is `< n`: A-named + `rs_high_reachable`); `cover_new` (a step's new pre-accept covers the replica's earlier ones: `RegInv` at the step's start); **`preAcceptsCover_reachable`** (the `Inv` conjunct). Axioms of all three exported theorems: propext, Classical.choice, Quot.sound |
| `LbPA.lean` (h122) | **A-lb, PA phase**. **`LbPA.PAInv`** = `msg` (every PreAcceptOK `(fr, to, a)` sent has `fr`'s `preAccepted a.x a.ballot c s d ⟨c, a.seq, a.deps⟩`), `one` (a stream holds at most one PreAcceptOK per instance, `countP (isPARx x) ≤ 1`), `st` (`PAOK`: a PREACCEPTED(_EQ) bookkeeping of `x` at `l` has `lastTriedBallot = x.q`, `x.q = l`, `l`'s own pre-accept `(c, s0, d0)` with `lb.cmds = some c`, and a list `L` of `preAcceptOKs` distinct `(replier, reply)`, each reply sent to `l` about `x` at `x.q` and delivered (no PreAcceptOK for `x` left in `net replier l`), `(lb.seq, lb.deps) = mergeAll s0 d0 L`, `allEqual ⇒` every reply is `(s0, d0)`). Per handler `PAKm mo τ σ` (every PREACCEPTED(_EQ) bookkeeping was one of `τ`'s with the same ballot, payload and counters, or `hPreAcceptReply`'s `m` counted, `PACount`), outputs `NoPAR`; `hPropose_pa` (the fresh bookkeeping with its event), `hPreAccept_pa` (its PreAcceptOK only at an instance held at NONE or not held, with its event); `recoverFromQuorum` takes `NP` (its bookkeeping not PREACCEPTED, from `PASt`: `hPrepareReply`'s `recoveryLB` ballot is not initial). Step lemma `PAInv.apply` from a system with shrunk streams (`PAInv.shrink`), `ParOK` outputs. **`paInv_reachable`**, **`lbPA_reachable`** (the §11.2 statement, repliers `≠ l`, each with its pre-accept reporting its reply). No record clause: `pa_triple` at the counting step gives `r.initSeq = s0`, `r.initDeps = some d0`. |
| `Ack.lean` (h123) | **A-ack** and **`ackSound`**. `NA` (no AcceptOK among the outputs, state-free, composes over `++`; per block `*_na` as Regs.lean's `NR`) for every handler but `hAccept`; `hAccept_cases` (no output; at a committed instance the AcceptOK at its OLD promise `r.bal`; or the acceptance and the AcceptOK at `m.ballot`). **`AckInv`** (A-ack's history part): every AcceptOK `(x, b)` sent by `fr` has `fr`'s `accepted x b v`, or `fr`'s `committed x b' v` with `b' ≤ b` (committed case: `commitEv_reachable` + `promises_rise` at the pre-state). **`ackInv_reachable`**, **`ackWeak_reachable`**. `CommitDom S` (a commit at `b'` fixes every Accept at `b ≥ b'`), `AChosen S` (A-chosen as a hypothesis), `commitDom_of` (from `chosenSafe`, `fastSafe`, A-chosen), `ackSound_of` (`AckInv ∧ CommitDom ⇒ ackSound`), **`ackSound_of_safe`** (the `Inv` conjunct of a reachable `S` with `chosenSafe S`, `fastSafe S`, `AChosen S`). Axioms: propext, Classical.choice, Quot.sound |
| `WaitK.lean` (h123) | **A-waitK**. `NW` (no Waiting sent) per block, `WOut` (every Waiting sent has its `waitingSent` among the outputs: `hValidateOK_wo`, `recoverFromQuorum_wo`, `hPrepareReply_wo`). State `WSt W σ` (every record with `waitingK > 0` has `W x k`, `k ≥ waitingK`), per block `WSt W τ → WSt W σ` (`setInst_le` for `{ r with … }` of the held record, `setInst_zero`, `setInst_W`); `WB` (given the block's own `waitingSent` events in `W`) for `hValidateOK` and its callers; `hWaiting` given its delivered message's event (`WBS`, `netSent`). **`WInv`** (`st`: `WSt (WE S)` per replica, `WE` = some replica's `waitingSent`; `msg`: every Waiting sent backed by its sender's `waitingSent`), **`wInv_reachable`**, **`waitK_reachable`** (A-waitK as §11.2 states it). Axioms: propext, Classical.choice, Quot.sound |
| `Quorum.lean` (h125) | **Quorum counting**, generic: `inter_count` (two duplicate-free `List Nat` below `n` share at least `|A| + |B| - n` members: `A.length + B.length ≤ (A.filter (· ∈ B)).length + n`), `filter_len_split`, `filter_len_mono`. **`ActInv`** (every event's replica and every message's sender is `< n`: only replicas `< n` step), **`actInv_reachable`**, `ev_replica_lt`, `sender_lt`. For `chosenSafe` and `waitingExcludesFast` too |
| `FastQ.lean` (h125) | **A-fastQ**. `NF` (no `fastCommit` among the outputs; per block `*_nf`, Ack.lean's `NA` blocks copied, `hAccept_nf` from `hAccept_cases`); `hPreAcceptReply_fast` (a `fastCommit x v` output ⇒ `FastCase`: `x = m.x`, the record and its PREACCEPTED(_EQ) bookkeeping, `m.ballot = lastTriedBallot`, `allEqual`, `m`'s attributes the record's `init*`, `fastQuorumReplies ≤ preAcceptOKs + 1`, `v = ⟨lb.cmds.getD [], r.initSeq, r.initDeps.getD []⟩`); `fast_new` (at the pre-state: `lbPA_reachable`'s list `L` plus the delivered replier, new by the stream facts; `pa_triple`, `initUnique` for the payloads). **`FQInv`** (`∀ x v, fastCommitted S x v → FastQ S x v`), `FastQ.mono` (reads `evs` only), **`fqInv_reachable`**, **`fastQ_reachable`**: `x.q` logged `preAccepted x x.q v.cmds v.seq v.deps v`, and a duplicate-free list `P` of `≥ n - e - 1` replicas `≠ x.q`, each logged `preAccepted x x.q v.cmds s d v` (ballots explicit: the initial one) |
| `FastSeen.lean` (h125) | **`fastSeen`** (Inv. 7) with no induction, from A-fastQ, A-rok 3-5 and `initUnique` of the same state: `q_undec` (a recovery quorum with `decidedAtMax Q = false` has every reply `< ACCEPTED`: `foldl_max_facts`, A-rok 5), `rep_acceptor_lt` (a RecoverOK's acceptor is `< n`, RokInv's `RepAll` + `ActInv`); count by `inter_count` on `Q`'s acceptors and `x.q :: P` (`x.q ∉ Q`, l. 56); values by A-rok 4 + rset's filter + `initUnique`. **`fastSeen_reachable`** (the `Inv` conjunct). Axioms of `fastSeen_reachable`, `fastQ_reachable`, `inter_count`: propext, Classical.choice, Quot.sound |
| `LbAcc.lean` (h124) | **A-lb, ACCEPTED phase, value part**. **`LbAcc.AccInv`**: an ACCEPTED bookkeeping of `x` at `l` has `l`'s event `accepted x lb.lastTriedBallot (lbVal lb)` (`lbVal lb = ⟨lb.cmds.getD [], lb.seq, lb.deps⟩`). Per handler `AKP τ (σ, os)`: every ACCEPTED bookkeeping of `σ` was one of `τ`'s with the same ballot and value (`AF`), or its acceptance is in `os` (`accEv`: the slow path and `recoveryAccept` log it with the write); `recoverFromQuorum`'s write of `cmds/seq/deps` is on a bookkeeping not ACCEPTED (`NA`, from One's `Fl`: `hPrepareReply` reaches it only `preparing`). **`accInv_reachable`**, **`lbAcc_reachable`** (§11.2's statement: `lb.ballot = β`, the event, and `r.bal ≤ β ∧ r.status < COMMITTED ⇒ r.vbal = β ∧ valOf r = lbVal lb`; the record part is not inductive: Rok's `dv` at the event gives `β ≤ r.vbal`, `RecBal` `r.vbal ≤ r.bal ≤ β`, `stateRecorded` + `acceptIssued_unique` the value) |
| `LbFlag.lean` (h124) | **A-lb, recovery item, "no Accept/Commit at β while flagged"** (all three flags; `Prep.lean`'s `msg` was `preparing` only). **`LbFl.CmInv`**: every Commit `(x, b)` a replica sent is One's `Held` there (its bookkeeping at `lastTriedBallot ≥ b`, at status ≥ ACCEPTED if `= b`). Built on One's `OSt` lemmas through `HSt E σ` (pairs held; `ost_of`/`hst_of`: the same pairs with one constant value satisfy `OSt`, `Uniq` trivial) and per block `CKBu U σ p` (every `HSt E σ` extends by the block's Commits, `cms`); only the Commit-sending blocks are re-traversed (`recoveryCommit`, fast path, `hAcceptReply`, and what calls `checkWaiting`/`recoverFromQuorum`), the others are One's `OKB` with Commit-free outputs (`CKBu.ofOKBu`). **`cmInv_reachable`**, **`lbFlag_noAccept`** (a flagged bookkeeping at `β` ⇒ no Accept/Commit `(x, β)` sent by its replica: Accepts by One's `ownAccs`/`Held`, Commits by `CmInv`, against `Fl`) |
| `LbNet.lean` (h124) | **A-lb, ACCEPTED counting, stream facts.** `stream S fr to` (what `fr` sent `to`, in order; `stream_apply`), **`NetSub`** (`net fr to` a sublist of it), **`PeerInv`** (`peerOrder` nodup: `rot_inj`, `Mono` keeps it) and `bcastTo_nodup`; per block `SKBu U σ p` (`Mono`, no AcceptOK sent, and for every `HSt E σ`: the block's Accepts are at pairs not in `E` with at most one per recipient and pair, `AccNew`, and their pairs are held at the end; `acc_core` for the two acceptances, the rest as `LbFlag.lean`); **`AccOnce`** (`stream l p` holds at most one Accept `(x, b)`: earlier Accepts' pairs are held, One, `sentPairs`), **`AokTok`** (`#AOK(x,b) in stream p l + #Accept(x, ≥b) in net l p ≤ #Accept(x, ≥b) in stream l p`: `hAccept` answers its sender with an AcceptOK at its promise `≤` the Accept's ballot, `hAccept_outs'`, and nothing else sends one); `*_reachable` for each |
| `LbCnt.lean` (h124) | **A-lb, ACCEPTED phase, counting.** Per handler `AK τ σ` (every ACCEPTED bookkeeping counts nothing yet or was one of `τ`'s with the same ballot and `acceptOKs`; the building blocks are `LbAcc.lean`'s with the count in place of the value), `hAcceptReply_cnt` (its `m` counted once more, at `m`'s ballot). **`LbCnt.AccCnt`**: a list `L` of `acceptOKs` distinct repliers, each with fewer AcceptOKs `(x, β)` left in `net p l` than in `stream p l`. `aok_le_one` (a replier sent at most one AcceptOK `(x, β)`: `AokTok` + `AccOnce` + One's `Held`, `l` sent no Accept for `x` above `β`), so a counted replier has none left and the newly counted one (its AcceptOK at the head) is new. **`accCnt_reachable`**, **`lbAccCount_reachable`** (§11.2: `L.length = acceptOKs`, nodup, each `p ≠ l` sent `(p, l, AcceptOK ⟨x, β⟩)`, none left in `net p l`) |
| `LbQ.lean` (h124) | **A-lb past l. 57, the non-inductive part.** `LowInv` (every event's replica and every sender is `< n`; ⚠ Cover's `ev_row_lt` is about the instance's row, not the replica), `quorum_meet` (two nodup lists of replicas `< n` with more than `n` members meet), `bmaxOf` lemmas (`fmax_*`), `decided_in_quorum` (a decided reply of a recovery quorum makes `decidedAtMax`: it is at `bmax`, or the reply at `bmax > 0` is decided by A-rok 5). **`noSlowBelow_reachable`**: `recQuorum S Q x β ∧ reaches57 Q x ⇒ ∀ b < β, ¬ slowChosen S x b v` (A-rok 2 at the meeting replica) |
| `ValidateFinds.lean` (h126) | **`validateFinds`** (Lemma 9) under `[LawfulEpCmd C]` and `isNop (noop : List C) = true` (finding below). Two new auxiliary invariants: **`VF.CrtInv`** (every pre-accept/validation event of `p` about `y` has `y.i ≤ (rs p).crtInstance y.q`: `invalidating` scans only up to the scanner's own `crtInstance`; Regs.lean's shape, `RC` = `Mono` + per-output `CrtOut`, writers `hPreAccept`/`validateHere` (`bumpCrt`) and `hPropose` (`hPropose_facts`, `NamesInv.low`)) and **`VF.ISInv`** (every record with `initCmds ≠ none` has `initDeps ≠ none`; state predicate `IS` per block, every handler). The step: only `validateHere` logs a validation, first in its step; `VO` = no validation (`NV`), or outputs `A ++ [validated x … (invalidating σ0 x c D)] ++ B` with `NR A`, `NR B` and `Fx x τ σ0` (`σ0` agrees with the pre-state off `x`: `bumpRecv`, `getOrDefault`/`modLb` at `x`); `VFP` (the conjunct on list splits `evs = L1 ++ v :: L2`) by `VFP.apply` (a second pre-accept/validation in the step's new events contradicts `countP PVp = 1`). `core`: scan membership (`mem_invalidating`, `inDeps_false_ge`) with A-named (`ev_row_lt`), `CrtInv`, `keepsPayload`, A-commitEv (committed: `c'` or Nop, `conflictBatch_symm`), else `Hd` (Payload) + `ISInv` + A-init + `initUnique`. **`validateFinds_reachable`**; axioms propext, Classical.choice, Quot.sound |
| `Origin.lean` (h126) | Parts of **`decidedOrigin`** (Props. 17-18) needing no A-lb ACCEPTED/past-l. 57: **`Origin.fastOrigin_reachable`** (`fastCommitted S x v → unionOfQuorum S x v`: A-fastQ's `x.q :: P`, `n - e ≥ n - f`, all reporting `v`, `unionDeps_same` with A-deps' `DOk v.deps`); **`Origin.mergeAll_union`** (the slow path's `mergeAll s0 d0 L` deps are `unionDeps (d0 :: L's deps)` for `d0` of length `n`, entries `≥ -1`). Axioms: propext, Classical.choice, Quot.sound (`mergeAll_union`: propext, Quot.sound) |
| `LbQ2.lean` (h128) | **A-lb past l. 57, the inductive part.** Per replica `QSt Rp E σ` (`Rp` the history's RecoverOKs, `E` the replica's events of the step's final system, so every block's outputs are in `E`): every bookkeeping is `QLb` = (prep) `preparing ⇒ ¬validating ∧ ¬waiting ∧ (|prepareReplies| < n - f ∨ = 1)` and (flag) `validating ∨ waiting ⇒ G`: with `Q = take qSize prepareReplies`, `qSize = n - f ≤ |prepareReplies|`, `Q` distinct acceptors each `Rp`, at `x` and `β`, `reaches57 Q x`, `rmax = |rset Q| ≥ qSize - e`, the value the head of `rset Q` with `E (validated x β head inv)`, `validateOKs` nodup `⊆ Q`'s acceptors, `waiting ⇒ qSize ≤ |validateOKs| ∧ E (waitingSent x rmax)`. Per block `QB Rp E (σ, os)` (`EO E os → QSt σ ∧ WO os`, `WO`: every `waitingSent x k` output has its quorum, `WQ`), `QB.seq`. Writers: `recoverFromQuorum` under `Pre` (`dam_false`: its two `find? = none` give `decidedAtMax = false`; `not_inQuorum`; the code's `R` is `rset Q` by defeq; `qlb_new`), `hValidateOK` (`inQuorum_mem`, the `!contains` check; `modLb3` for its three `modLb`s), `hPrepareReply` (append past `qSize`; fires with `|prepareReplies| = n - f` by (prep) and `2 ≤ n - f`, which a delivery gives: sender ≠ receiver, both `< n`; provenance from RepInv at the pre-state, `PRok`), flag clears; `hPreAcceptReply`/`hAcceptReply` by One's `Fl` (`off_of_fl`). **`QInv`** (`∀ l, QSt (recReply S) (l's events) (S.rs l)` and every `waitingSent x k` event has `WQ`), **`qInv_reachable`**; **`lbQ_reachable`** (§11.2's list for a `validating ∨ waiting` bookkeeping: `qSize = n - f`, `recQuorum S Q x β`, `reaches57`, `rmax = |rset Q| ≥ qSize - e`, value = head of `rset Q` validated by `l` at `β`, `validateOKs` nodup `⊆ Q`, `waiting ⇒` all of `Q` in `validateOKs` (`all_of_nodup`) and `waitingSent x rmax` logged, and with `noSlowBelow_reachable` no value slowChosen below `β`), **`waitingQ_reachable`** (every `waitingSent x k`: `∃ Q b, recQuorum S Q x b ∧ reaches57 Q x ∧ k = |rset Q|`). Axioms: propext, Classical.choice, Quot.sound |
| `WaitFast.lean` (h128) | **`waitingExcludesFast`** (Lemma 12) under `[LawfulEpCmd C]`, no induction but `OwnRep`: **`WaitFast.ownRep_reachable`** (an owner's pre-accept of its own instance reports its initial attributes, `v = ⟨c, s, d⟩`: `hPropose_own`; a PreAccept's receiver is never its instance's owner, `hPreAccept_ev` + `ballots_owner` + `msg_row_lt` + `no_self_sends`). Counting: `R` = acceptors of the wait's `rset Q` (each pre-accepted `x'` reporting `d'`: A-rok 4, `rset`'s filter, `initUnique`), `F = x.q :: P` (A-fastQ), `x'.q`; pairwise disjoint by Inv. 8 (`preAcceptsCover`) and `reaches57`; `x'.q :: (R ++ F)` nodup below `n`, so `k ≤ e - 1 ≤ n - f - e`. **`waitingExcludesFast_reachable`** (the `Inv` conjunct). Axioms: propext, Classical.choice, Quot.sound |
| `Laws.lean` (h129 addition) | the field `noop_isNone` of `LawfulEpCmd`; **`isNop_noop`** (`isNop noop = true`). `ValidateFinds.lean`: every `hnop : isNop noop = true` binder dropped (the one use is `isNop_noop`), so **`validateFinds_reachable [LawfulEpCmd C] (S) (hR) : validateFinds S`** takes no extra hypothesis |
| `OriginInv.lean` (h129) | **`decidedOrigin_reachable`** (Props. 17-18, the `Inv` conjunct, under `[LawfulEpCmd C]`). The conjunct is its own invariant (`OI.Org S x v` reads events only). Per block (Payload.lean's shape over a predicate `P : InstId → Val C → Prop`, at the top the post-state's `Org`): `ZOK P os` (every accepted/committed event and Accept/Commit of `os` has a `P` value, or its `recAccept` is in `os`: l. 64/73), state `ZSt P σ` (every reply at ≥ ACCEPTED a bookkeeping holds has a `P` value) carried by Reps.lean's `RK` (`ZSt.of_rk`) and `hPrepareReply`'s append (`ZSt.modLb_app`); at the step's start by `RepInv` + A-rok 1 + the IH (`zst_pre`). Writers: copies (IH); fast path `FastCase` + `fast_new` ⇒ A-fastQ at the pre-state ⇒ `union_of_fastQ`; slow path `SlowCase` + **`slow_new`** (`lbPA_reachable`'s `L`, the coordinator's own pre-accept and the delivered replier, new as in `fast_new`; `initUnique` for payloads; `mergeAll_union` + `foldl_append`); `hAcceptReply` by `lbAcc_reachable` (both values are `lbVal lb`, accepted at β); `recoveryAcceptNop` by `isNop_noop`. Axioms: propext, Classical.choice, Quot.sound |
| `Safe.lean` (h136) | **Strict VB**: `Safe.VBs` (a RecoverOK reports `vballot < ballot`), **`Safe.vbs_reachable`** (Chosen.lean's VB with `<`: `NewSt`'s `r.bal < e.ballot`). The static half of Paxos safety, from history-only hypotheses: `Safe.AJ` (an Accept's justification: initial ballot, or a `recQuorum` at `b` and one case per recovery line: l. 53-55 decided reply at `bmax`; undecided at `bmax` and l. 56/79 (`x.q` answered undecided), l. 57/59-60 (`|rset| < |Q| - e`), l. 64/72-73 (head of `rset`), l. 65/70/74 (`NoFastW`: a committed non-Nop conflicting `y ∉ D` without `x`; or `y`'s initial triple conflicting, `x ∉ d'`, and `y.q ∉ Q ∧ |rset| ≤ |Q| - e` (Lemma 11) or a `waitingSent y k`, `k > n-f-e` (Lemma 12)), l. 76-78 (a decided reply)); `JustInv S` (every `acceptIssued` has `AJ`); `FX` (a fast commit is `x.q`'s `committed x x.q v`, and `x.q` never `accepted x x.q _`); `FNN` (fast payload not a Nop). **`Safe.accept_safe`** (`[LawfulEpCmd C]`, Reachable, JustInv, FX, AChosen, visibility, FNN ⇒ every Accept at `b'` carries every value slow-chosen at `b ≤ b'` and the fast value; strong induction on `b'` via `accept_safe_lt`), **`chosenSafe_of`**, **`fastSafe_of`**, **`agreement_of`** (chosenSafe + fastSafe + AChosen), **`agreement_ackSound`** (with `ackSound_of_safe`). **`Safe.fnn_reachable`** (FNN of every reachable system: `ownNN_reachable`, an owner's pre-accept of its instance is a proposal batch, `isNop_props` from Step.propose's premise). Helpers: `fast_unique`, `slow_acc`, `init_accept` (an Accept at an initial ballot is `x.q`'s acceptance at `x.q`), `noSlow` (`noSlowBelow_reachable` from `decidedAtMax Q = false` alone: its proof reads nothing else), `fq_rset` (fast-quorum members of an undecided Q are in `rset Q`), `nofast_b1` (Lemma 11's count: `y.q` is in the fast quorum, Inv. 8 at `y.q` with `OwnRep`). Axioms: propext, Classical.choice, Quot.sound. |
| `FastGuard.lean` (h139) | **The agreement/visibility cycle broken** (design: h139/design.md). `FG.XF S x v` (`x.q` pre-accepted `x` at `x.q` reporting `v` with initial `(v.seq, v.deps)`, never accepted `x` at `x.q`, every RecoverOK of `x.q` above `x.q` decided), `FG.Bl` (a replica that can never join a fast quorum for `v`: Bl1 an undecided RecoverOK outside `rset`'s filter, Bl2 a pre-accept of a conflicting `y ∉ v.deps` without `x` in its reported deps, Bl3 a validation of a conflicting `y ∉ v.deps` with no earlier pre-accept of `x`; stable, `bl_mono`), `FG.ManyBl` (> e of them), **`FG.FG S`** (`XF ∧ ¬ManyBl` ⇒ every Accept and Commit of `x` is `v`). `fast_noMany` (a fast quorum meets every e+1 replicas: rok3, Inv. 8, VC), **`fastSafe_of_fg`** (needs `FX`), **`chosenSafe_of_fast`** (`accept_safe`'s slow half, from `fastSafe`, no visibility, no FX), `cho_step` (A-chosen's step read against the pre-state: every commit of the post-state is `Ch` of the pre-state or a fast commit of the step), `own_new` (a new owner pre-accept names an instance nothing in the pre-state names), `fg_step`/`fg_static` (static strong induction on the Accept's ballot, one case per `AJ` line; l. 65/70's committed `y` through `Vis.side` + Lemma 9 + the commit events of `x` fixed by the pre-state's `FG`), `fg_succ`, **`fgA_reachable`** (`FG ∧ AChosen` of every reachable system, given `JustInv` and `FX` of every reachable system), **`safety_of_just`** (`chosenSafe ∧ fastSafe ∧ agreement ∧ ackSound ∧ visibility` of every reachable system, given `∀ S, Reachable S → JustInv S` and `∀ S, Reachable S → FX S`) |
| `FastExcl.lean` (h142) | **`FX` of every reachable system** (`fx_reachable`): a fast commit of `x` is `x.q`'s `committed x x.q v`, and `x.q` never accepts `x` at `x.q`. **`FXP.FXI`** (after a fast commit: the commit at `x.q`, One's `Held` at `(x, x.q)`, no own acceptance there, `NoAt`). Key lemma `FXP.keep`: One's per-block `OKBu` applied with the pair `(x, x.q)` added under two different values (`v1 ≠ v2`): a held pair with no acceptance stays held and the block accepts nothing there (`Uniq` would give both values). `hPreAcceptReply_fx` (`FXo`: a new `fastCommit` comes with `committed x lastTriedBallot v`, `lastTriedBallot = x.q` by the `isInitialBallot` guard, no own acceptance before (`Held` vs the PREACCEPTED bookkeeping), held after (`fast_tail`: the COMMITTED write, then `committedHere`/`checkWaiting` by `keep`)); `hAccept`: its acceptance is at its sender's ballot, sender ≠ receiver. Axioms: propext, Classical.choice, Quot.sound |
| `ValidSound.lean` (h142) | **`vsInv_reachable`** (`VSd.VSInv`): every entry `(q, i, st)` of a `validated x b c s D inv` names `y ≠ x` with `inDeps D y = false`, and if `st ≥ COMMITTED` a commit of `y` (`commitIssued`) non-Nop, conflicting with `c`, `x ∉` its deps; else `initOf y c' s' d'`, `c'` conflicting with `c`, `x ∉ d'`. `inv_mem` (membership in `invalidating`), `core` at the pre-state off `x` (`VF.Fx`: A-commitEv, `ISInv`, A-init, `ownInit_of`), the step by ValidateFinds' `VO` |
| `Just.lean` (h142) | **`justInv_reachable`** (`Safe.JustInv` of every reachable system). `JI.JInv` = every replica `JSt` and every acceptance `AJ`. Per block `JB T l (σ, os)` over the final system `T` (LbQ2/VisRA shape): from LbQ2's `QSt` (`G`), VisRA's `VSt` (committed record's commit logged) and `JSt` (bookkeeping `inv` entries from logged validations of `x`, `prepareReplies` RecoverOKs of `x` at the ballot, `waitingK` backed by a `waitingSent`), the state is `JSt` and every acceptance output is `AJ`, `AJr` (AJ's recovery part) or at `x.q` (`aj_of` with `ballotsOwned`). `JB.seq` takes the first block's `QB`/`VB` (LbQ2's, VisRA's lemmas) for the intermediate states. Call sites: l. 55 `ajr_cD`, l. 56 `ajr_56` (`q_undec`), l. 57/59-60 `ajr_u2`, l. 64/72-73 `ajr_head`, l. 65/70/74 `ajr_nf` with `nofast_k`/`nofast_70` (ValidSound's `KS` + `initUnique` of the validators' payload against `l`'s own validation of the head; l. 70 conflict through `Pay` + `ownInit_unique`), l. 76-79 `ajr_late`/`ajr_56`. `hAccept`'s acceptance copies an Accept (One's `msg`, the IH). |
| `Model/Results.lean` (h142; linking) | **`epaxosStar_model_safe`** (`∀ S, Reachable S → agreement S ∧ visibility S`, every `EpN`, every `[LawfulEpCmd C]`) and **`epaxosStar_inv`** (`∀ S, Reachable S → Inv S`, all 19 conjuncts), from `safety_of_just justInv_reachable fx_reachable` and the `_reachable` theorems. `#print axioms` of both: propext, Classical.choice, Quot.sound. Collection `etc/tcb-collections/epaxos-star.txt` (roots `Model/Results`; empty baseline) |
| `VisVP.lean` (h135) | **VP** (ValidateOK provenance): `VPInv` (every ValidateOK `m` sent: its acceptor logged `validated m.x m.ballot c s d m.inv`). `NVK` (no ValidateOK among the outputs; Ack.lean's `NA` blocks copied for the kind `validateOK`, plus `hAccept_nvk`), `VokOut`/`hValidate_vok` (validateHere's reply is `⟨σ.id, x, b, inv⟩` beside its event; A-id). **`vpInv_reachable`** |
| `VisCover.lean` (h135) | **VC**: an earlier registering event (pre-accept or validation, `Ev.regOf`) of `p` is covered by `p`'s later pre-accept of a conflicting other instance. `step_pv` (one case analysis per step giving `PAOK`, `PAOne` and `VO` of the same outputs), `VCP` on list splits (ValidateFinds' `VFP` shape), `two_new` (two registering outputs of one step: both pre-accepts of one instance, or impossible by `VO`). **`vc_reachable`** (by history index `j < i`) |
| `VisRA.lean` (h135) | **RA**: **`recAccept_reachable`** — a `recAccept x b v` of `l` stands on a nodup list `V`, `|V| ≥ n - f`, each member validated `x` at `b` reporting an `inv` every key of which `l` logged committed with a Nop or with `x` in its deps; and `l` validated `x` at `b` with `v`. LbQ2.lean's shape over `A` (the final system's events): per record `VRec` = bookkeeping `VLb` ((u) counted acceptors' validations with `inv` keys ⊆ `lb.inv`, `addInvalidating` keeps keys; (f) flagged ⇒ `qSize ≥ n - f`, `validateOKs` nodup, `β ≠ x.q`, `l`'s own validation of the value; (w) waiting ⇒ `qSize ≤ |validateOKs|`) and a committed record's commit logged (Recorded's `SRrec` commit part, carried here because `endWait` reads it at intermediate states); per block `VB`; `hValidate` takes VU (`vm`) for `validateHere`'s overwrite, `recoverFromQuorum` its record `< COMMITTED` (recoveryLB). `raInv_reachable` |
| `Visibility.lean` (h135) | **`visibility_of_agreement [LawfulEpCmd C] (S) (hR : Reachable S) (hag : agreement S) : visibility S`** — at one state. `side` (by `decidedOrigin`: `n - f` replicas each with `PE`: a pre-accept whose deps the value covers (`inDeps_union`, A-deps) or a validation of the value (RA + `initUnique`) with resolved `inv`); `quorum_meet`; `pair`: pre×pre `preAcceptsCover`; val × earlier event `vf_side` (`validateFinds`, then `agreement` turns a resolved/committed `y` into the committed value, not a Nop); val × later pre-accept VC. `Results.lean`'s `epaxosStar_model_safe` drafted as a comment at the end of the file |
| `Chosen.lean` (h129) | **A-chosen**, as a step lemma: **`aChosen_step`** (`Reachable S → AChosen S → chosenSafe S → fastSafe S → Step S S' → AChosen S'`, Ack.lean's `AChosen`) and **`aChosen_init`**; in the final induction prove `chosenSafe`/`fastSafe` of the pre-state first (as `ackSound`). Same block shape as OriginInv over `P : InstId → Int → Val C → Prop` (`COK P i os`: every committed event/Commit is `P` at its ballot, or `fastCommit`ted in the same outputs at the owner `i`: `FA`; state `CSt`: replies at ≥ COMMITTED have `P` at the bookkeeping's ballot, carried by `RK`). Writers: `hCommit` (IH), fast path (`FastCase` ⇒ lbPA's `x.q = l`, so the `fastCommit` output is `fastCommitted` in the post-state), `recoveryCommit` from a reply (A-rok 1 + **`VB`**), `hAcceptReply` (**`AC.acc_chosen`**: `lbAcc_reachable` + `lbAccCount_reachable` + the delivered replier, new by its stream; A-ack weak at each: all accepted at β ⇒ `slowChosen x β` (A-one for the value), else one committed `v''` at `b' ≤ β` ⇒ IH and `commitDom_of` ⇒ `v'' = lb`'s value). New auxiliary fact **`recReply_vballot_le`** (`AC.VB`: every RecoverOK has `vballot ≤ ballot`; Rok.lean's `QKP`/`QKQ` per handler, `NewSt` + A-bal's `vbal ≤ bal`), needed for `b₀ ≤ β` at `recoveryCommit`. No `LawfulEpCmd` needed. Axioms: propext, Classical.choice, Quot.sound |

**The proof pattern, for the next conjuncts** (`Ballots.lean` is the template): a system invariant
`XInv` with (a) a per-replica part, (b) facts about every message sent and every event; a lemma
`XInv.apply` saying a replica step keeps it if its new state and its outputs meet obligations stated
against the pre-state; per handler, an obligation lemma proved through the building blocks
(`committedHere`, `recoveryAccept/Commit`, `endWait`, `checkWaiting`, ... each in the
right-composition style of `Mono`/`LbKeep`, `KeepProv.seq/pre/of` for outputs); then
`reachable_induction`. Practical lessons, each cost a build round:
- `dsimp only` after `unfold` turns the handlers' `let (σ, o) := e` into projections, and after a
  `split` again (the branches' `(a, []).1`);
- in a goal-directed `exact`, give the record of a `setInst` as `_` and the side proofs as `(by …)`
  (postponed), never `rfl` (elaborated first, it fixes the record wrongly) and never in a `have`
  with `_` in its type;
- a tactic that tries `exact`/`apply` and fails on these terms must run `with_reducible` and never
  try a lemma whose conclusion is a structure literal (`{ τ with … }`): the unifier's eta for
  structures unfolds the handlers (timeouts at `whnf`, reported at the theorem's first column);
- long structure literals in a term must fit on one line (a continuation line at a smaller column
  ends the literal).
- (h109) a side proof about a `_` record given as `id` or `rfl` is elaborated first and fixes the
  record to the old one: write `(by rfl)` / `(fun h => by exact h)`; likewise `h.of_inst rfl` against
  an unknown state fails (a dedicated lemma, `SK.crtSet`, works); `outs_split`'s `apply And.intro`
  also splits a conjunction-valued output predicate, so close its goals with `all_goals first | …`.
- (h114) `exact foo ..` against a goal `P τ os` where `P` is a `def` unfolding to a `∀` fills the
  `∀`'s binders too: give the explicit arguments as `_`. Inside an anonymous constructor, a lambda
  whose body is `by tac` must be parenthesized when a `,` follows (`fun h => (by cases h), …`), else
  the tactic block swallows the rest. A `have h := lemma … _ …` whose `_` is a record fails ("failed
  to infer `have` declaration type"): state a tail lemma over a generic state (`rc_tail_so`,
  `wait_tail_pk`, `wK`) and `exact` it. Over an output list, the `Mono`-based composition (`SO`) is far
  cheaper than carrying an `OK`-style state relation: `Mono` is proved for every block already.
- (h115) a lemma whose conclusion is `∀ o ∈ os, ∀ q a, o = … → P` cannot be `exact`ed against a goal
  whose `P` mentions `q`/`a` (`P` is not a pattern): take `P : Nat → Accept C → Prop`, or state the
  `≠` form (`noVal_ne`) and close with `absurd`. `rcases h with h | …` keeps the old `h` around
  after a later `subst`, and the old one is the one found: name the new one differently. A
  state-free output fact (`NR`, `NoRok`) composes over `++` alone; a state relation that admits
  per-handler exceptions (`DK W`) is cheapest with the exception a predicate `W` closed under the
  relation (`WClosed`), the building blocks proved once for `W = NoW`.

- (h118) No finding: `keepsPayload`, A-payload and A-init hold of the model as designed. `keepsPayload`
  needed no "state at the time" argument and not VU: every `cmds` anywhere is `Pay`, `Pay`'s `OwnInit`
  part is unique, and a Nop at PREACCEPTED(_EQ) is the owner's initial payload by `IRec`, hence the
  event's.
- (h118) A named hole (`?yr`) is a name for the whole proof: a second `?yr` in another branch of the same
  theorem refers to the first, already assigned (error "application type mismatch" at the second); give
  each its own name.
- (h118) `etc/lean-check.py --fast` fails on `EpaxosStar/` ("Unknown option
  `linter.unreachableTactic`": its `FAST_OPTIONS` name a Batteries linter the part does not import);
  check without `--fast` (these files check in seconds).
- (h118) A block whose correctness needs its own output events (A-init's writers) is cheapest stated as
  `AK E p := AO E p.2 → AR E p.1` on the pair, so that a `split` of the handler's match moves both
  components together; composites take `hE.left`.

- (h117) `tauto` and `by_contra` are Mathlib: not available here. For a Bool guard `hw : ¬(!lb.waiting) = true`, `revert hw; cases lb.waiting <;> simp`.
- (h117) `by decide` on `stACCEPTED ≤ {lb with status := stCOMMITTED, ..}.status` fails ("expected type must not contain free variables"): use a closed lemma `acc_le_comm : stACCEPTED ≤ stCOMMITTED` and `(fun _ => by exact acc_le_comm)`.
- (h117) `h.1 _ _ _ hr hlb hf` with `hf : lbFlag lb'` unifies the `_` with the new record `lb'` and then rejects `hlb : r.lb = some lb`: give the bookkeeping explicitly (`h.1 m.x r lb hr hlb hf`).
- (h117) A term `OSt.updateConflicts (OSt.setInst_new …) _ _ _` against `startPhase1`'s state did not elaborate (placeholders); `apply OSt.updateConflicts; apply OSt.setInst_new … ` did.
- (h117) Over an accumulator (`∀ E, OSt E σ → OSt (E ++ accs os) σ'`) the composition is `++` and `List.append_assoc`; a predicate depending on its list only through membership (`OSt.sub`) makes output reordering (`OKBu.chain`) free.
- (h117) `lean-check` without `--fast` (lead's tip); the whole 1190-line file elaborates in ~5 s.
- (h119) `etc/lean-check.py --fast` fails on `EpaxosStar/` ("Unknown option linter.unreachableTactic": the
  part does not import the linter); check without `--fast` (seconds per file).
- (h119) Names `RK`, `*_rk` exist already (`Reps.lean`): a new file's relation needs a fresh prefix (here `QK`).
- (h119) A `refine` with named holes `⟨?v, ?l, ?p⟩` misfired (the hole names clashed with something in
  scope; the error showed an unrelated hypothesis as the argument): use distinctive hole names
  (`?pv1`). `have hk := …setInst_dec hr _ (by rfl) …` with a `_` record fails (the lesson of §11.5);
  `refine Lemma (… setInst_dec hr _ ?hv … ) …` then `case hv => rfl` works.
- (h119) `rcases hh : τ.inst x with _ | r0` (hRecover's `key`): pass `hh`, not `rfl`, for facts about
  `τ.inst x` in the generalized goal.
- (h117, h119) There is no `AuxDefs.lean` and no `Aux S`: §11.2's auxiliary conjuncts are stated, from §11.2's words, in the file that proves each (`acceptIssued_unique`, `rok_reachable`, `payload_reachable`, ...); `Results.lean` collects them.

- (h121) `nomatch h, …` inside an anonymous constructor parses as `nomatch` over two discriminants:
  parenthesize, `(nomatch h)`.
- (h121) `if_pos`/`if_neg` are deprecated in this toolchain (warnings): `split` and close the other
  branch by `absurd`, or `simp only [h, ↓reduceIte]`.
- (h121) `mem_apply_evs.mp h` fails for `deliver` (its system is `{ S with net := … }`, and the
  implicit `S` is taken from the expected type): `mem_apply_evs'` takes the system `T` and `T.evs =
  S.evs` (`rfl`).
- (h121) A state-free output fact on pre-accepts is cheap for every non-pre-accepting handler through
  Names.lean's `hMsg_nk`/`hRecover_nk` (`OutOK` says `isPA = false`), no per-handler lemma needed.
- (h121) Stating `updateAttributes`'s loop bodies as named `def`s (`kRaise`, `d2Of`, `uaRow`, `uaSeq`)
  with `ua_eq : updateAttributes … = … := rfl` avoids restating its `match`es (a `match` in another
  file is a different matcher, so not syntactically equal).

**Finding (scope of A-deps; no model change):** §11.2's "the same lengths for every deps of a message"
is false as worded: `newInstanceDefault.deps = []` and `recoverOK` reports `r.deps`,
`r.initDeps.getD []`, so a RecoverOK from a replica holding the instance at status NONE (`hPrepare` on a
fresh instance) has `deps = initDeps = []`. Proved instead: the pre-accept events (both vectors) and
the PreAccepts sent. A conditional form (RecoverOK at ≥ PREACCEPTED, Accept/Commit/Validate,
PreAcceptReply) was not proved: no row of §11.4 reads it (`decidedOrigin` and `visibility` read the
lengths of pre-accept events only; `unionDeps` is of length `n` by construction).

**Visibility (Inv. 2) not started:** its §11.4 row needs `decidedOrigin` and `validateFinds`
(item 6). `ua_cover` and `cover_new` are what its "union ⊒ reported" and "a pre-accept after the
validation sees the validated payload's registration" cases need.

- No finding: A-lb's PA phase holds as §11.2 states it, with one precision: the merge/allEqual
  facts are about `l`'s own pre-accept `(s0, d0)`, not `(r.initSeq, r.initDeps)`: once `l` promised a
  recovery ballot, `hValidate` may rewrite `init*` while `lb` is still PREACCEPTED (counting stops then:
  `hPreAcceptReply` needs `r.bal = β`); at a counting step `pa_triple` (Rok.lean) equates them.
- (h122) `abbrev PAK := PAKm none`: field notation `h.trans`/`h.of_inst` on `h : PAK τ σ` does not
  find lemmas stated for `PAKm mo`; give the abbrev its own wrappers (`PAK.trans := transm`).
- (h122) `<+` did not parse in a binder of a new file (`List.Sublist` written out works); `isPARx x m`
  with `m` a literal `Msg.preAcceptReply a` needs `(C := C)`.
- (h122) Over a stream, distinctness of repliers whose messages carry no sender is cheapest as
  "a counted replier has no such message left in its stream" plus a per-stream count `≤ 1`
  (`countP`): the new head is then from a replier not yet counted, and the rest holds none.
- (h122) "No value slowChosen below β" (past l. 57) is not inductive and needs no chosenSafe
  argument: with `recQuorum Q x β ∧ reaches57 Q x`, every reply of Q is undecided (decidedAtMax false
  and A-rok 5 force `bmax = 0`), and a slow quorum at `b < β` meets Q at `q` whose `accepted x b v`
  makes its reply decided (A-rok 2). Needs quorum intersection and "every event's replica is `< n`".

Left of A-lb (design in /shared/tmp/zeldovich-proving-3/i76/h122/design.md):
- ACCEPTED phase, value part (`l`'s `accepted x β (lb value)` event; `r.bal ≤ β ∧ r.status <
  COMMITTED ⇒ r.vbal = β ∧ valOf r = lb value`): writers are the slow path and `recoveryAccept`; a
  per-handler relation like `PAKm`, not started.
- ACCEPTED phase, counting (`acceptOKs` ≤ distinct AcceptOK senders delivered): needs a token
  invariant per `(l, p, x, b)` (Accept `l→p` at most once per `(x, b)`, AcceptOK `p→l` at `(x, b)` only
  after that Accept was delivered) and a `bcastTo` no-duplicates lemma (`peerOrder` is a rotation of
  `range n`; `SelfSt` only says `q ≠ id`). Not started.
- Recovery item: `RepInv` (Reps.lean) has the provenance; "no Accept/Commit at β while flagged" is
  `Prep.lean`'s `msg` for `preparing`, to extend to `validating`/`waiting`.
- Past l. 57 (`LbQ.lean`) and `waiting ⇒ all of Q`: not started.

- (h123) A side proof `(Int.le_refl _)` given eagerly to a lemma whose implicit record `r'` is fixed only by
  the expected type (here `setInst_le h hr (Int.le_refl _)` inside `((…).bumpCrt _ _).updateConflicts _ _ _`)
  is elaborated first and sets `r'` to the old record: write `(by exact Int.le_refl _)` (postponed).
  Postponed tactic blocks run in order, so a `(by assumption)` before them could fix an implicit first.
- (h123) `.. ` after a lemma whose conclusion is a `def` unfolding to `∀` (`WSt W σ`) fills those binders
  too (h114's lesson again): give the explicit arguments as `_`.
- (h123) `have h := (… .modLb _ _)` with `_` functions fails ("failed to infer `have` declaration type"):
  state it as `∀ f1 f2 f3, WSt W (modLb (modLb (modLb τ2 x f1) x f2) x f3)` and apply `h _ _ _`.
- (h123) Copying Regs.lean's `NR` block proofs for another state-free output fact (`NA`, `NW`) worked
  unchanged but for `nr_sendAll`, which needs the message's kind (`(by rfl)`).

**Finding (scope of `ackSound`; no model change, not false):** A-ack's second disjunct ("every Accept
at `b` is `v`") is not a fact about the replier. `hAccept` at a committed instance replies with its
old promise `r.bal` (≤ `m.ballot`), and the replier may have committed at `vbal < r.bal` and been
promised `r.bal` later by a recovery whose quorum excludes it; that recovery's Accept at `r.bal`
(now or later) equals the committed value only by Paxos safety (A-chosen, then `fastSafe`/
`chosenSafe` at `b ≥ b0`). So `ackSound` cannot be proved alone: it is split into `AckInv`
(proved alone) and `CommitDom` (from `chosenSafe`/`fastSafe`/A-chosen of the same state). In the
final induction, prove `chosenSafe`/`fastSafe`/A-chosen of the post-state first, then
`ackSound_of_safe`. No cycle: §11.4's agreement case for `hAcceptReply` reads `ackSound` of the
pre-state only (and needs only `AckInv` + `CommitDom` there).

- (h125) No finding: A-fastQ and `fastSeen` hold as §11.2/§11.4 state them. `fastSeen` needed no
  history argument beyond A-rok 3-5: the l. 57 quorum's replies are all undecided (h122's remark),
  and A-rok 3 is unconditional in time (it already encodes "answered after pre-accepting").
- (h125) `lbPA_reachable` is outside `namespace LbPA` (`open LbPA in`), `paInv_reachable` inside it.
- (h125) In `fast_new`, `subst` the PA bookkeeping's `x.q = l` early (`l` is a variable): otherwise
  every event fact mixes `to` and `a.x.q`.
- (h125) `rw [Int.max_eq_right h] at h3` also rewrites the fold's start inside `h3`: close the goal by
  `rw [h3, Int.max_eq_right h]` instead.
- (h125) A deliver step with a per-message obligation: `refine hI.apply (T := { S with net := … }) rfl
  to _ _ ?_` first, then `cases m` (giving `T` explicitly; an `exact hI.apply_nf rfl …` per case
  infers `T := S` and fails).

`waitingExcludesFast` (Lemma 12): not started, it needs A-lb past l. 57 (h124's LbQ). What it needs,
as one fact: "a `waitingSent x' k` event (of any replica) ⇒ ∃ Q' b, `recQuorum S Q' x' b` ∧
`reaches57 Q' x'` ∧ `k = (rset Q').length`" (from `rmax = |rset (take qSize prepareReplies)|` at
`hValidateOK`'s l. 67-68). With it, the proof is pure counting at one state, like `fastSeen`:
R = `rset Q'`'s acceptors each pre-accepted `x'` reporting the initial deps `d'` (A-rok 4, rset's
filter, `initUnique`); A-fastQ's `x.q :: P` each pre-accepted `x` reporting `d`; a replica in both
contradicts `preAcceptsCover` (`x' ∉ d`, `x ∉ d'`); `x'.q` pre-accepted `x'` reporting `d'` (its own),
so `x'.q ∉ x.q :: P`, and `x'.q ∉ R` (reaches57). Three disjoint duplicate-free lists below `n`
(`inter_count` twice, or one disjoint-union length bound): `|R| + 1 + (n - e) ≤ n`, so
`k = |R| ≤ e - 1 ≤ n - f - e` (`n + 1 ≥ 2e + f`), against `k > n - f - e`.

(h124) Findings: none (every item holds of the model as h122 designed it). One precision: the ACCEPTED
phase's record part needs no induction (Rok's `dv` + `RecBal` + `stateRecorded` + A-one at the
bookkeeping's event).

Lessons (each cost a check round):
- (h124) One's `OSt` machinery (`OKB`: `∀ E, OSt E σ → OSt (E ++ accs os) σ'`) is reusable for any
  "held pair" fact by instantiating `E` with constant values (`dl`): `Uniq` is then trivial and every
  per-block `OSt` lemma carries the pairs. A block property that also needs the new pairs (Commits,
  Accepts) re-traverses only the blocks that send them.
- (h124) A def that unfolds to `∀ E, …` (`CKBu`, `SKBu`) eats `..` arguments (h114's lesson again):
  give the explicit arguments (`recoveryCommit_ckb σ alive x _ _ _`).
- (h124) Lemmas with implicit `{S S1 : Sys C}` and a `hsent : S1.sent = S.sent` argument given `rfl`
  fix `S1 := S`; pass `(S1 := { S with net := … })` explicitly for `deliver`.
- (h124) `rw [hnoacc]` with a lemma `∀ q, …` rewrites every instance of the first match: a second
  `rw [hnoacc]` fails; `simp only [upd_same, if_pos rfl]` leaves `if True then …`: use `↓reduceIte`.
- (h124) Core names: `List.nodup_iff_count` (not `…_count_le_one`), `List.Nodup.length_le_of_subset`,
  `List.pairwise_map` + `Pairwise.imp_of_mem` (no `Nodup.map_on`), `List.Sublist.nodup`,
  `List.Pairwise.filter`, no `List.nodup_singleton` (use `perm_append_singleton … nodup_cons`).

Left of A-lb:
- Past l. 57, the inductive part (`validating ∨ waiting`): `qSize = n - f`; `Q = take qSize
  prepareReplies` is a `recQuorum` at `β` (RepInv gives provenance and distinct acceptors; `qSize`
  is set by `hPrepareReply` to `|prepareReplies| = slowQuorum`, later replies append past it) with
  `reaches57 Q x` (the guards of `recoverFromQuorum` l. 53-56: `decidedAtMax` is exactly its first
  two `find?`s on `atMax`, `inQuorum lb x.q` its l. 56); `rmax = |rset Q|`; `(lb.cmds, lb.seq,
  lb.deps)` the head of `rset Q` (written in the same `modLb`); `l` validated it at `β`; Validates at
  `β` only to `Q` (`hPrepareReply_validates`, Valid.lean); `validateOKs` distinct `⊆ Q`
  (`contains`/`inQuorum` checks in `hValidateOK`) each with a ValidateOK delivered; `inv` folded;
  `waiting ⇒ validateOKs` = all of Q, `waitingSent x rmax`, `x ∈ waitingRecoveries`. Writers: only
  `recoverFromQuorum` (sets `validating`), `hValidateOK` (appends, sets `waiting`), the flag clears
  (`recoveryAccept/Commit`, `recoveryLB`, `checkWaitingPass`'s `waiting := false`), `hPrepareReply`
  (appends replies; `take qSize` unchanged as `qSize ≤ |prepareReplies|`). A per-handler relation as
  `LbAcc.lean`'s, the flagged bookkeepings in place of the ACCEPTED ones. With it,
  `noSlowBelow_reachable` gives "no value slowChosen below β" for every `validating ∨ waiting`
  bookkeeping.

**Finding (validateFinds false without a law on `noop`; no M1 change):** `EpCmd` does not say that
`noopCmd` is a Nop (`isNone noopCmd = true`). Without it `validateFinds` is false of the model: a `y`
committed as `noop` at `p` (e.g. by a recovery's l. 56 Nop at a replica `p` that had pre-accepted
`y` with `c'`) is skipped by `invalidating` when `noop` does not conflict with the new payload `c`
(`!isNop oc && conflictBatch oc c` is false), and the conclusion's `isNop v.cmds` is false too
(`v.cmds = noop`, `inDeps nilDeps x = false`). Go's `state.NOOP()` is `Op: NONE`, so it holds of the
code. `validateFinds_reachable` takes `isNop (noop : List C) = true` as a hypothesis (as §11.1's
`LawfulEpCmd`); the lead may fold it into `LawfulEpCmd` (a field `noop_isNone : isNone noopCmd = true`,
which `TCmd` and M3's `WCmd` satisfy). `visibility` will need it too (a Nop value is excluded only by
`isNop`).

**decidedOrigin, what is left** (needs h124's A-lb ACCEPTED value part):
- the induction itself: every `accepted`/`committed` event and Accept/Commit message with a non-Nop
  value is `unionOfQuorum` or has a `recAccept` event. Copies (`hAccept`, `hCommit`, `recoveryAccept/
  Commit` from a reply at ≥ ACCEPTED: A-rok 1, `endWait` l. 76-78) by induction; `recoveryAcceptNop`
  excluded by `isNop noop` (the same law); l. 64/73 by the `recAccept` event logged in the same
  output list (`fromValidate = true`); fast path by `fastOrigin_reachable` (post-state);
- slow path (`hPreAcceptReply` l. 24-25): `lbPA_reachable` at the pre-state (`L` and `(s0, d0)`), plus
  the delivered replier (new by the stream facts, exactly as `FastQ.lean`'s `fast_new`), `L ++ [m]`
  of length `preAcceptOKs + 1 ≥ n - f - 1`, with `l` itself `n - f`; payloads by `initUnique`;
  `mergeAll_union` (with `d0` well formed by A-deps) gives `unionDeps`; `oks`-merge is
  `mergeAll s0 d0 (L ++ [m])` (`List.foldl_append`);
- **`hAcceptReply`** (l. 35-36): the `committed x r.vbal (valOf r)` event and the Commit
  `(lb.ballot, lb.cmds, lb.seq, lb.deps)` both need A-lb's ACCEPTED value part: `l` accepted
  `(lb.cmds, lb.seq, lb.deps)` at `β = lb.ballot`, and `r.bal ≤ β ∧ r.status < COMMITTED ⇒
  valOf r = that value` (then the value is an accepted one, and the induction hypothesis applies to
  its `accepted` event). Without it nothing relates `lb`'s value to `r`'s, so this case cannot be
  done here. Nothing of the past-l. 57 part is needed.

Lessons (h126):
- (h126) `h _ _ hr` against an expected `IOK { r with … }` (a `def` over the record) unifies the
  record argument with the literal before `hr` is checked: write `(by exact h _ r hr)` with the
  record named; a lemma argument whose type fixes an implicit record (`setInst _ _ (IOK-proof)`)
  must be postponed the same way, or it fixes the record to the proof's.
- (h126) `rename_i r hr lb hlb` after two `split`s of `recoveryAccept` named the wrong hypotheses;
  `rcases hh : τ.inst x with _ | r`, `dsimp only`, `rcases hl : r.lb with _ | lb`, `dsimp only` works
  (the `dsimp only` before the second `rcases` is needed: the inner match is not generalized
  otherwise).
- (h126) `..` after a lemma whose conclusion is a `def` over `∀` (`IS σ`) fills those binders
  (h114's lesson again; here the error is "has type False").
- (h126) `rcases lemma _ alive m.x with h | h` with the state left `_` is stuck on `EpCmd ?C`: state
  a tail lemma over a generic state with an `Fx`-style hypothesis and `exact` it.
- (h126) An output list given as `_` in a `refine` and closed by `rfl` comes out as `[].append …`
  (`List.append`, not `++`): `simp only [List.append_eq, List.nil_append, …]`.

(h128) Left of A-lb past l. 57 (not in LbQ2): "Validate at β sent only to Q" (needs: no Validate `(x, β)`
from `l` while its bookkeeping at `β` is `preparing`, so the one `recoverFromQuorum` that fires at `β`
sends all of them; Valid's `hPrepareReply_validates` is the per-step half), "each ValidateOK
delivered, its `inv` folded into `lb.inv`" (needs the Validate payload unique per `(x, β)` and the
ValidateOK provenance: `m.acceptorId` logged `validated x β (lb value) m.inv`), and
"`x ∈ waitingRecoveries`" (a fold invariant over `checkWaitingPass`: a waiting `x` is kept in `still`
unless its entry ends the wait; not via `foldl_inv`, which does not see the unprocessed suffix).
None of them is read by `waitingExcludesFast`.

Findings: none (everything holds of the model as §11.2/§11.4 state it). One precision: §11.4's
Lemma 12 row needs `OwnRep` (coord(x')'s own pre-accept reports its initial deps; A-deps only gives
initial ≤ reported), proved as a small induction in WaitFast.lean.

Lessons (h128):
- (h128) Over a step's blocks, a state predicate that must hold of facts logged later in the same
  step (the `validated`/`waitingSent` events) is cheapest parameterized by the final system's events
  `E`, with each block taking `EO E os` (its outputs are in `E`) as a premise of `QB`; the `foldl_inv`
  invariant is then `EO E acc.outs → …` (no reference to the fold's final result).
- (h128) `n - f = 1` (n = 1) makes "the first RecoverOK reaching the quorum" off by one at the
  bookkeeping's creation (`hRecover` already holds one reply); the deliver step supplies `2 ≤ n - f`
  (sender ≠ receiver, both `< n`), and the `preparing` clause allows `|prepareReplies| = 1`.
- (h128) `have h1 := h0.setInst_off _ _ (fun lb' h' => by simp … at h')` fails ("simp made no
  progress": the `_` record is unknown when the `by` runs): put it in a `refine` with a named hole
  (`?pafoff`) and close it by `case`.
- (h128) `List.filter_sublist` takes its list implicitly here: `List.filter_sublist (l := Q)`.

- No finding: `decidedOrigin` holds as §11.4 states it; it needed neither A-lb ACCEPTED counting nor past-l. 57
  (only LbAcc's value part, A-lb PA, A-fastQ, RepInv, A-rok 1, and the noop law).
- No finding for A-chosen either; one precision: the `recoveryCommit` case needs "a RecoverOK reports
  `vballot ≤ ballot`" (not in §11.2's list; proved here as `recReply_vballot_le`), and the `hAcceptReply` case
  needs Paxos safety of the pre-state (`CommitDom`), so A-chosen is a step lemma under `chosenSafe S ∧ fastSafe S`,
  not a standalone `_reachable` theorem.
- (h129) A type ascription `(hI x b v h : Org S x v).mono` does not make field notation see `Org`
  (the ascribed term keeps its inferred type, here the unfolded `→`): call `Org.mono (S := S) (hI …) …`.
- (h129) Over a per-step output predicate whose exceptions are other outputs of the same list (the l. 64/73
  `recAccept`), put the exception in the predicate itself (`ZOK P os := AllZ (P ∨ RA os) os`):
  `ZOK.append` only needs `RA` monotone in the list, and the top level turns `RA os` into an event of the
  post-state (`mem_apply_evs`).
- (h129) A block's state fact needed only to read `prepareReplies` (here A-rok 1 values) is cheapest as a
  state predicate implied by Reps.lean's `RK τ σ` (`ZSt.of_rk`), so every block's state part is the existing
  `*_rk` lemma applied to `RKm.refl`; only `hPrepareReply`'s append needs its own lemma.
- (h129) A per-step exception that is in another part of the same output list (the fast path's `fastCommit` is in
  the first part, its Commits in the last) cannot go through `COK.append` (each part sees only its own list):
  prove that handler's branch directly on the whole list (`List.mem_append` three times), and use `COK.mono`-style
  list lifting for the middle part.
- (h129) `Ch.le (hI …) hle`, not `(hI …).le`: the IH's type is the unfolded `AChosen` body (`Or`), so field
  notation looks for `Or.le`.

**Finding (h134): `fastSafe` and `agreement` are false of the M1 model with a NONE-op proposal.** A proposed batch of one
NONE-op command is `isNop`; `invalidating` skips committed Nop payloads, so a conflicting `y` commits at l. 64
without `x` in its deps, and a later recovery of `x` sees `y` committed (l. 65) and commits `nopVal` while `x.q`
fast-committed the NONE batch (n = 5, e = 2; trace in helper h134's design notes). Harmless to the store (NONE
executes nothing), but Agreement as stated fails. Lead decision (#76 7353021474): a premise on `Step.propose`,
discharged in M3 from the driver (GET/PUT/SCAN only); `nonissues/epaxos-star-none-op-proposal-breaks-agreement.md`.

**M1 change (lead decision, h134's finding):** `Step.propose` takes `∀ p ∈ props, EpCmd.isNone p.cmd = false`
(`Sys.lean`, docstring cites the trace); every `propose` case pattern got a sixth binder (34 files),
`Replay.lean`'s `exec1` checks the premise (the replays still run: all propose `PUT`). M3 discharges it
from the driver (`examples/epaxosnet` proposes GET/PUT/SCAN only). Non-issue:
`nonissues/epaxos-star-none-op-proposal-breaks-agreement.md` (blocks-proof: no).

**Left for chosenSafe/fastSafe/agreement/ackSound** (the inductive half; with it the final induction gets
them at the post-state from `aChosen_step` + the static half):
1. `JustInv` by induction: per block (OriginInv's `ZOK P os` shape, `P = AJ S'`) at the `recoveryAccept`
   call sites. State facts: `recoverFromQuorum` from LbQ2's `Pre`/`QSt` (Q a recQuorum, bmax = `bmaxOf`,
   the guards give cD / l. 56 (uO via `q_undec`) / u2 / G for l. 58); `hValidateOK` l. 64 (u3 from `G`),
   l. 65 (u4: needs **lb.inv provenance**: every entry of `lb.inv` was reported, with that status, by some
   `validateOKs` member's `validated x β c s D inv_p` (h135's VP gives the ValidateOK ↔ event link;
   h135's VSt (u) is the other direction, keys of `inv_p` ⊆ keys of `lb.inv`), plus a **validated-event
   soundness** invariant: each `(q,i,st) ∈ inv_p` has `y ≠ x`, `y ∉ D`, and `st ≥ COMMITTED` ⇒ `p` logged
   `committed y _ vy` non-Nop, `vy.cmds ⋈ c`, `x ∉ vy.deps`, else `initOf y c' s' d'`, `c' ⋈ c`, `x ∉ d'`
   (`invalidating` read at validateHere's pre-state: A-commitEv, A-init)); `endWait` l. 70 (local record
   committed: A-commitEv at an intermediate state, h135's `SRec`), l. 72-73 (u3), l. 74 (A-waitK +
   entry facts), l. 76-79 (uO/u5 from the late reply in `prepareReplies`, Reps.lean). A waiting lb's
   entries are all `< COMMITTED` (frozen at l. 65's check) — or use the entry's committed facts directly.
2. `FX` by induction: (i) the fast path's outputs hold `committed x lastTriedBallot v` with
   `lastTriedBallot = x.q` (LbPA's PAOK); (ii) exclusivity: new fastCommit with an older `accepted x x.q`
   at `x.q`: One's `Held` (own acceptance at `x.q` ⇒ lb at `x.q` is ≥ ACCEPTED) vs FastCase's
   `isPreAccepted lb.status`; new `accepted x x.q` with an older fastCommit: stableDecided (status ≥
   ACCEPTED) vs the slow path's `isPreAccepted r.status` guard; `hAccept` at ballot `x.q` impossible
   (owner `x.q`, no self-sends); `recoveryAccept` never at an initial ballot (`recoveryLB` refuses
   `isInitialBallot`; AccProv). Same-step pairs (fast path + checkWaiting) need the latter.

(h135) - No finding against the model: visibility holds as §11.4 states it, given `agreement` of the same
  state. It is NOT provable at one state from the existing conjuncts alone: the recAccept case needs a
  history fact (which replicas validated, and what the coordinator's `I` resolved: RA), and
  "validation, then pre-accept" needs an ordered cover (VC; `preAcceptsCover` is pre-accept × pre-accept
  only). Both are small inductions; RA needed VP (ValidateOK provenance).
- h134's finding (a client NONE batch breaks agreement) does not touch this proof: visibility's own
  premises exclude Nop values, and every Nop case inside (validateFinds' "committed as a Nop",
  l. 72's resolved entries) is closed by `agreement`. Only the hypothesis `agreement S` is used; once
  agreement is proved under the new `Step.propose` premise, visibility follows unchanged.
- (h135) `refine VB.seq (lemma (h0.setInst_lb … _ rfl …) …) (fun h => tail h)` fixed the `_` record to
  the old one (the eager-`rfl` lesson again); `refine VB.seq ?rq (fun h => tail h)` then `apply lemma`
  and `case hS => …` works (the tail's type fixes the intermediate state first).
- (h135) After `cases h1 : inDeps D y` the goal's occurrences are replaced by `false`: a helper `have`
  stated with `inDeps D y` in its conclusion no longer matches; state helpers on the other disjunct.
- (h135) `simp only at h` "made no progress" when the hypothesis has no literal-record projections
  (a `split`-produced guard already reduced): drop it.

(h139) |---|---|

Findings / lessons:
- (h139) **The cycle is real at one state, and `accept_safe` cannot be used as the induction step**:
  `Vis.pair` for (x fast, y via `recAccept`) needs a commit of `x` that Lemma 9 finds (at the
  validating replica or y's coordinator) to equal the fast value; that commit is slow-chosen at a
  ballot `b0` nothing static bounds against the Accept's `b'` (`b0 > b'` is consistent with every
  static fact). Only time orders them, and the hard step is a fast commit made while older recovery
  Accepts exist: there `fastSafe` of the pre-state says nothing about `x`. §11.4's ordering note
  ("Visibility (post) before fastSafe") does not resolve it either: Visibility (post) needs
  Agreement (post) for `x`. The fix is to state the fast half of Paxos safety before the fast commit
  (`FG`: an owner that can still fast-commit, and at most `e` replicas provably out of any fast
  quorum); then Visibility is not needed for Paxos safety at all, and follows from Agreement.
- (h139) `∃ y (j : Nat) b, …` does not parse; write `∃ y, ∃ j : Nat, ∃ b, …`. A `let` in a `Prop`
  index of `Bl` needed explicit `(j : Nat)` (stuck `LT ?m` otherwise).

Left (exactly):
1. `∀ S, Reachable S → Safe.JustInv S` (h136's item 1, unchanged: per block at the `recoveryAccept`
   call sites, with lb.inv provenance (VisVP) and validated-event soundness).
2. `∀ S, Reachable S → Safe.FX S`: part 1 (a fast commit is `x.q`'s `committed x x.q v`) is
   FastQ.lean's `FQInv` induction with `hPreAcceptReply_fast` extended to the `committed` output;
   part 2 (`x.q` never accepts `x` at `x.q` after/before its fast commit) needs, besides stableDecided
   vs the slow path's `isPreAccepted r.status` guard and no self-sends for `hAccept`, a lemma that no
   `recoveryAccept` runs at an initial ballot (`recoveryLB` refuses it in `checkWaitingPass`; the
   other call sites run on flagged bookkeepings, and a flagged one is at status NONE, `One.Fl`, while
   an initial-ballot bookkeeping never is).
3. Then `Results.lean`: `epaxosStar_model_safe := (safety_of_just hJ hFX S hR).2.2.1/.2.2.2.2`, and
   `∀ S, Reachable S → Inv S` from the 19 conjuncts' `_reachable` theorems + `safety_of_just`;
   `etc/tcb-collections/epaxos-star.txt` after a full `lake build`.

**M2 is complete (h142, 2026-12-02):** `Model/Results.lean`: `epaxosStar_model_safe` (Agreement and Visibility of every reachable system, every `EpN`, every `[LawfulEpCmd C]`) and `epaxosStar_inv` (all 19 conjuncts of `Inv`), axioms Lean's three only; collection `etc/tcb-collections/epaxos-star.txt` (empty baseline). The list below is kept as the record of the order of work.

(h142) Findings: none (JustInv and FX hold as h136/h139 designed them; no M1 change, no new axiom/sorry).
One precision: the JustInv induction needs, besides lb.inv provenance and validated-event soundness
(h136's list), the `prepareReplies` provenance and `waitingK` backing at *intermediate* states
(`checkWaiting` runs `endWait` after earlier blocks of the step); both are carried in `JSt`.

Lessons (h142):
- One's `OKBu` (an accumulator over own acceptances) proves "no acceptance at `(x, b)`" for free:
  add `(x, b, v1)` and separately `(x, b, v2)` to the list; a block acceptance at `(x, b)` would
  equal both. No new per-handler traversal was needed for FX.
- A block predicate that needs other files' state invariants at intermediate states composes
  cheaply as `JB.seq h1 (QB of block 1) (VB of block 1) (fun q v j => …)`: only the inline
  intermediate states (the fast path's write, hValidateOK's wait, recoverFromQuorum's validate)
  need their `QSt`/`VSt` recomputed, copied from LbQ2/VisRA.
- `split` on a handler whose goal mentions the outputs three times exceeded simp's step limit
  (`maximum number of steps`) and so did `simp [hr]` for `(τ.bumpRecv b).inst x = some r`: state
  the conclusion as a predicate on the pair (`FXo E x v (hPreAcceptReply …)`), and use
  `rw [bumpRecv_inst]; exact hr`.
- After `subst` of `hl' : some lb' = some {lb with …}`, a lemma with an implicit `lb` unifies it with
  the literal: give the bookkeeping explicitly (`ajr_head (lb := lb) hG`).
- `invalidating`'s `let add := if … then match … else match …` comes out of `simp` as a nested `if`;
  `split at hk` picked the inner one: `by_cases` on the status, `simp only [hs, ↓reduceIte]`, then
  `cases ho : o.cmds` and `split at hk`.

**What is left** (everything else of §11.4): the remaining `Inv` conjuncts and the auxiliary ones,
in roughly this order, each with a file like `Ballots.lean`:
1. ~~A-id, A-crt, A-named, A-evInst, `ownRowFresh`, `preAcceptOnce`~~ (done, `Names.lean`);
2. ~~`stableDecided`, `abalDecided`~~ (done, `Status.lean`: no `status < COMMITTED` argument was
   needed, every write sets ACCEPTED/COMMITTED or keeps the status); ~~A-bal~~ (done, `Bal.lean`).
   Left of this item: A-commitEv and **`stateRecorded`**, both blocked on the same fact,
   **VU** ("`validateHere` meets an undecided instance"): `validateHere` writes `cmds` (so `valOf r`)
   without logging, and it is the only such write (every other write of `cmds`/`seq`/`deps` at status
   ≥ ACCEPTED logs `accepted`/`committed` with `valOf` of the new record, at its `vbal`; `hAcceptReply`
   logs `committed x r.vbal (valOf r)` of the unchanged value). Not false of the code. VU's two call
   sites, and what each needs (h112's analysis; every item below is a separate invariant in the
   `Bal.lean` style):
   - *the coordinator* (`recoverFromQuorum`'s own `validateHere`, reached only with `lb.preparing`
     after `recoveryLB`: status < COMMITTED, `bal = lastTriedBallot = β`). It is ACCEPTED only if it
     accepted before `hRecover` (then its `selfReply`, the head of `prepareReplies`, so in Q, reports
     a decided status, and l. 53-55 fire: `decidedAtMax` is true whenever a reply of Q is decided,
     because `abal > 0` replies are decided (A-rok 5, from `abalDecided` at the reply's time) and
     `abal = 0` replies are at `bmax` when `bmax = 0`), or at ballot exactly `β` after it: an Accept or
     Commit at `β` comes from `owner(β)` = itself (**A-own, done**), which sends nothing to itself
     (**no self-sends**: `bcastTo`/`bcastPrepare` exclude `id` by `peerOrder` (A-id), replies go to
     `leaderId` = the sender, the Validates and Waitings filter `id`), or its own `recoveryAccept` at
     `β`, which clears `preparing` (and the slow path needs an initial `lastTriedBallot`).
     Needed: A-lb's "head of `prepareReplies` is the `selfReply` of the current `lb`, sent at
     `hRecover` with the then status", A-rok 5 on replies, no self-sends.
   - *a member `p` of Q* (`hValidate`, `r.bal = b`, the Validate `(x, b)` delivered from `net l p`,
     `l = owner(b)`). `p` decided with `bal = b` either before promising `b` (then its RecoverOK at
     `b`, the only one: `hPrepare` needs `b > bal`, reports a decided status; if it is in Q l. 53-55
     fire as above, and a Validate goes only to Q's acceptors, so the RecoverOK in Q is that one), or
     after, at ballot exactly `b` (**A-bal**: `hAccept`/`hCommit` raise `bal` to the message's
     ballot), so by an Accept/Commit at `b`, from `l` (**A-own**), sent after the Validates at `b`
     (`recoverFromQuorum` sends either Validates (l. 58) or an Accept/Commit (l. 53-56), and the
     later Accepts/Commits at `b` come from `recoveryAccept`/`recoveryCommit`, which clear the flags,
     so no Validate at `b` follows), on the same FIFO stream, hence not delivered before it.
     Needed, as one stream invariant: in `net l p`, no Validate `(x, b)` behind an Accept or Commit
     `(x, b)`; and "once `l` sent an Accept/Commit `(x, b)`, `lb` at `b` is past l. 58" (A-lb).
   **Done (h114):** no self-sends (`Self.lean`) and the stream-order fact with its A-lb half
   (`Prep.lean`), and `prepareReplies` provenance (`Reps.lean`). **Done (h115):** A-rok 5 and VU
   (`Valid.lean`), then `stateRecorded` and A-commitEv (`Recorded.lean`). Item 2 is complete;
3. ~~A-own~~ (done, `Own.lean`), ~~A-one~~ (done, `One.lean`, h117), ~~A-ack, A-waitK~~ (done, `Ack.lean`, `WaitK.lean`, h123; `ackSound` from `chosenSafe`/`fastSafe`/A-chosen by `ackSound_of_safe`), A-lb (the bookkeeping per phase,
   with the stream-model counting of replies; PA phase done, `LbPA.lean`, h122; ACCEPTED phase, flags, counting and "no value slowChosen below β" done, `LbAcc`/`LbFlag`/`LbNet`/`LbCnt`/`LbQ.lean`, h124; left: the inductive bookkeeping past l. 57, h124's "Left of A-lb"), ~~A-rok 1-4~~ (done, `Rok.lean`, h119; ~~A-rok 5~~ done, `Valid.lean`); ~~no
   self-sends and the stream order~~ (done, `Self.lean`, `Prep.lean`).
   **A-one, the design (h115, not started):** reduce every `acceptIssued x b v` to an *own*
   acceptance of `b`'s owner, then show the owner accepts at most once per `(x, b)`. Four facts, one
   `reachable_induction`:
   - (`msg`) an Accept `(l, q, accept a)` sent ⇒ `(l, accepted a.x a.ballot ⟨a.command, a.seq,
     a.deps⟩) ∈ evs` (state-free output fact: `recoveryAccept` and the slow path log the event in
     the same output list as their `bcastAcceptOf`; compose over `++`);
   - (`src`) an `accepted x b v` event of `p` is `p`'s own (`ownB p b`: its bookkeeping's ballot,
     `LbKeep`'s `AccProv` and `OwnInv`) or copies an Accept `(x, b, v)` sent to `p` (`hAccept`);
   - (`fl`) a bookkeeping with a flag (`preparing`, `validating`, `waiting`) has status NONE
     (extends `Prep.lean`'s `PSt`; flags are set only by `hRecover` (`lbDefault`), l. 58's
     `validating := true` (after `preparing`) and l. 67's `waiting := true` (after `validating`),
     and every status write either clears them or finds them clear, by `fl` itself);
   - (`own`) an own `accepted x b v` of `l` ⇒ `l` holds `x` with a bookkeeping at
     `lastTriedBallot ≥ b`, and at `= b` with status ≥ ACCEPTED (status only rises at a fixed
     `lastTriedBallot`; `hRecover`'s new ballot is above `bal ≥ b`, A-bal).
   Then the uniqueness of own acceptances: a new own acceptance at `(x, b)` (`recoveryAccept`,
   reached only from a flagged bookkeeping, so status NONE by `fl`; or the slow path, from status
   PREACCEPTED) finds its bookkeeping at `b` below ACCEPTED, which `own` forbids if an earlier one
   exists; within one step, the per-handler relation must carry "at `(x, b)` the first acceptance
   leaves the bookkeeping ≥ ACCEPTED" to the later blocks (as `DK` carries `LbC` in `Valid.lean`).
   The per-handler work is one relation (`fl` with the status order per `lastTriedBallot`) plus the
   output facts; `recoveryAccept`'s caller guarantee (a flag set before the step) is what
   `Prep.lean`'s `RQ` and `Valid.lean`'s `rfq_validates` already thread through `hPrepareReply`;
4. ~~`keepsPayload`, A-payload, A-init~~ (done, `Payload.lean`, `InitRec.lean`, h118), ~~`initUnique`~~ (done,
   `Unique.lean`), ~~`regCovers`~~ (done, `Regs.lean`), ~~A-deps~~ (done, `Deps.lean`, h121, for pre-accept events and PreAccepts: see h121's finding).
   **`keepsPayload` with A-payload, the design (h116, not started):** `Pay S x c := c = noop ∨ ∃ s d,
   OwnInit S x c s d`; one invariant over a predicate `Q` (the final system's `Pay`) and a set `K` (the
   instances a replica pre-accepted or validated before the step), per block `YSt Q K σ ∧ outputs`, as
   `Unique.lean`:
   - per record (`YRec`): every `cmds = some c` has `Q x c`; `stPREACCEPTED ≤ status → cmds ≠ none`
     (so a RecoverOK at status ≥ PREACCEPTED reports a real `command`); `initCmds ≠ none → cmds ≠ none`;
   - per bookkeeping (`YLb`): `lb.cmds = some c → Q x c`; `validating ∨ waiting → lb.cmds ≠ none` (l. 64
     and l. 72 read `lb.cmds.getD []`); `stPREACCEPTED ≤ lb.status → lb.cmds ≠ none ∧ r.cmds ≠ none` (the
     fast/slow path write `cmds := lb.cmds`, `hAcceptReply` commits `r.cmds.getD []`); every reply in
     `prepareReplies` at status ≥ PREACCEPTED has `Q x e.command` (endWait l. 76, l. 53/55, l. 58);
   - `K`: every `x ∈ K` is held with `initCmds ≠ none` (no write resets `initCmds`);
   - outputs: Accept/Commit commands, `accepted`/`committed` values, RecoverOKs at ≥ PREACCEPTED: `Q`.
   Inputs: Accept/Commit/RecoverOK from the invariant, PreAccept/Validate from `InitInv` (`OwnInit ⇒ Pay`).
   The three blocks with `preAccepted`/`validated` events (`hPreAccept`, `startPhase1`, `validateHere`)
   also show their event's instance held with `initCmds ≠ none` at the block's end (Regs's `NR` covers
   the others); `recoverFromQuorum`'s `validateHere` is followed by `hValidateOK`, run with `K ∪ {x}`.
   Then `keepsPayload`: the event's instance is held with `cmds = some c'`, `Q x c'`; `c' = noop` with
   status PREACCEPTED(_EQ) is excluded by `IRec`; an `OwnInit` `c'` is the event's `c` (uniqueness, as
   `initUnique_reachable`). `hValidateOK`'s `waiting := true` needs the bookkeeping's `cmds ≠ none` from
   the `validating` one it had at the handler's start (compute the intermediate `inst x` by `simp
   [model.modLb, …]`, as `hl2` in `Recorded.lean`).
   Lesson (h116): `irec_np (by rfl)` on a `_` record fails inside an anonymous constructor (`rfl` runs
   before the record is known); a term `np_acc : isPreAccepted stACCEPTED = false := rfl` is postponed
   and works; a `have` over a `_` record still fails: name the hole (`refine ⟨(cw_ik ?h1 x alive).1, …⟩`,
   then `exact` it). Structure-valued invariants (`InitInv`) are not unfolded for `{ S with net := … }`:
   rebuild them, `⟨hI.st, hI.ev, hI.msg⟩`.
5. `chosenSafe`, `fastSafe`, `agreement`, `ackSound`: one-state proofs from `JustInv`/`FX`/`visibility` done (`Safe.lean`, h136), the inductions and the cycle with `visibility` left (h136's list above); A-chosen (step lemma `aChosen_step` done, `Chosen.lean`, h129: needs `chosenSafe`/`fastSafe` of the pre-state, so it joins the final induction with them), `agreement`, `ackSound` (`ackSound_of_safe`);
6. ~~A-fastQ, `fastSeen`~~ (done, `FastQ.lean`, `FastSeen.lean`, h125), `fastSafe`, ~~`waitingExcludesFast`~~ (done, `WaitFast.lean`, h128; A-lb past l. 57 in `LbQ2.lean`), ~~`validateFinds`~~ (done, `ValidateFinds.lean`, h126, with the `noop` law: finding above), ~~`decidedOrigin`~~ (done, `Origin.lean` h126, `OriginInv.lean` h129);
7. ~~`preAcceptsCover`~~ (done, `Cover.lean`, h121), `visibility` (`visibility_of_agreement`, `Visibility.lean` and `Vis*.lean`, h135; needs `agreement` of the same state) (needs `LawfulEpCmd` and a lemma that `updateAttributes` raises
   `deps[x.q]` to `≥ x.i` for a conflicting registration);
8. `Results.lean`: `epaxosStar_model_safe` (Agreement, Visibility; `#print axioms`), and
   `etc/tcb-collections/epaxos-star.txt`.

Known difficulty: `checkWaiting` re-enters `recoveryAccept`/`recoveryCommit` for other instances on
every commit, so every conjunct touching acceptances or commits needs its `endWait` cases (l. 70-79)
argued, with the step's state at that entry (not the step's start): `KeepProv`'s style (obligations
relative to the pre-state, carried through `LbKeep`-like relations) handles this.

## 12. M3: the work plan (h127, 2026-12-02)

*Helper h127 of i76, branch `epaxos-star-m3a/2026-12-02` (off `lean` at `9980dc0b31`). Plan, and the
first step done: group A0 below is in `EpaxosStar/`, `lake build EpaxosStar` green.*

M3 proves the Go code of `examples/dsverify/epaxos-star` (project `epaxos-star`, part `EpaxosStar/`)
against the EPaxos* model (`EpaxosStar/.../Model/`, M1; its invariant M2). Starting point: `Epaxos/`'s
313 modules (`Proof/`, `Spec/`; 95.4k lines), over project `epaxos`.

### 12.1 What changed in the Go (M0's diff, `examples/dsverify/epaxos` vs `epaxos-star`)

Four files differ (`_test.go` aside): `epaxos/epaxos.go`, `epaxos/defs.go`, `config/config.go`
(`Config.FastQuorum` and its `Read` case) and `examples/epaxosnet/deployment.go` (`MinReplicas` 5 → 3).
`replica`, `master`, `state`, `rpc`, `dlog`, `replica/defs` and the driver's other files are unchanged.
Per function (a script comparing the top-level `func` bodies):

| | functions |
|---|---|
| gone | `handleTryPreAccept`, `handleTryPreAcceptReply`, `bcastTryPreAccept`, `findPreAcceptConflicts`, `replyTryPreAccept`, `deferredByInstance`, `updateDeferred`; TryPreAccept's and TryPreAcceptReply's codec (`New`, `BinarySize`, `Marshal`, `Unmarshal`, the caches) |
| changed | `New` (3 new channels and registrations, `configureQuorums`), `run` (3 new select cases, `waitingRecoveries`), `startPhase1`, `bcastPreAccept`, `bcastAccept`, `handlePreAccept` (records `initCmds/initSeq/initDeps`), `handlePreAcceptReply` (l. 22's fast rule, `allEqual`), `handleAccept`, `handleAcceptReply`, `handleCommit` (`committedHere`), `handlePrepare` (no Phase 1 above 0: `recoverOK`), `handlePrepareReply` (153 → 33 lines: the quorum, then `recoverFromQuorum`), `startRecoveryForInstance`, `newInstance`, `newLeaderBookkeeping(Default)`, `fastQuorumReplies` (`n - e - 1`); `PrepareReply.Marshal/Unmarshal` (`InitSeq`, `InitDeps`); `config.Read` |
| new | `recoverFromQuorum` (82), `recoverOK` (14), `recoveryLB` (18), `recoveryAccept` (29), `recoveryAcceptNop` (6), `recoveryCommit` (29), `handleValidate` (18), `validateHere` (15), `invalidating` (30), `handleValidateOK` (63), `addInvalidating` (13), `inQuorum` (8), `handleWaiting` (14), `checkWaiting` (24), `endWait` (50), `committedHere` (10), `abal`, `isInitial`, `isNop`, `isPreAccepted`, `sameDeps`, `inDeps`, `copyDeps`, `fastFailuresFor`, `configureQuorums`, `fastFailures`, `slowQuorum`, `slowQuorumReplies`; the codec of `Validate` (TryPreAccept's layout, renamed), `ValidateOK` (three `int32` slices), `Waiting` (three `int32`, size not declared) and their caches |
| structs | `Replica` (3 channels, 3 RPC codes, `quorumF`, `fastE`, `waitingRecoveries`), `Instance` (`initCmds`, `initSeq`, `initDeps`, `waitingK`), `LeaderBookkeeping` (13 fields: `allEqual`, `preparing/validating/waiting`, `qSize`, `rmax`, `validateOKs`, `nValidateOKs`, `inv{Replica,Instance,Status}`), `PrepareReply` |

The RPC codes: `New` registers Prepare 9, PrepareReply 10, PreAccept 11, PreAcceptReply 12, Accept 13,
AcceptReply 14, Commit 15, **Validate 16, ValidateOK 17, Waiting 18** (TryPreAccept 16 and
TryPreAcceptReply 17 before): one more code.

### 12.2 How the old proof reaches the model, and why that decides what can be copied

Of `Epaxos/`'s modules outside `Model/`, fourteen import the old model directly:
`Interface.PeerWire` (`Model.Msg`: the wire records), `Interface.Net`, `epaxos.Tarjan`, `epaxos.NoReply`,
`examples.epaxosnet.EpCfg` (`Model.State`: `EpN`, `nR`), `Interface.EpaxosGhost`, `epaxos.{ModelFacts,
GhostLib,ExecModel}` (`Model.Inv`), `epaxos.{GhostLaws,ExecFacts}` (`Model.Proof.Basic`),
`epaxos.ExecuteCommands` (`ExecWfInv`), `epaxos.GhostDefs` (`NoneRec`), `Interface.Wire`
(`Model.KvScan`, the store's pure scan, unchanged). Everything else reaches the model through these
**hinges**: `Interface.PeerWire` alone is below the whole wire layer, the replica framework and the
master (through `Interface.Varint` → `Interface.Marshal` → `Interface.RpcTable`).

`EpaxosStar/` has its own `Model/{State,Sys,InvDefs,...}` (M1) under the same module names and the same
namespace `…swiftpaxos_epaxos.model`. So a module of `Epaxos/` copied into the part compiles against the
**new** model: a copy is right only if it uses nothing of the old model, or only what the part's own
hinges provide under the old names. `etc/copy-part.py` already copies part to part (`EpaxosStar`'s sources
are `Epaxos/`, then the main tree; the part's own files are read first): to take a module, add it to
`EPAXOS_STAR_COPY`; it and whatever of its closure the part does not have are copied, and its imports of a
module the part has on its own (a hinge rewritten) resolve to that one. No generator change was needed for
group A0.

**Two vocabulary problems the hinges must solve:**
1. **The wire records clash with the model's.** `Epaxos/`'s `Model/Msg.lean` declares `model.Prepare`,
   `model.PrepareReply`, ..., `model.Msg` (w32 fields, the beacons, `committedDeps`, `TryPreAccept`); the
   new `Model/State.lean` declares `model.Prepare`, ..., `model.Msg C` (Nat/Int fields, no beacons, no
   `committedDeps`). The wire layer needs the former (the bytes carry w32 and beacons), the bridge needs
   both, and two modules declaring one name cannot be imported together. Proposed: the part's own
   `Model/Msg.lean` declares the wire records in a namespace of their own (`…swiftpaxos_epaxos.wmsg`),
   with `Validate`, `ValidateOK`, `Waiting` and PrepareReply's `initSeq/initDeps`; the copies' `open …
   model` lines get `open … model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept
   AcceptReply` and `open … wmsg` (a per-part text substitution in `etc/copy-part.py`, like `RENAME`, so
   the wire, replica and master modules stay copies). The bridge `absMsg : wmsg.Msg → Option (model.Msg
   WCmd)` (beacons `none`; `toInt` of the w32 fields; `committedDeps` dropped) is in the ghost modules
   (12.3, B3), which are the part's own and name both explicitly.
2. **`EpN` changed, and the new one has no upper bound.** The old `EpN` is `n = 2f + 1`, `2 ≤ f ≤ 3`;
   its `nR_le` (`nR ≤ 7`), `nR_ge`, `nR_cases` are used by `Interface.Net` and, for the w32/w64 ranges of
   replica ids and slice lengths, by 39 modules (`replica.{Stream,ReplicaListener,ServeConn,Quorum,New,
   WaitPeers,Dial,Connect,SendMsg,Beacon,ClosestPeers}`, `master.{New,Run,RunLoop}`,
   `Interface.{Net,Replica,ReplicaSpec}`, most of `epaxos/`, `examples.epaxosnet.{ClientProof,
   ServerProof,OpProof,OpDefs}`). The new `EpN` (frozen, M1) has `e` and only `2f + 1 ≤ n`: `nR ≤ 7`
   is not a theorem under `[EpN]` alone, and the copies are written over `variable [EpN]`. Options (a
   decision for the lead, before E's copies): (i) a Prop class `EpBound` (`nR ≤ 7`, later M4's `nR <
   2^31`) and a second substitution in the copies, `[EpN]` → `[EpN] [EpBound]`, with `nR_le`/`nR_ge`
   restated under it in a defs module of the part (`EpCfg`'s deployment provides the instance); (ii) every
   module that uses the bound becomes the part's own, with the extra variable (39 modules, 1-line edits
   each, but no longer tracked as copies). (i) is recommended: M4 then changes one class, not 39 files.
   `nR_cases` (N ∈ {5, 7}) has N = 3 now: its two users (`replica.Quorum`, `Interface.Net`) are the
   part's own either way. The part's `EpCfg` instance fixes n = 2F + 1, f = F, e = the optimum.
3. **The codec does not see the model.** The wire layer's closure (`wire.Results` and below: 35 modules)
   imports `Model.Msg` but not `Model.State`, so the codec (C1, B0's codec half) can be done before 1 and 2
   are settled only if 1's namespace is chosen first: the wire records' names are in every wire module.
   Do 1 first.

### 12.3 Every module, by group

Line counts are `Epaxos/`'s. "Copy" means `etc/copy-part.py`; a copy that fails to build becomes the
part's own (first line deleted) with the smallest edit.

| group | modules | lines | what | estimate |
|---|---|---|---|---|
| **A0 copied (done)** | 32 | 6,246 | reach neither the old model (but `KvScan`) nor the top-level statement: `wire/State/*` (the state machine's codec and execution), `Interface.{Wire,State,Treemap,Names,Misc,RpcHttpHyps,RpcHttpAddrNet,IoReadFullPre}`, `Model.KvScan`, `NetRpc.{Codec,CodecProof,CodecSrv,CodecSrvProof,Wire}` (the master/clients' net/rpc: not the peer messages), `wire.{Binary16,Misc.Dlog,Misc.IsProxy}`, `replica.{ClientWire,IoReadFull,SliceElems}`, `epaxos.BigOpExtra` | done |
| **A1 generated** | 24 | 2,798 | `<pkg>.{Base,Init,InitLinked}`, `PkgTable`, `PkgInitDsv` (gen-init, already the part's), `examples.epaxosnet.BootTable` (`etc/gen-driver-boottable.py`: give it the part), `examples.epaxosnet.Link` (`etc/gen-link.py`: an `--epaxos-star` list) | 0.5 day of tooling |
| **D gone** | 62 | 31,659 | the old model (`Model/` but `KvScan`: 61 files; M1/M2 replace it), `epaxos.HandleTPA`, `wire.Marshal.EpaxosTryPreAccept{M,U}` (become Validate's, below) | — |
| **B0 hinges** | 11 | 4,477 | `Interface.PeerWire` (encoders of Validate, ValidateOK, Waiting; PrepareReply's two fields), `Model/Msg` (12.2, 1), `Interface.Marshal` (the messages' Marshal/Unmarshal specs), `wire.Marshal.{Defs,Decode,Fixed,EpaxosPrepareReply{M,U}}`, `wire.Results`, `Interface.Replica` (`tableOk`: ten registrations, codes 9-18), `Interface.EpaxosRep` (`ownRep`, `ownInst`, `ownLb` with the new fields, ints as the model's `Int`), `Interface.Net` (the per-direction sent lists, over `wmsg.Msg`), `Interface.EpaxosGhost`, `examples.epaxosnet.EpCfg` (12.2, 2) | changed ≈ 1.5k lines, 4-6 days |
| **C1 new codec** | — | (new) | `wire.Marshal.Validate{M,U}` (TryPreAccept's proofs renamed: same layout), `ValidateOK{M,U}` (three slices: PreAcceptReply's deps pattern three times), `Waiting{M,U}` (fixed 12 bytes, like `EpaxosFixed`'s), the three caches | ≈ 1.6k lines, 3-5 days |
| **B1 recovery rewritten** | 7 | 3,108 | `epaxos.{HandlePrepare,HandlePrepareReply,PRModel,PRDecide,RecModel,RecInst,RecHelpers}` | with C2 |
| **C2 new handlers** | — | (new) | `recoverFromQuorum`, `recoverOK`, `recoveryLB`, `recoveryAccept[Nop]`, `recoveryCommit`, `handleValidate`, `validateHere`, `invalidating` (a scan of every row past D), `handleValidateOK`, `addInvalidating`, `inQuorum`, `handleWaiting`, `checkWaiting`/`endWait` (a loop over `waitingRecoveries` that `endWait` shrinks), `committedHere`, the small helpers; ≈ 520 Go lines | B1 + C2: 5-7k lines, 15-20 days |
| **B2 changed Go** | 27 | 9,739 | `epaxos.{HandlePreAccept,PAModel,PAProof}` (init fields), `{HandlePreAcceptReply,PARModel}` (fast rule), `HandleAccept`, `HandleAcceptReply`, `HandleCommit` (`committedHere`), `StartPhase1`, `{Bcast,BcastKeep,BcastOthers}` (small diffs), `{New,NewLemmas,NewLit,NewInstance}`, `{Run,RunCalls,RunLemmas,RunSpec,RunClock}` (three channels), `HCtx`, `EpBase`, `HandlersLink`, `OutsWfProof`, `NoReply`, `Results` | ≈ 3-4k lines changed, 8-12 days |
| **B3 ghost bridge** | 14 | 3,631 | `epaxos.Ghost*` (`GhostDeliver`: a delivery is `Step.deliver`), `GhostPropose`, `ModelFacts`, `ExecModel`, `ExecFacts`: from the old `Sys` to the new (below, 12.4) | 2.5-4k lines, 5-8 days, after 12.4 |
| **B4 top level** | 5 | 1,080 | `Spec/.../TopLevelRobustness` (the statement, same text but its header), its `Proof`, `DeployDefs`, `ProgsLinked`, `BootLinked`; then the swap (§7.1) | 1-2k, 3-5 days, after M2 |
| **E copies once the hinges are in** | 130 | 32,579 | the replica framework (`replica/*`, 28), the master (9), the wire layer's other messages (`wire.Marshal.{Accept,Commit,PreAccept,PreAcceptReply}{M,U}`, `Common`, `StateOps`, `StateUnm`, `wire.{Bytes,WProg,RProg,Codec}`, `wire/Varint/*`), `Interface.{Varint,LibDeps,RpcTable,ConnBuf,Registry,Client,ReplicaSpec}`, `NetRpc.{Bindings,Calls,Methods,Specs}`, the executor (`epaxos.{ExecuteCommands*,Exec*,FindSCC,Strongconnect,Tarjan,InStack,NodeArray,UpdateCommitted*}`), `epaxos.{Attributes,UpdateConflicts,HandlePropose,Ballot,Slot,Log,Alive,Rpc,Record,CommitWf}`, the driver (`examples.epaxosnet.*`: `Kit*`, `Model*`, `Op*`, `Server*`, `Start`, `Register`, `RpcBoot`, `ClientProof`, `EntryBad`, the deployment functions `WellFormed`, `Deployment__Addrs`, `RPCAddr`, `host`, `port`, `portAlone`, `itoa`, `AddrFacts`, `DeployRepr`, `DeploymentLit`) and the program specs `Spec/.../{Client,Master,Orch,Replica,...}` | expected copies; budget 15-25% to become the part's own (≈ 5-8k lines touched, 8-12 days). Known: `Attributes`/`UpdateConflicts` (the model's conflicts map is the list `regs`, read through `lastOf`/`maxSeqKey`: a representation relation to write), the executor's modules (they read the old `Sys`'s execution fields: depend on 12.4), anything using `nR_cases`, `WellFormed`/`AddrFacts` (`MinReplicas` 3) |

**Total**: ≈ 18-26k lines new or changed, 50-75 helper-days, against §7.2's 6-10k / 15-25. The
difference is 12.4 and the representation gap (ints, `regs`), which §7.3 did not count.

### 12.4 The code-level system: what the new model leaves out (the largest unplanned item)

`Epaxos/`'s `Sys` is the code's ghost state: besides `rep` and `sent` it has `outbox`/`pending` (the
broadcasts the run loop drains), `delivered`, `ops`, `proposeChan`, `owner` (the clients' proposals and
their re-proposal tokens), `execLog`/`execCur`/`execIdx`/`gexec`/`fired` (the executor and the store, what
the top level's linearizability rests on), and its `Inv` includes the execution invariants (`InvExec`,
Lemmas 19-20). The new `Sys C` has only `rs`, `net` (FIFO streams), `sent`, `evs`, `reproposed`; M1 left
out the executor, `maxSeq`, `committedDeps`, the client replies and the beacons (§10.2).

Proposed: a **code-level system** `CSys` in the part (`Model/Code/`, defs tier): the new `Sys WCmd` plus
the old fields M1 left out, with a step relation whose every step is a `Step` of the protocol system or
leaves it unchanged (the executor's steps, a proposal entering `proposeChan`, a broadcast drained), and an
invariant `CInv S := Inv S.core ∧ InvExec S` where `InvExec` and its preservation are ported from
`Epaxos/`'s `Model/Proof/Exec*`, `HPropose`, `PM*`, `ProposeChan`, `Bcast`, `Kv`, `Crt` (≈ 9.5k lines
there), using from the protocol only Agreement and Visibility (M2's theorems) and the framing of
`Inv` across the non-protocol steps (trivial: they leave `core` unchanged). Estimate 5-8k lines, 12-18
days; it can start now (it needs M2's statements, not their proofs). The alternative, the executor in
ghost state outside any model, would move the execution invariants into Iris proofs: worse.

### 12.5 How the Iris handlers refer to the model's steps

As `Epaxos/` does (`HandleAccept.lean` against the old `hAccept`): every Go handler's spec is the
model's function of the same name, `State.lean` mirroring `epaxos.go` statement by statement:

- `r.handleX(m)`: `{ownRep r σ ∗ deliverTok …} r.handleX(m) {ownRep r (hX alive σ (absMsg m)).1 ∗
  outsOk γ i (hX alive σ (absMsg m)).2}` (`hPreAccept`, `hPreAcceptReply`, `hAccept`, `hAcceptReply`,
  `hCommit`, `hPrepare`, `hPrepareReply`, `hValidate`, `hValidateOK`, `hWaiting`), where `outsOk`
  turns each `Out` (`send`, `repropose`, `ev`) into the ghost update of `CSys` (`GhostSend`), and
  `GhostDeliver` justifies the `Step.deliver` that consumed `m`;
- the helpers the model also has as functions get their own specs against them, so each Iris proof is
  one Go function against one Lean function: `recoverFromQuorum`, `recoveryLB`, `recoveryAccept[Nop]`,
  `recoveryCommit`, `validateHere`, `invalidating`, `addInvalidating`, `endWait`, `committedHere`,
  `startPhase1`, `recoverOK`;
- `checkWaiting`: the Go loop restarts its scan after each `endWait` (which removes an entry); the model's
  `checkWaiting` is fuel-bounded (one pass per entry, plus one). The proof shows the loop's passes are at
  most the entries plus one, so the model's fuel never runs out first, and the loop invariant is "the
  state is the model's after k passes";
- the state relation: Go `int32`s are the model's `Int`s (`sint.Z`), `[]int32` deps are `List Int`, the
  conflicts maps (`conflicts`, `lastScan`, `lastPut`, `maxSeqPerKey`) are `regs` read through
  `lastOf`/`maxSeqKey`/`keyCand` (§10.2), and every model `Int` stays in w32 range (the code's ballots
  `< 2^31`: `maxBallot`; instance numbers below `MAX_INSTANCE`): proved where each is produced, as §10.4
  lists ("What M3 inherits").

The invariant laws a handler needs (`Inv` conjuncts, e.g. that `seqAt` never sees a nil instance) are
used as statements: they are M2's theorems, so the handlers can proceed in parallel with M2.

### 12.6 Order

1. (done) A0, `lake build EpaxosStar` green.
2. The two decisions of 12.2 (the wire records' namespace with the `open` substitution; `EpBound` with
   the `[EpN]` substitution): `etc/copy-part.py` gains a per-part list of (regex, replacement) applied to
   the copies (checked by `--check` like the rest). Then B0's codec half and C1 (none of the model needed).
3. E's copies, group by group (wire, replica, master, NetRpc, driver), each a build; the ones that fail
   become the part's own.
4. 12.4's `CSys` (in parallel with 2-3), then B3.
5. B2, then B1 + C2 (the bulk), then `HandlersLink`.
6. After M2: B4, `Results`, `etc/tcb-collections/epaxos-star.txt`, the swap.

### 12.7 Decisions (i76 lead, 2026-12-02)

- 12.2's problem 1: the wire records go to their own namespace (`…swiftpaxos_epaxos.wmsg`) in the part's
  own `Model/Msg.lean`, and `etc/copy-part.py` gains a per-part list of (regex, replacement) applied to the
  copies' `open` lines, checked by `--check`.
- 12.2's problem 2: option (i), a Prop class `EpBound` (`nR ≤ 7` for now; M4 replaces it) and the
  substitution `[EpN]` → `[EpN] [EpBound]` in the copies, `nR_le`/`nR_ge` restated under it in a defs
  module of the part.
- The estimate (18-26k lines, 50-75 helper-days, against §7.2's 6-10k and 15-25) is reported on #76; 12.4's
  `CSys` is accepted as the way the execution invariants are carried.

### 12.8 Steps 2-3 as done (h130, 2026-12-02)

Branch `epaxos-star-m3a/2026-12-02` (worktree /shared/etcd-grove-wt/epaxos-star-m3a).

#### Step 2 (done)

* `etc/copy-part.py`: a per-part list `Part.subs` of (regex, replacement), applied in order to every copy's
  text after its imports are rewritten (so `--check` compares the substituted text). EpaxosStar's
  (`EPAXOS_STAR_HIDE`, `EPAXOS_STAR_OPEN`):
  - `open … model …` (the token `model` alone, so `goose.model.strings` is untouched) becomes the line
    without `model`, then `open model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept
    AcceptReply ValidateOK Waiting Msg.prepare … Msg.waiting` and `open wmsg` (the hidden names are the
    model's records that clash with the wire's; `hiding` accepts the dotted constructor names);
  - `model.<wire record or enc*>` → `wmsg.…` (the wire modules write `model.Accept`, `model.encAccept`);
  - `[EpN]` / `[….model.EpN]` → `[…EpN] [Perennial.….model.EpBound]`.
  No A0 copy was changed by them.
* `Model/Msg.lean` (own): the wire records in namespace `…swiftpaxos_epaxos.wmsg` (+ Validate,
  ValidateOK (three `List w32`), Waiting, PrepareReply's `initSeq`/`initDeps`, `Msg` with codes 16-18).
  It imports `Model/Bound.lean` (hence `Model/State.lean`), so every module that sees `wmsg` sees `model`
  and `open model hiding …` never names a missing constant.
* `Model/Bound.lean` (own, defs): `class EpBound [EpN] : Prop` (`3 ≤ n`, `n ≤ 7`), `nR_ge : 3 ≤ nR`,
  `nR_le : nR ≤ 7`, and a `macro_rules` for `ep_n` that under `[EpBound]` also adds `nR_ge`, `nR_le`,
  `nR_unfold`, `fR_unfold` (as `Epaxos/`'s `ep_n`); without an instance that expansion fails and the
  model's `ep_n` is used, so M2's files are unaffected (they do not import Bound). Note `nR_ge` is now
  `3 ≤ nR` (was `5 ≤ nR`): copies that need 5 will fail (replica.{New,ClosestPeers,Dial,ServeConn,
  ReplicaListener}, master.{Run,RunLoop,New} use `nR_ge`).
* `Interface/PeerWire.lean`, `Interface/Marshal.lean` (own): encoders in `wmsg`; `encValidate`
  (= `encAccept`'s layout), `encValidateOK`, `encWaiting`, `encPrepareReply` with `u32Le initSeq ++
  encDeps initDeps`; `Msg.wf` (PrepareReply: `∧ depsWf initDeps`; ValidateOK: the three); prefix lemmas;
  `Msg.tup`; `MsgKind` = 10 kinds, codes 9-18; `ownPrepareReply` (3 slices: `InitDeps` at `dq2`),
  `ownValidate`, `ownValidateOK` (`IReplica` at `dq1`, `IInstance`/`IStatus` at `dq2`), `ownWaiting`.

#### B0 codec half + C1 (done, `lake build EpaxosStar` green, 6074 jobs)

Own: `wire/Marshal/EpaxosFixed` (Waiting = AcceptReply's proofs renamed: identical Go),
`EpaxosPrepareReply{M,U}` (extended: InitSeq then the InitDeps loop; `set_option maxRecDepth 4096`, the
11-field struct overflows `simp only [typedPointstoDef]` otherwise), `EpaxosValidate{M,U}` (Accept's
proofs, renamed by sed; `list20` → `list20v`), `EpaxosValidateOK{M,U}` (generated once by
`<scratch>/gen_vok.py`, `gen_vok_u.py` from PreAcceptReply's slice loops), `wire/Results`. Copied: the
rest of the wire layer (root `wire.Results`).

**Finding for §12.3**: `Validate`'s codec is `Accept`'s (Seq in the 20-byte header), not
`TryPreAccept`'s (Seq after the commands) as the C1 row says; `Waiting` is `AcceptReply`'s byte for byte.

Lessons (each cost a round):
* IPM goals: `simp only [List.append_assoc] at *` rewrites the spatial context too; after it the
  wprog/rdOwn lists are right-nested, so every later list argument (`wp_wprog_Write`'s rest, `wvarintN`'s)
  must be written right-nested (`X ++ (A ++ B)`), or framing fails ("cannot frame wprog").
* `try simp only [List.append_assoc] at *` (a stage with nothing to reassociate fails otherwise).
* A `wp_auto` that the previous `wp_auto` already ran past fails "no progress": `(try wp_auto)`.
* `lean-check` reports "0 errors" when it stopped at the end of the *edited* declaration; trust only
  `lake build`.

#### Step 3 (E copies): as far as it goes before B3/B4

Probed each E root with `etc/copy-part.py --list` (what its closure adds): only `Interface.Net` and
`epaxos.Tarjan` reach neither the ghost bridge nor the top-level statement.
* `Interface.Net`: **copied** unchanged (builds over `wmsg.Msg` with the substitutions; its `nR_cases`
  use did not need changing).
* `epaxos.Tarjan`: **the part's own**, one edit: it imports `Model.Bound` instead of `Model.State` (it
  imported only `Model.State`, so the substituted `[EpBound]` was unknown).
* **Blocked** (every other E group): the replica framework, the master, `NetRpc.{Bindings,Calls,Methods,
  Specs}`, the epaxos helpers (`Ballot`, `Slot`, `Log`, `Alive`, `Rpc`, `Record`, `CommitWf`,
  `Attributes`, `UpdateConflicts`, the executor) and the driver all reach
  - `Interface.EpaxosGhost` (through `Interface.Registry`, whose `regXInv` carries the protocol layer's
    start resources `epRepStart`; and `Interface.Replica` → `replica.Ghost`), which imports the old
    model's `Model.Inv`, `epaxos.GhostExec` (old `Sys`): B3 after 12.4's `CSys`; and/or
  - `examples.epaxosnet.EpCfg` → `AddrFacts` → `DeployDefs` → the top-level statement
    (`Spec/.../TopLevelRobustness`): B4.
  `etc/copy-part.py` would copy `Epaxos/`'s old `Model.{Inv,InvDefs,Sys,Proof.Basic,Proof.Laws,
  Proof.NoneRec}` with them, which clash with the part's model. Suggestion: make `Interface.Registry`
  generic in the protocol layer's start resources (a parameter instead of `epRepStart`) and split
  `EpCfg` so that `nR`'s instance does not need `DeployDefs`; then the replica framework and the master
  could come in as copies before B3/B4.

**Lead decision on h130's question** (restructure `Interface.Registry` and `EpCfg` so the replica framework
and master come in as copies before B3/B4): deferred. §12.6's order stands: `CSys` (12.4), then B3, then
E's copies; the restructuring is revisited only if B3 slips.

### 12.9 CSys, the code-level system: first pieces (h140, 2026-12-02)

Branch `epaxos-star-m3c/2026-12-02` (worktree /shared/etcd-grove-wt/epaxos-star-m3c, off `lean` 976a22d75a).
Design: h140's `csys-design.md` (fields, steps, old → new map, estimate); its substance is below.
All files in `EpaxosStar/Proof/github_com/imdea_software/swiftpaxos_epaxos/Model/Code/` (defs tier), no `sorry`,
no axiom; `lake build EpaxosStar` green, `etc/tier-check.py --check` ok. Nothing of M1 changed.

| file | lines | what |
|---|---|---|
| `Cmd.lean` | ≈90 | `EpCmd WCmd`: `isGet/isPut/isScan/isNone` = `op ==`, `sameKey` = `K ==`, `conflict` = `wConflict`, Go's `state.Conflict` statement by statement (`int64` range with wrapping add, `Uint64(V)` of the first 8 bytes), `noopCmd` = `{NONE, 0, NIL()}`; **`LawfulEpCmd WCmd`** proved (`wConflict_symm`, `wConflict_cover`) |
| `CSys.lean` | ≈370 | `CSys` (`core : Sys WCmd` + `outbox`, `ops`, `proposeChan`, `owner`, `store`, `execedUpTo`, `execLog`, `execCur`, `execIdx`, `gexec`, `fired`), the executor's functions (ported from `Epaxos/`: `ready`, `depEdge` via `inDeps`, `sccReady`, `sccLe`/`sccSort` over `Int` seqs, `execOn`, `execStoreAt`, `slotsOn`, `lexec`, `fire`, `startSCC`, `execCmd`, `instDone`), `CStep` (11 steps), `CReach`, `CReachable`; **`CStep.core : CStep S S' → Reach S.core S'.core`**, **`CReachable.core : CReachable S → Reachable S.core`** |
| `InvExec.lean` | ≈200 | `committedVal` (`∃ b, commitIssued`), `dEdge`, `sccOrd`, `eseq`, `propDead`; `InvExec` (27 conjuncts: `Epaxos/`'s `execClosed`, `execCursor`, `execPrefix`, `slots`, `clientOps`, `InvExec`, `ExecLo`, the executor's/proposals' parts of `Inv.wf`, and the new `outboxSuffix`); `CInv S := Inv S.core ∧ InvExec S`; `invExec_init` |
| `ComKeep.lean` | ≈480 | **`reach_ck`**: along protocol runs from a reachable system, every record at ≥ COMMITTED stays ≥ COMMITTED with the same `cmds`/`seq`/`deps` (`CK`), per handler in `Status.lean`'s style; `hValidate` uses `VInv.vm` (a Validate at the promised ballot finds the record undecided), `hPropose` `ownRowFresh` |
| `Facts.lean` | ≈50 | `commitIssued_mono`, `committedVal_mono`, `committedVal_unique` (from `agreement`), `committedVal_of_rec` (from `commitEv_reachable`), `CStep.ck` |

**Design decisions (for B2/B3):**
* **The core step at the handler's start, `outbox` + "handed over".** The code writes a handler's messages one
  by one, flushed, under the instance lock, and a peer may handle one before the handler ends: the protocol
  step must come first. Its messages enter `core.net` and `outbox` together; `SendMsg` takes the outbox head
  (`CStep.hand`, whether it writes or drops it: writer `nil`). Deliveries and losses take only a handed-over
  head (`CSys.handed`), so `outbox` stays a suffix of `core.net` (`InvExec.outboxSuffix`). A message the code
  dropped, or a broken connection lost, stays in `core.net` until the Iris layer loses it (`CStep.lose`)
  before the next delivery from that stream: no position bookkeeping (`delivered` is gone).
* **EXECUTED is not a protocol status.** "Executed at r" is `x ∈ execLog r`; the Iris relation reads the code's
  status as 5 exactly there. Every protocol test in `epaxos.go` is `>= COMMITTED` (grep), and the statuses in
  messages (`PrepareReply`, `PreAcceptReply`, ValidateOK) are only tested `≥ COMMITTED`, `= ACCEPTED`,
  `isPreAccepted`: B3's `absMsg` maps 5 to 4. So `instDone` leaves the core unchanged.
* **Left out of CSys:** `pending` (no pending broadcast: a handler's outputs are taken at once), `delivered`,
  `CommittedUpTo` (only for `committedDeps`, N > 7), `maxSeq`, beacons, client replies.
* **`propose` states M2's new premise** (no NONE op in the batch) in `CStep.propose`; `Step.propose` is named
  once, in `propose_core_step`, which takes that premise unused today: when M2 adds it, one line changes.

**Finding (for B2 and M1's `alive`; not fixed).** Taking the core step at the handler's start needs the
`alive` values the handler reads later: a prophecy (a prophecy patch, `NewProph`/`ResolveBool` at each
`r.alive(q)`). But M1's step has **one** `alive : Nat → Bool`, while a handler may read `r.alive(q)` several
times (several broadcasts in one step: `hPreAcceptReply`'s fast path runs `checkWaiting`, each `endWait` a
`bcastAccept`/`bcastCommit`, then `bcastCommit`; `hAcceptReply`, `hCommit`, `hValidateOK`, `hWaiting`,
`hPrepareReply` likewise), and `r.Alive[q]` can change between two reads (`replicaListener` writes it under
`r.M`, which the handler does not hold). Under `thrifty` (`take need` after the `alive` filter) two reads that
differ change which peer is sent to, so the code's sends are those of no single `alive`. Options: (a) M1:
`alive` per broadcast (an index), (b) the Go: read `r.Alive` once per handler (a snapshot slice), (c) M1: a
broadcast sends to any sublist of `bcastTo`'s (fewer sends never hurt safety, but `preAcceptsSent := to.length`
is state). (b) is the smallest.

**Old → new map, and what is left (≈ 4-4.5k lines, 9-12 helper-days):**

| old (`Epaxos/.../Model/Proof/`) | new (`Model/Code/`) | status |
|---|---|---|
| `Sys.lean`/`State.lean` executor part | `CSys.lean` | done |
| `InvDefs.lean` exec/client conjuncts, `Inv.lean` | `InvExec.lean` | done (statements, init) |
| — (protocol side: committed records kept) | `ComKeep.lean`, `Facts.lean` | done |
| `Kv.lean` (83) | `Kv.lean` | left: copy (pure `fire`/`kvScan`; names now `CSys.*`) |
| `ExecList.lean` (364) | `ExecList.lean` | left: copy (pure list facts on `slotsOn`) |
| `ExecCore.lean` (496) | `ExecCore.lean` | left: `transfer` from **Visibility** + Agreement instead of `depsCover`; needs `interfere → conflictBatch` for client commands (`OpCmdOk`: no NONE, no SCAN wrap) — a lemma on `wConflict` |
| `ExecFrame.lean` (382) | `ExecFrame.lean` | left: frame over `Reach S.core S'.core` (`committedVal_mono`, `CStep.ck`); `outboxSuffix` per step |
| `Exec.lean`, `ExecStep.lean`, `ExecDone.lean` (≈1.3k) | `ExecSteps.lean` | left: `instDone` simpler (no record write) |
| `ExecHS.lean`, `ExecCommit.lean` (354) | `ExecHandle.lean` | left: re-proposals only from `committedHere` (reached from `hCommit`, `hPreAcceptReply`, `hAcceptReply`, `recoveryCommit`); `ownerLb`'s provenance (`startPhase1`, `hRecover` copies its own `lb`) |
| `HPropose.lean` (InvExec part ≈300 of 1413), `ProposeChan.lean` (109) | `Propose.lean`, `ProposeChan.lean` | left |
| `PM*.lean`, `Bcast.lean` (≈1.46k), `Crt.lean` (269) | — | gone (old `InvPM`, pending broadcasts; `crtInstance` monotone is M2's `Mono.crt`) |
| `ExecWfInv.lean` (134) | B3 | after `ExecModel` |

**Open (lead, 2026-12-02): h140's `alive` finding.** M1 gives a handler one `alive`, the code may read
`r.Alive` several times in one handler while `replicaListener` writes it. Options: (a) an `alive` per
broadcast in M1, (b) the Go reads `r.Alive` once per handler (a fork change beyond the listed patches:
back to Upamanyu), (c) a broadcast may send to any sublist of the peers. Decided after M2 lands (each of
(a) and (c) touches M2's handlers).

### 12.10 CSys: InvExec preserved by every step (h141, 2026-12-02)

Branch `epaxos-star-m3c/2026-12-02` (worktree /shared/etcd-grove-wt/epaxos-star-m3c), on h140's §12.9.
All files in `EpaxosStar/Proof/github_com/imdea_software/swiftpaxos_epaxos/Model/Code/` (defs tier), no
`sorry`, no axiom; `lake build EpaxosStar` green, `etc/tier-check.py --check` ok. Nothing of M1 changed.

**Result.** `ExecOrd.cInv_reachable (hI : ∀ T : Sys WCmd, Reachable T → Inv T) : CReachable S → CInv S`
(`CInv S := Inv S.core ∧ InvExec S`): with M2's invariant of reachable cores as the one hypothesis,
the code-level invariant holds of every reachable `CSys`. Under it: `invExec_reachable (hP : PHyp)`
(only Agreement and Visibility of reachable cores are used) and `invExec_step` (every `CStep` keeps
`InvExec`, per step below).

| file | lines | what |
|---|---|---|
| `ExecList.lean` | ≈355 | copied from `Epaxos/` (`before`, `slotsOn`, `lexec`, `blk`); `sccLe` laws over `Int` seqs |
| `Kv.lean` | ≈90 | copied: `fire_kv_step'` (firing a fresh slot is `kvScan`'s step), `inpRangeOk` restated here |
| `ExecCore.lean` | ≈585 | ported; `PH` (reachable core + Agreement + Visibility); **`cover`**: two interfering decided instances, one in the other's deps, from **Visibility**: `interfere1 → wConflict` on commands whose range does not wrap (`interfere1_conflict`, `rangeKeys_bounds`), `isNop_false`; `transfer`, `exec_first`, `exec_again` as before |
| `ExecFrame.lean` | ≈340 | `invExec_core`: InvExec across a protocol run of the core (`reach_ck`: committed records kept; `sccSort_congr` via `List.Perm.eq_of_pairwise`; `lexec_congr`; decided edges kept by Agreement), given the step's `HPart` (outbox, owners, proposals, tokens, bookkeeping) |
| `ExecSimple.lean` | ≈365 | `hand`, `lose`, `beLeader`, `clientPropose`, `execBump`, `execSCC` (ported) |
| `ExecCmd.lean` | ≈550 | `execCmd` (ported `ExecStep`; `execStoreAt = newStore`) |
| `ExecDone.lean` | ≈160 | `instDone` (no record write now: simpler than `Epaxos/`'s) |
| `PropKeep.lean` | ≈500 | `CPK`: no handler but `handlePropose` gives a bookkeeping proposals it did not hold (`hRecover` copies its own, `committedHere` drops them), per handler, in `LbKeep`'s style; `hPropose_cpk` |
| `Repro.lean` | ≈505 | `RPro`: a handler's re-proposals are batches of distinct instances, each held before the step, dropped and committed as a Nop after it; per handler (`committedHere_rpro` needs the instance committed: its four callers just committed it) |
| `ExecHandle.lean` | ≈340 | `invExec_handle` (any handler step: sends to the outbox, re-proposals to the channel with all their slots released, new pre-accepts of owners' payloads via `Unique.lean`'s `IK (OwnInit S)`), `invExec_deliver`, `invExec_recover` |
| `Propose.lean` | ≈390 | `invExec_propose`: the batch leaves the channel (`chanOnce` ⇒ distinct cids), the fresh instance (`NamesInv`: no event, message or owner names it) is owned by the batch |
| `CInv.lean` | ≈50 | `invExec_step`, `invExec_reachable`, `cInv_reachable` |

**Changes to h140's statements (not M1):**
* `CStep.clientPropose` takes `scanOk p.cmd` (a SCAN's range does not wrap, `Cmd.lean`), and `InvExec`
  has `opsOk`. Needed: `CSys.touches` counts a SCAN's own key even when its range is empty, and
  `state.Conflict` does not order a wrapping SCAN with a PUT of its key, so Visibility gives no order
  for that pair. The run's commands meet it (`inpRangeOk`: `k + n < 2^63`), as `Epaxos/`'s `kit.pre`.
  The Iris layer discharges it where a client's PROPOSE is decoded.
* `InvExec.ownerInit` (an owner's initial payload, `OwnInit`, is its batch's commands; `slotsVal`
  follows from it and M2's `pay_reachable`) and `InvExec.ownerName` (an owned instance is ≤ its
  leader's `crtInstance`; what makes the proposed instance fresh). `InvExec` imports `Proof/Unique`.

**Lessons.**
* A handler's state written through `let (σ, o) := e; …`: `refine` with `?hk` holes unifies the
  intermediate states only when the lemma is applied to the whole output shape (`RPro.seq/pre/post`);
  a `have hk := … _ (by rfl)` before it leaves the record a metavariable ("dependent elimination
  failed" in `cp_tac`).
* A tactic continuation line indented less than the `exact` of a `case h =>` ends the tactic
  (parse error far from the cause); put `case h =>` on its own line.
* `x.lb`-style names collide across M2 files (`Regs.RP`, `hPropose_rp`): the code-level names are
  `RPro`, `*_rpro`, `CPK`, `*_cpk`.

**Left (for B2/B3):** the Iris side (prophecies, `absMsg`, `ExecModel`); the `alive` finding (§12.9 Open)
is unchanged: every `CStep` takes one `alive`, as M1.

### 12.11 B3 first half: EpCfg restructured, the ghost state over CSys, E's framework copies (h145, 2026-12-02)

Branch `epaxos-star-m3d/2026-12-02` (worktree /shared/etcd-grove-wt/epaxos-star-m3d, off `epaxos-star-m3c`
6c2d7110d3). Design: h145's `b3-design.md`. No `sorry`, no axiom; `lake build EpaxosStar` green,
`etc/copy-part.py --check`, `etc/tier-check.py --check` ok. Nothing of M1 changed.

**Finding (blocks `GhostDeliver`; for the lead).** The code does not deliver a peer stream in order, the
model does. `replica/replica.go` l. 499-509: `replicaListener` hands each message to the run loop through a
goroutine of its own (`go func(obj) { time.Sleep(...); p.Chan <- obj }(obj)`) and the message type's
channel; `epaxos.go`'s `run` `select`s among the ten channels. So the run loop can handle a stream's
messages in any order (e.g. Commit(x) before the PreAccept(x) sent before it; Accept/Commit(x, b) before
Validate(x, b)). M1's `Step.deliver` (and `CStep.deliver`) take only the head of `net fr to`; losing the
earlier ones to deliver a later one leaves the code's later handling of them with no model step. M2's
A-net stream-order fact (§11.2, `Prep.lean`) uses the order. Options: (a) M1: deliver/lose any message of
the stream (a bag per ordered pair; still at most once per position), M2's FIFO arguments redone by
causality (the explorer's non-FIFO runs found no violation); (b) Go: one channel per stream, no
goroutine per message (a change to the framework EPaxos* left alone). The ghost layer is ready for (a):
the stream relation `netOk` tags each handed message with its wire position, so delivering position k is
removing its entry, wherever it is.

**h130's restructuring (done).** `examples/epaxosnet/{DeployDefs,AddrFacts,EpCfg}` are the part's own:
the deployment record is `epaxos_dist.Deploy` (declared in `DeployDefs`, the statement's three fields), so
nothing below the driver imports the statement; `MinReplicas` 3; `EpCfg` gains `cfg_f : fR = (N - 1) / 2`
and `epNOf`'s `e = min F ((N - F + 1) / 2)` (Go's `fastFailuresFor` default); `EpCfg.epBound`. B4's
statement keeps its `Deployment` and maps it to `Deploy` field by field. `Model/Bound.lean`'s `EpBound`
gains `n_odd : n = 2f + 1`, with `nR_eq`, `fR_ge` (1), `fR_le`, `nR_cases` (3, 5, 7), `cyc_nodup`.

| file | what |
|---|---|
| `epaxos/GhostLib.lean` | `Pos.Countable` of the model's records over a countable command (`Msg` via a sum), `RState WCmd` encoded by field (`RS`, `encRS`), the fractional mono-list `rsAuth`/`rsLb`/`rsIdx`, `allocFun` |
| `epaxos/GhostDefs.lean` | `absMsg : wmsg.Msg → Option (Msg WCmd)` (beacons `none`, `sint.Z`, statuses 5 ↦ 4, `committedDeps` dropped, ValidateOK zipped); `netOk` (per stream: `net = mid ++ outbox`, `mid` tagged by wire position or `none` = dropped, positions tagged xor delivered); bodies `sysAuthB` (per replica: 1/4 of the state list, outbox and `cur` halves, the channel authority), `repFragB`, `crtLbB` (`Int`), `inChanB`, `outboxFragB` (model messages), `curFragB`, `repIdleB`, `outsOkB`, `netEntryB`/`netCellB`/`netInvB`, `epInvB`; laws (agree, excl, update, chan tokens) |
| `epaxos/GhostBasic.lean` | `runThrifty` (= `true`: `epaxos.New` passes it), `csInit`, `rsInit`, `sys_updateB`, `crtLb_*B`, `inChan_subB`, `outbox_*B`, `cur_agreeB`, `sys_allocB`, `epInv_initB` |
| `epaxos/GhostSimple.lean` | `epInvB_close`, `ep_beTheLeaderB` (`CStep.beLeader`) |
| `epaxos/GhostSend.lean` | `netOk_drop`/`netOk_write`, `netInvB_acc`, `ep_sendUpdB` (written: `CStep.hand`, wire appended, tagged), `ep_sendLostB` (dropped: tagged `none`; also the lead's (c′) skipped peers) |
| `Interface/EpaxosGhost.lean` | the API over CSys: `protoN`, `sysAuth`, `repFrag`, `crtLb`, `inChan`, `outboxFrag`, `curFrag`, their laws, `repIdle`, `sys_alloc`, `outOk`/`outsOk`, `epInv` (sealed: `∃ S, sysAuth ∗ ⌜CReachable S⌝ ∗ kv ∗ fired ∗ streams ∗ ops`), `epInv_init`, `epInv_cinv` (`CInv S` from M2's theorem `hI`), `ep_beTheLeader`, `ep_sendUpd`, `ep_sendLost`, `epRepStart` |
| copies | `Interface.Client`; `replica.Results`, `master.Results`, `NetRpc.{Bindings,Calls,Methods,Specs}` and their closures (`Interface.{ConnBuf,Registry,Replica,ReplicaSpec}`, 28 `replica.*`, 9 `master.*`) |
| own (were copies) | `replica.Quorum`, `replica.New` (`nR_cases`/`fR` with N = 3: three cases) |

**Design decisions.** The invariant holds `CReachable S`, not `CInv S`: reachability is kept by each ghost
step by `CReach.step`, needs no M2, and `epInv_cinv` gives `CInv` from M2's theorem as a premise. The
outbox fragments hold model messages; `SendMsg`'s update takes the wire message with `absMsg w = some m`.
No pending-broadcast fragment (`ProtoNames.pend` unused).

**Left (B3's second half).** The handler step (`CSys.handle` from idle: outboxes, re-proposal tokens
minted, `Mono.crt` for `crtLb`, generic over propose/recover/deliver), `ep_recover`, `ep_propose`,
`ep_clientPropose` (the ops and escrows), the executor's steps (`ep_execSCC`, `ep_execCmd` with the escrow
firing from `S.kv`, `ep_instDone`, `ep_execBump`), the `lose` of a dropped/delivered head, `ep_deliver`
(after the FIFO decision), `ModelFacts`/`ExecModel`/`ExecFacts`'s new counterparts, `Interface.EpaxosRep`
(B0), then the epaxos package's copies.

**Lessons.** `lake build --keep-going` does not exist. `iinv` at `⊤` without a credit needs the opened
parts timeless (instances for `sysAuthB`, `netInvB`) and `Inhabited CSys` (`▷ ∃`). `iframe` does not see
through `let S' := …` record projections (`S'.fired`): `rw [show S'.fired = S.fired from rfl]` first.

**Open (lead, 2026-12-02): h145's FIFO finding.** The code hands each peer message to the run loop through
its own goroutine and one channel per message type (`replica/replica.go` ~499-509), so a stream is not
delivered in order; M1 delivers FIFO and M2's stream-order facts use it (the old `Epaxos/` model delivered
at most once in any order). Investigated (helper h148): the code is safe under any at-most-once reordering (guards on status and ballot; the Validate-before-Accept/Commit fact holds by causality: Accept/Commit at b only after ValidateOKs from all of Q); five deterministic reorder tests and a non-FIFO explorer (378k runs, 0 violations). Lead decision (#76 7356282213): M1's network becomes a bag (deliver/lose any message of a stream), no Go change; M2 re-proved by helper h150 (Prep.lean's stream order replaced by a causality invariant).

**Lead decision (2026-12-02) on h140's `alive` finding:** option (c′) (helper h146's analysis): M1's
`bcastAcceptOf` sends to all N - 1 peers whatever `thrifty`; deliver/recover steps take `alive := fun _ =>
true`; the code's sends are a subsequence of the model's, the skipped ones dropped by the ghost
`CStep.hand` drop (then `CStep.lose`); `hPropose` keeps a real `alive` (one broadcast, each peer read once).
Applied (h149, 270a87f786): `bcastAcceptOf` sends to `bcastTo σ alive (nR - 1)`; no proof file changed (every lemma about it was generic in the recipient list).

### 12.12 B3 second half: the handler, recovery, proposal and executor ghost steps over CSys (h151, 2026-12-02)

Branch `epaxos-star-m3d/2026-12-02` (worktree /shared/etcd-grove-wt/epaxos-star-m3d), on h145's §12.11. No
`sorry`, no axiom, nothing of M1 or `Model/Proof/` changed; `lake build EpaxosStar` green,
`etc/copy-part.py --check`, `etc/tier-check.py --check` ok.

| file | what |
|---|---|
| `epaxos/GhostStep.lean` | `handle_outbox`, `netOk_handle` (a handler's sends enter `core.net` and the outbox together: the stream relation is kept), `netOk_congr`, `netInvB_congr_iff`, `outboxes_update`, `toks_outOk`; **`ghost_handleB`** (authority: replica `i` idle → state `σ'`, outboxes the outputs' sends, channel grown by the re-proposals, tokens minted, `S.handle (S.core.apply i σ' outs)`); **`ep_handleB`** (generic over the code-level step, closes the invariant); **`ep_recoverB`** (`CStep.recover` from `crtLb`, `alive := fun _ => true` per (c′); `crtInstance` monotone by `Mono.hRecover`) |
| `epaxos/GhostPropose.lean` | `inPre_scanOk` (`clientPropose`'s `scanOk` discharged from the connection's `inPre`), `cmdOf_isNone`, `addOps`/`addOps_reach` (the fresh proposals as `CStep.clientPropose` steps), `chan_consume`, `batch_split`, `fresh_vals`/`ops_vals`/`fresh_ids`, `sysAuthB_chan_set`, `proposeMid`/`propose_eq` (`CSys.propose` = channel/owner update, then `handle`); **`ep_proposeB`** (with the handler's `alive`, M2's `hI` for the re-proposals' commands via `InvExec.chanOps`); **`ep_clientProposeB`** (one proposal into the channel alone, its channel token minted) |
| `epaxos/GhostExec.lean` | `readyAt`/`sccReadyAt` (`CSys.sccReady` read off the fragments), `lexecAt` (= `S.lexec i`, `lexecAt_eq`), `eutOf_bump`/`eutOf_get`, `outOf_congr_lp`, `inPre_rangeOk`, `kv_step_det`; **`exec_out`** (pure: a command step fires nothing — then a non-NONE slot's op already fired with `outOf (S.lexec i) c` — or fires the slot's op `p`, a client op of `S.ops`, unfired before, by the kv model's step, with that output; from `exec_first`/`exec_again`/`slot_info`/`tokSlot`); `slotFiredB`; `ghost_execB`, `ep_execB` (generic executor step); **`ep_execSCCB`, `ep_execCmdB`** (escrow firing; post `slotFiredB`: the reply's `fired` witness for the slot's proposal), **`ep_instDoneB`, `ep_execBumpB`** |
| `Interface/EpaxosGhost.lean` | + `exFrag`, `ep_recover`, `slotFired`, `ep_execSCC`, `ep_execCmd` (takes `hI`), `ep_instDone`, `ep_execBump`; `sys_alloc` and `epRepStart` give each replica `exFrag γ i [] eutInit` |
| `Interface/EpaxosRep.lean` (new; B0's file, only these so far) | `ep_propose` (takes `hI`), `ep_clientPropose` |

**Design change to h145's ghost state (for the lead): the executor's log and `ExecedUpTo` are tracked.**
`CSys.sccReady` (hence `CStep.execSCC`) and the code's status EXECUTED ("in `execLog`", §12.9) need
`S.execLog i`, and `CStep.execBump` needs `S.execedUpTo i`; no fragment held them. Added: per replica a
ghost variable at the otherwise unused name `ProtoNames.pend i` holding `(S.execLog i, eutOf S i)`
(`eutOf S i = (List.range nR).map (S.execedUpTo i)`), halves in `sysAuthRepB` (5th conjunct) and
`exFragB γ i log eut` (the replica's; its lock invariant will hold it, with `repFrag`). `sameAt` gains
`execLog`/`execedUpTo`; `sysAuthB_chan_mono`, `sys_updateB`, `outbox_updateB` (and the interface's
`sys_update`, `sys_update_norep`, `outbox_update`) take `hex : S'.execLog = S.execLog ∧ S'.execedUpTo =
S.execedUpTo`. The store is not tracked: it is the replay of the executed sequences (`InvExec.storeOk`),
read off the fragments as `lastPut (lexecAt σ log cur idx k)`. `ep_execBump` holds `curFrag` too (the scan
runs under the lock; drop it if the code's scan does not).

**The command step's reply.** CSys has no reply outputs; `ep_execCmd`'s post `slotFired γ w idx c
(outOf (lexecAt σ log (x :: rest) idx) c)` says: unless `c` is NONE, if `w.lb`'s proposals have one at
`idx`, it has fired with the command's output against the replica's executed sequences
(`InvExec.ownerLb` makes it the slot's op). With `storeOk`, that output is what `Execute` on the store
returns (ExecFacts' `reply_ok` counterpart, left).

**Left (B3 end, B0).** `ep_deliver` and the ghost `lose` (after h150's bag network); the new
`ModelFacts` (handlers' results as record updates, per the new `State.lean`), `ExecModel` (`gr` over
`(σ, log)`, `ExRel`, `sort_eq_sccSort` for `sccSort`'s `Int` seqs), `ExecFacts` (`reply_ok`: the store's
`Execute` result against `outOf (lexecAt …)`, i.e. `storeOk` read off the fragments); `Interface.EpaxosRep`'s
heap side (`ownRep`, the lock invariant with `repFrag ∗ exFrag ∗ repIdle`, `isReplica`); then the epaxos
package's copies (none became copyable yet: every old epaxos-package proof above `Ghost*` names the old
`RState`/`Sys`).

**Lessons.** `iinv` (its side-condition `simp`) unfolds `Option.getD` in the goal: a `generalize`/`rw` of
`(w.cmds.getD []).getD idx default` after it finds nothing; do it before `iintro`. `rw [e]; rfl` errors
"no goals" when `rw` closes the goal; `try rfl`. A unification hole for the `S` of `netOk_congr` was
solved to the wrong system (`Sm` instead of `S`): give it (`(S := S)`).

## 13. G0 done: the gryff-star fork and its Go evidence (2026-12-02)

*Helper h133 of i76, branch `gryff-star-g0b/2026-12-02` (off `lean` 95d456c06f). Go only: no Lean, no
translation (no `etc/goose.py` project for the copy yet). Upamanyu's decision (#76, 7352274417): option
(a) of §9.4, e = 1 at N = 5.*

### 13.1 The series (`examples/dsverify/gryff-star`, on `3722b9bc39`, the unchanged copy)

| commit | what | justified by |
|---|---|---|
| copy (`3722b9bc39`) | `examples/dsverify/gryff` byte for byte, same module path (`gryff`) | — |
| Γ3a (`6dcc354452`) | `configureQuorums`, `quorumF`/`fastE`, `fastPathQuorum` = n - e; default e = Gryff's own (no behaviour change) | infrastructure |
| tests (`4a4143df85`) | the harness of `issues/gryff-epaxos-trypreaccept-crash` and the issue tests in the package, failing here: the TryPreAccept issues (crash, wrong-buffer, base-refusal, nil-instance, stale-attributes, scan-below-row), `TestGTryPreAcceptRecordsConflicts`, `TestGExplore`, `TestStarResidualSeed` (§3.3's thrifty N = 5 seed 10), `TestGThriftyFastPathOlderBase`, `TestStarFastPath` (N = 4, 5 non-thrifty: G18's slow path) | the upstream issues and nonissues of §3.2-3.3, §7.4 |
| Γ1a (`f38d9d496f`) | Validate, ValidateOK, Waiting (`gryffproto/starproto.go`); PrepareReply's InitSeq/InitDeps/InitBase | `TestStarMessagesRoundTrip` |
| Γ2 (`db897867ac`) | the fast rule compares every reply with the initial attributes, base included (on the old recovery) | `TestGThriftyFastPathOlderBase` passes |
| Γ1, Γ4 (`4594c7eb28`) | Fig. 3's commit path and Fig. 5's recovery replace explicit prepare and TryPreAccept; D = (seq, deps, base) | every test above passes; `TestGExplore` N = 2-5 |
| Γ3 (`7e180b8718`) | e = EPaxos*'s optimum lowered to Gryff's base condition: e = 0, 1, 1, 1 at N = 2, 3, 4, 5 (fast quorums 2, 2, 3, 4), thrifty or not | `TestStarQuorumSizes`, `TestStarFastPath` |
| tests (`7b52644fd9`) | §9.3's runs (`TestStarFiveReplicasBaseE2`/`E1`), the review's obligations (`TestStarRecoveryRaisedBase`, `TestStarRecoveryBaseInR`), the explorer's (B) check, `GRYFF_E`, crash-stop mode | §9.3, review h132 |
| driver (`2a74e479e8`) | `NReplicas` 5 (WellFormed takes 2..5); the copy in `etc/gates.sh`'s codec check | §7.4's gate at N = 3, 4, 5 |

**What G0 chose.**
- *The driver's range*: 2 to 5 replicas (`NReplicas = 5`), Gryff's whole range, as M0's `MinReplicas`
  widened epaxos-star's; G1/G2 set the proof's bound.
- *e per N* (`configureQuorums`): EPaxos*'s optimum `min(f, floor((n-f+1)/2))`, lowered while Gryff's
  base condition `(n - f - e + 1) + (floor(n/2) + 1) > n` fails. That is §9.5's rule written once: the
  optimum at N <= 4, e = 1 at N = 5. Thrifty no longer changes e; it only changes how many peers the
  leader's PreAccept (n - e - 1) and its ballot-0 Accept (n - f - 1) go to.
- *The review's (h132) obligations.* (1) A pre-acceptor records the base it raised: `handlePreAccept`
  stores `storeBase(...)` in its copy (`inst.Base`) and its reply, and initDep's base separately
  (`initBase`), so l. 57's `dep_q = initDep_q` compares a raised base with the leader's. (2) One variant
  throughout: the non-thrifty l. 22 (`handlePreAcceptReply`: every vote equal to initDep, base included)
  and the non-thrifty l. 57 (`recoverFromQuorum`: `Seq, Deps, Base` = `InitSeq, InitDeps, InitBase`);
  thrifty sending is message loss to that protocol, as in epaxos-star. Each obligation has a mutant that
  only its scenario catches: recording the leader's base fails `TestStarRecoveryRaisedBase`; an R that
  ignores the base fails `TestStarRecoveryBaseInR` (the explorer misses both).
- *h131's stall.* The copy's genericsmr never clears `Alive` either. Recovery does not depend on it:
  Recover (Prepare) and a recovery's Accept go to every peer whatever the thrifty flag, Validate to Q
  (which answered), Waiting and Commit to every peer marked alive. With upstream's thrifty Prepare put
  back, the explorer's crash mode finds the stall (908 of 1000 runs stuck at N = 3, 968 at N = 5,
  thrifty); with the fork's, none (§13.2). What is left (not in the gate: the deployment runs
  non-thrifty): a *thrifty* leader whose PreAccept or ballot-0 Accept targets a crashed peer waits
  until some replica's executor recovers the instance; a recovery led by the leader itself, or with
  the leader in Q, decides a no-op (l. 56), and the resubmitted proposal goes to the same peers. So
  thrifty + a permanently crashed peer in the leader's preferred order can keep its RMWs from
  committing (a liveness problem, not a safety one). The fix is genericsmr's: clear `Alive[q]` when
  q's connection ends (as swiftpaxos's replicaListener does, under the replica's lock). Not done:
  it is outside §9.2's design and the deployment is non-thrifty.

### 13.2 The gate

- **Package tests**: `go test ./src/... -count=1` passes (the vet check included); `go vet
  -composites=false ./...` is clean (the original fails vet's composites check, 81 unkeyed literals,
  and printf: the dlog call was in the removed `handlePreAcceptOK`).
- **Explorer** (`TestGExplore`, `GRYFF_NS=2,3,4,5 GRYFF_RUNS=2000 GRYFF_ALL=1`, thrifty
  `GRYFF_THRIFTY=1` and not, crash-stop `GRYFF_CRASH=1` and not): checks after every run agreement,
  dependencies, executions, (B) (`baseError`: every committed RMW's base is at least the
  (floor(n/2)+1)-th largest store of its key when it was invoked: review h132's form of (B)) and, after
  the final recoveries, that no live replica knows an uncommitted instance (`stuckError`). **0 failures
  in every cell** (counts in 13.4). Sanity: at N = 5 with `GRYFF_E=2`, 32 base violations in 2000 runs
  (first seed 179); with upstream's thrifty Prepare and crashes, 908/968 stuck runs (N = 3/5).
- **`TestDeployment`** (`GRYFFNET_NREP=N GRYFFNET_RUNS=10 GRYFFNET_PAR=2`, the driver's non-thrifty
  replicas): N = 3: 10 of 10 runs, 78 of 78 operations answered, porcupine Ok; N = 4: 10 of 10, 80 of
  80; N = 5: 10 of 10, 116 of 116. At most 19 of the test binary's processes at once (each run kills
  its machines when it returns).
- **§9.3** (`star_base_test.go`): at e = 2 (by hand), run (i) fast-commits r with base t0, the recovery
  from Q = {p2, p4, p5} decides it, and run (ii) decides the same, so r's CAS executes on t0 though w
  (t1) completed first, and succeeds while the replicas holding w keep it; at e = 1, no fast commit with
  3 of 5 in (i), and both runs decide a no-op.

### 13.3 Concordance: the paper's lines and the Go (`examples/dsverify/gryff-star/src/gryff/epaxosrmwhandler.go`)

| paper | Go | notes |
|---|---|---|
| Fig. 3 l. 8-10 submit | `handlePropose`, `startPhase1`, `bcastPreAccept` | D = (seq, deps, base): `updateAttributes` over the conflict tables, the base the leader's store of the key; only the replica's own proposals, at ballot 0 |
| l. 11-18 PreAccept | `handlePreAccept`, `storeBase` | pre: the message's ballot initial, `bal` initial (< 16), status NONE, else no reply; records cmd, initCmd, initDep (`init*`), dep = D plus known conflicts, the base raised to the store (recorded: obligation 1) |
| l. 19-25 PreAcceptOK | `handlePreAcceptReply`, `commitAsLeader`, `acceptAsLeader` | pre `lb.ballot` = `inst.ballot` = 0, phase preaccepted; fast: n - e - 1 replies, every one = initDep (base included); slow: n - f - 1 replies and a differing one or every PreAccept sent answered, the union (base by tag) in `lb` |
| l. 26-33 Accept | `handleAccept` | pre `b >= bal`; registers the payload (l. 30); a lower ballot gets a FALSE reply (departure 8) |
| l. 34-36 AcceptOK | `handleAcceptReply` | own vote counted: `acceptOKs + 1 >= n - f` |
| l. 37-42 Commit | `handleCommit`, `committedHere` | a committed copy is final; no ballot (departure 3) |
| Fig. 5 l. 43-45 recover | `startRecoveryForInstance`, `makeBallotLargerThan`, `bcastPrepare` | joins its ballot, answers itself; Recover to every peer (thrifty or not) |
| l. 46-49 Recover | `handlePrepare`, `recoverOK` | pre `bal < b`, else no reply; RecoverOK = PrepareReply with VBallot (abal), dep (Seq, Deps, Base), initDep (Init*) |
| l. 50-51 | `handlePrepareReply`, `recoveryLB` | Q = the first n - f distinct acceptors |
| l. 52-56, 80 | `recoverFromQuorum`, `abal`, `acceptNop` | abal = vbal with every initial ballot (< 16) and -1 as 0 |
| l. 57-60 | `recoverFromQuorum` | R by `isPreAccepted` and (Seq, Deps, Base) = (InitSeq, InitDeps, InitBase); Validate to Q, own ValidateOK at once |
| l. 61-68 | `handleValidateOK`, `addInvalidating` | I kept with the highest reported status; Waiting to every peer marked alive and to itself |
| l. 69-79 wait | `checkWaiting`, `endWait`, `handleWaiting` | event-driven, cases in the order 76, 70, 72, 74; `waitingK` the largest k received |
| l. 81-87 Validate | `handleValidate`, `validateHere`, `invalidating` | I over deps only; cmd not overwritten on a copy committed here (departure 3); ValidateOK to the coordinator only |
| Fig. 8 l. 88-90 | `executeCommands` → `instancesToRecover` | no Ω: each replica's executor recovers after `COMMIT_GRACE_PERIOD` |
| l. 91-92 | `committedHere` | the initial leader resubmits a proposal committed as a no-op (the fork's G11) |
| l. 93-94 TryRecover | — | not implemented |
| Figs. 6-7 (thrifty, App. B) | — | not implemented: thrifty only limits whom the ballot-0 PreAccept and Accept go to (message loss to the non-thrifty protocol) |

**Departures**, each a restriction of the paper's behaviours, an encoding, or Gryff's:
1. **Gryff's base is part of D** (§9.2): D = (seq, deps, base); equality (l. 22, 57) compares all three,
   union (l. 24) takes seq and deps by max and the base by its carstamp; Validate stores the base in
   initDep and computes I over deps only (Gryff's writes and reads do not go through EPaxos). The
   executor runs each RMW on `max(base, PrevValTag)` (unchanged). The fast quorum is lowered where the
   base needs it (N = 5: e = 1, §9.3).
2. D is Gryff's (seq, deps) with vector deps (q.i ∈ D iff i <= deps[q], the executor's reading); "id' ∉
   D" (l. 86) scans each row from deps[q] + 1 below `crtInstance[q]` (Gryff's crtInstance is the next
   free slot).
3. Gryff's Commit carries no ballot: a Commit is taken whatever `bal` (Agreement makes it the decided
   value), a committed copy is final, and so `bal` stays: a Validate of the ballot the replica joined
   can then arrive after a higher ballot's Commit, and `validateHere` does not overwrite a committed
   copy's command (it still records initCmd/initDep and answers; Paxos's ballots keep that ballot from
   deciding otherwise).
4. Ballots: `(k << 4) | id`; every ballot below 16 is EPaxos*'s ballot 0 (`isInitialBallot`), recovery
   ballots are >= 16, owned by `b & 15`; vbal -1 is none (abal 0).
5. Nop is the empty command list with no dependency (deps -1, base zero); it is registered nowhere (no
   command to register); the executor executes nothing for it.
6. The fast path takes Q = every vote received so far; the recovery quorum Q is the first n - f distinct
   RecoverOKs (later ones serve l. 76 only); the wait's cases are tried in a fixed order.
7. Replies are counted per message (PreAccept replies, AcceptReplies) and per acceptor (RecoverOK,
   ValidateOK), as epaxos-star (its review's caveat 4: safe over TCP, no duplicates).
8. No NACKs, but for Gryff's FALSE AcceptReply to a lower ballot, which the coordinator ignores; a
   message whose precondition fails is otherwise dropped.
9. Removed from the fork with TryPreAccept: the defer map, the short PreAcceptOK, and the broadcast
   optimization (non-leaders committing by counting PreAcceptOK/AcceptOK broadcasts; the flag is kept
   and ignored: the deployment never set it). CommitShort is kept as it was (sent only when not
   executing, which the deployment never does).

### 13.4 Explorer totals (2000 runs per N and cell)

0 failures in every cell (agreement, dependencies, executions, (B), stuck). Committed instances (no-ops)
and the recovery's Validate / ValidateOK / Waiting deliveries:

| N | non-thrifty | thrifty | non-thrifty, crash-stop | thrifty, crash-stop |
|---|---|---|---|---|
| 2 | 16000 (3273), no Validate (e = 0) | the same (thrifty sends to n - e - 1 = 1 peer = every peer) | the same (f = 0: no crash) | the same |
| 3 | 16000 (3581); 987 / 618 / 132 | 16000 (4872); 766 / 494 / 262 | 13151 (3194); 909 / 686 / 85 | 13139 (6400); 912 / 737 / 412 |
| 4 | 16000 (4972); 986 / 670 / 126 | 16000 (5898); 706 / 485 / 171 | 13916 (4924); 1129 / 878 / 110 | 13903 (9140); 1008 / 841 / 370 |
| 5 | 16000 (5445); 2250 / 1483 / 488 | 16000 (6127); 2092 / 1397 / 532 | 13589 (6036); 2708 / 2216 / 319 | 13515 (7904); 2530 / 2105 / 636 |

(Crash-stop runs commit fewer instances: proposals at a crashed replica are not made.) The explorer
reaches the wait (Waiting) at every N >= 3, but rarely; the paper's rarer lines rest on the scenarios,
as in epaxos-star (its review's caveat 3): no mutation campaign of the wait's lines was run here
beyond the two base mutants (13.1).

### 13.5 What G1 needs from G0

- The translation: a goose project `gryff-star` (`local` = `examples/dsverify/gryff-star`, root
  `GryffStar`, otherwise `gryff`'s configuration); the new file `gryffproto/starproto.go` (codecs) and
  the handler's new functions are plain Go (no closures; `sort.Slice` only in a test).
- The model's shapes: `Instance` gains `initCmds`, `initSeq`, `initDeps`, `initBase`, `waitingK`;
  `LeaderBookkeeping` is rewritten (ballot, status, the union `cmds/seq/deps/base`, the recovery's
  `preparing/validating/waiting`, `prepareReplies`, `qSize`, `rmax`, `validateOKs`, `inv*`); the handler
  gains `quorumF`, `fastE`, `waitingRecoveries`; `RecoveryInstance` and the TryPreAccept state are gone.
- (B) is now a property the proof must state (the explorer checks it): with the base in D, Agreement is
  EPaxos*'s with D opaque, and (B) is §9.2's induction over the values a ballot accepts.
- Liveness under thrifty sending with a crashed peer (13.1, h131's `Alive`): a genericsmr change, if the
  deployment ever runs thrifty.

### 13.6 Independent review of G0 (helper h137, who did not write it; 2026-12-02)

**Verdict: SOUND WITH CAVEATS.** No safety bug in the handlers; the gate missed many unsafe mutants,
now caught by 15 scenario tests (`src/gryff/star_review_test.go`, test-only; the real code passes them).
- Read Figs. 3 and 5 first and compared every handler line by line before §13: the concordance matches
  §13.3 row for row. Departure 3 (a Validate after a higher ballot's Commit) is sound by the Paxos
  argument; a Commit not setting `abal` is safe. Both obligations of §9.6 are met; §9.2's count needs the
  initial leader outside R, which l. 56 guarantees; every stored initial attribute equals the original
  PreAccept's. Quorums: e = 0, 1, 1, 1 and fast quorums 2, 2, 3, 4 at N = 2..5; only N = 3 is an
  optimized configuration, N = 2, 4, 5 run the paper's baseline protocol.
- **The deployed configurations never exercise most of Fig. 5:** with l. 56 and e ≤ 1, R plus the
  initial leader is a full quorum, so (by argument) validation never changes a decision at N = 2..5; the
  l. 65 disjuncts and l. 70 are unreachable and l. 74's threshold does not matter to safety; waits end at
  l. 72 or l. 76. So the explorer cannot catch l. 60-75 mutants; the new scenarios set e = 2 at N = 5 by
  hand. G1/G2 should know this.
- **Mutation:** 44 mutants against the default tests and `TestGExplore` (N = 2-5, four cells, 1000 runs).
  Escapes, now each caught by a new scenario: l. 74 (`>=`, abort on any Waiting, removed, the
  coordinator's own Waiting not counted); l. 65 (Lemma 11 disjunct removed, `|R| ≤ |Q| - e + 1`, abort
  whenever the coordinator is outside Q, committed disjunct removed); validation skipped; Validate not
  registering the payload; l. 86's uncommitted case removed; l. 70, 72, 76 removed and l. 76's
  initial-coordinator case removed; R ignoring seq or deps; the fast rule ignoring seq; pre-accepting
  after joining a recovery ballot (at the deployed N = 5, e = 1). Equivalent by argument: four. Not
  closed: l. 86 reading `dep`/`cmd` instead of `initDep`/`initCmd` (no counterexample found; the proof
  must use the initial attributes, as the paper does).
- **Explorer variations on the real code:** non-FIFO links 0 failures; 5% duplicated messages break
  agreement, dependencies and the base (replies are counted per message, §13's departure 7: TCP excludes
  duplicates, so G1 takes "one reply per sender" from the stream model, as M1 did); permanent crashes are
  the gate's crash-stop mode (durable storage is off: the deployment never restarts a replica).
- **Pre-existing defects (not G0's; G0 makes the first more frequent through l. 56's no-ops):**
  (1) a request whose instance is decided as a no-op is never executed or answered: its proposals go
  back on `ProposeChan`, which no loop reads, and ride only as later commands of the next batch, of which
  the executor runs only the first command and answers only the first client (liveness only); (2)
  `handleCommitShort` would be unsafe if used (it marks a copy committed but keeps its old command and
  base); it is sent only when `Exec` is false, which the deployment never sets, so the proof's
  configuration fixes `Exec` true. Both to be recorded (nonissues) before G1.

## 14. G1: gryff's proof over the EPaxos* recovery: measurement, options, plan (helper h143, 2026-12-02)

Read-only scoping of milestone G1 of `notes/epaxos-optimized-quorum-plan.md` (§7.2, §7.4: "G1's first
task is to measure how much of `PureA` is recovery"), in the shape of §12. Sources: worktree
branch `gryff-star-g0b/2026-12-02` (head `ede74964fe`, G0 done, on `lean`); `Gryff/Proof/gryff/` as on that
branch (step 2 of `gryff-general-plan.md` landed: `GrN`, 2 ≤ n ≤ 3); `EpaxosStar/` on `lean` and on
`epaxos-star-m2b-just/2026-12-02` (`d321f5981a`, M2 in progress). No Lean was built; every number below is
`wc -l` or a reading of the files.

**Naming.** The task asks for "G1 (model + invariant), G2 (code)". §7.2's G1 is gryff at N ≤ 3 end to end
and its G2 is N = 4, 5. Below, **G1** = the pure half (model, totality, invariant) and **G2** = the code
half and the top level, both at 2 ≤ N ≤ 3, which together are §7.2's G1; §7.2's G2 (N = 4, 5) is called
**G3** here.

### 14.0 Answer

- **PureA (13,688 lines) is 25 % recovery proper** (3.4k: the decision, Prepare/PrepareReply/Recover
  step cases, their interference and witness obligations). Another **23 % (3.1k) is the agreement core
  whose invariant is shaped by the old recovery** (`Abstract`/`Concrete`/`Inv` and the normal-path step
  cases); it keeps its structure but is re-proved under a new invariant. **52 % (7.1k) survives** with
  new handler cases (frames, exec-once, interference, witness, execution chain).
- **PureT (4,427) is 14 % recovery** (0.6k), 34 % EPaxos normal path (edited), 52 % register and
  framework (copied or new cases only). PureT is the *totality* proof (no `dead` branch), not "EPaxos steps
  and recovery" as §7.4 says.
- **Option (a), porting `EpaxosStar/`'s model and M2 invariant, does not fit as is**: gryff's command fits
  `C` (CAS on key 0: every pair conflicts, `LawfulEpCmd` is trivial), but the **base cannot go into `C`**
  (pre-acceptors raise it and the leader merges it by max, so `initUnique`/`keepsPayload` would be false):
  every value, message, record and event needs a `base` field and `hPreAccept` the local store. Seven
  further departures (§2.1) and gryff's Kahn bag network (no FIFO) touch most of M2's per-handler lemmas,
  and gryff's whole top-level chain (Kahn closure, prophecy codec, `PureL` linearizability, the `H*` Iris
  refinement) is built on gryff's own w32 model, so a bridge or a rebase would be needed on top.
  M2 is also unfinished (≈31.7k lines on its branch against §7.2's 12-18k).
- **Recommended: (b)**, rebuild gryff's recovery in its own model and proof style, with M2's §11.2
  auxiliary list and §11.4 case table as the design, and the new parts written n-generic (`qcard`
  counting) so that G3 shrinks.
- **Estimate**: G1 12-20k lines new or rewritten, 40-65 helper-days; G2 9-15k, 35-50 helper-days; together
  21-35k lines and 75-115 helper-days, against §7.2's 10-15k and 25-40 for the same scope. G3 stays at
  §7.2's 4-8k, 15-25 days if G1 writes its new parts n-generic. Calendar with three helpers: about
  7-11 weeks after G1 starts.
- **A useful fact for the proof (§3.3)**: at gryff's e ≤ 1, every decided non-Nop value is covered by a
  set of at least n - f - e + 1 replicas, and two such sets intersect at N = 2..5. So agreement and
  visibility of the l. 57 decision follow from gryff's existing two-coverer arguments (`decide_eq`,
  `Wp2`, `Wit2`). EPaxos*'s Lemmas 9, 11 and 12 are needed only to show that the Nop branches (l. 65,
  70, 74) never fire against a fast commit. Those branches are reachable at N = 3 (the explorer sends
  Waiting there), so the wait machinery cannot be skipped.

### 14.1 Measurement

### 1.1 PureT (4,427 lines, 14 files): totality

| class | files (lines) | total | fate |
|---|---|---|---|
| recovery | `EpRecovery` (512, less `startPhase1_ok` ≈ 28), `EpSteps.stepPrepare_ok` (≈ 40), `Ghost`'s `stepPrepare/PrepareReply/Recover` (≈ 70), `Total.recover_cases` (≈ 10), `Inv`'s `RIok`/`LBok` (≈ 15) | **≈ 620 (14 %)** | rewritten: `handlePrepare`/`recoverOK`, `recoverFromQuorum`, `acceptNop`, `handleValidate`/`validateHere`/`invalidating`, `handleValidateOK`/`addInvalidating`, `handleWaiting`, `checkWaiting`/`endWait` (new `dead` branches: `InstanceSpace[v.Replica][v.Instance]` with no range check, `handleValidate` l. 1882; `endWait`'s reads of `I`'s instances; `checkWaiting`'s `.lb`) |
| EPaxos normal path | `EpBase` 414, `EpSteps` ≈ 420, `EpReplies` 249, `Propose` 278, `EpExec` 130, `startPhase1_ok` 28 | ≈ 1,520 (34 %) | edited: `init*` fields, the fast rule, `commitAsLeader`/`acceptAsLeader`/`committedHere`; `handlePreAcceptOK` gone |
| register (participant, coordinator) | `Coord` 264, `StepCoord` 489, `StepPart` 156 | 909 (21 %) | copies |
| framework | `Basic` 273, `Frame` 214, `Inv` ≈ 154, `Total` ≈ 316, `Ghost` ≈ 423 | ≈ 1,380 (31 %) | kept, plus the new message kinds' cases (`MInv` for Validate, ValidateOK, Waiting) |

### 1.2 PureA (13,688 lines, 45 files): agreement (A1), interference (AI), witness (AW), execution chain (AE)

| class | files (lines) | total | fate |
|---|---|---|---|
| **recovery proper** | `Decide` 773, `PrepareReply` 168, `StepPrepare` 734, `StepPrepareReply` 723, `StepRecover` 542 (A1); `IntfSteps4` 155, half of `IntfSteps3` ≈ 150 (AI); `WitSteps`' PrepareReply part ≈ 150 (AW) | **≈ 3,395 (25 %)** | rewritten. Old recovery at n ≤ 3: TryPreAccept `dead`, restart of phase 1 (G9/G32), candidate updates `upd1`/`upd2` (G16, G24) |
| **agreement core shaped by the old recovery** | `Abstract` 346 (ghost `Gh`: `acc`/`prop`/`rst`/`cre`/`eq`/`fast`), `Concrete` 275 (`CInv`, `CopyOk`, `RIOk`, `eqTrack`), `Inv` 137; `StepPreAccept` 520 + `Cases` 138 (has the restart-at-b > 0 case, now gone), `StepPreAcceptReply` 549 + `Cases` 145 (fast rule), `StepAccept` 230, `StepAcceptReply` 220, `StepCommit` 205, `StepRmw` 384 | 3,149 (23 %) | re-proved under the new invariant; structure reused (Paxos part of `Abstract`, `chosen_unique`, the step-case shapes) |
| frames and infrastructure | `StepBase` 315, `StepFrame` 552, `StepHelp` 239, `StepSim` 314, `StepPreAcceptFrame` 650, `StepExec*` 129, `Exec` 754 (exec once) | 2,953 (22 %) | kept; new handlers' cases (`peel`) |
| interference (D1 = Visibility) | `IntfDefs` 187, `IntfFrame` 263, `IntfFun` 312, `IntfInv` 156, `IntfQuiet` 152, `IntfRun` 27, `IntfStep` 188, `IntfConf` 89, `IntfSteps` 191, `IntfSteps2` 259, half of `IntfSteps3` ≈ 141 | 1,965 (14 %) | kept; `validateHere`'s registration (`updateConflicts`) is a new recording step; `CandI` becomes the bookkeeping's (c, D) |
| witness ((B)) | `WitDefs` 308, `WitRun` 203, `WitShapes` 82, `WitStep` 143, `WitSteps` ≈ 299 | 1,035 (8 %) | kept; §9.2's induction (§3.4) |
| execution chain | `AEChain` 642, `AEList` 166, `AEStep` 383 | 1,191 (9 %) | kept (generic over `AgreeH`/`InterfH`); `AEStep` gains the new handlers' cases |

**Recovery proper: 3.4k (25 %). Rewritten (recovery + core): 6.5k (48 %). Kept with new cases: 7.1k (52 %).**

For comparison, `Epaxos/`'s old model (31.1k lines, TryPreAccept recovery at N = 5, 7) has ≈ 9.5k of
recovery files (`HRecover` 1541, `HPrepare` 1397, `RecPhase1` 1295, `RecCommitNew` 1154, `RecAccept`
1037, `HDecide` 952, `HPrepReply` 802, `RecCommit` 690, `Decide` 615): about 30 %, the same share.

### 1.3 The rest of `Gryff/Proof/gryff/` (126.7k lines, 437 files)

| touched by G0's diff | directories (lines) | why |
|---|---|---|
| model | `Model` (2,458): `Types`, `Msg`, `Codec`, `StepEpaxos` 314, `StepRecovery` 167, `Step` | new fields, three message kinds, the handlers |
| pure | `PureT` 4,427, `PureA` 13,688, `PureP` 1,523 (deps range over the new messages; `PropQ`'s re-proposals through `acceptNop`/`committedHere`) | above |
| EPaxos handler Iris proofs | `H2` 2,002, `H2a` 2,197, `H2b` 1,876, `H2c` 2,880, `H2c2` 2,469, `H3` 2,699 (14.1k) | 17 changed Go functions (817 lines), 27 new (505), 12 gone (390) |
| wire and run loop | `Wire` 9,430 (partly), `B` 5,486 (`Tables`, `Loop`, `Handler`: three new RPCs), `N` 8,945 (message-kind table), `Replica2` 2,802 (`State`: `Instance`'s five new fields, the rewritten `LeaderBookkeeping`) | `gryffproto/starproto.go` (Validate, ValidateOK, Waiting; PrepareReply's `InitSeq/InitDeps/InitBase`) |
| unchanged (copies) | `Kahn`, `Pure` (but `Agree`'s `CommittedIn` clause), `PureL`, `PureLa`, `PureLb`, `PureLc`, `Proto`, `Proto2`, `Proto2P`, `H1` (register), `X` (executor), `Server`, `Rpc`, `Client`, `Cfg`, `Start*`, `examples` (≈ 75k) | the register, the executor, linearizability: only through `Pure/Agree`'s and `PureA/WitRun`'s statements |

The pure layer's interface to the rest is small: `agree_run`/`agree` (one committed `IVal` per instance),
`interf` (D1), `exec_agree`/`exec_same`/`exec_nodup`, `witness_cut` (AW → `PureL/Witness`), and
`Pure/Totality`'s `total_msg`/`total_free`. Their statements survive; only `CommittedIn`'s message clause
(`PrepareReplyM` reporting a committed copy) and the new message kinds in `Msg` change.

### 14.2 Options

### 2.1 (a) Port `EpaxosStar/`'s model and M2 invariant into a `GryffStar/` model

What fits:
- `C` = gryff's `Cmd` (always a CAS on key 0): `sameKey` true, `isGet` false, `conflict` true;
  `LawfulEpCmd` holds trivially and Visibility gets simpler (every pair conflicts).
- The handlers have the same names and the same control flow (`recoverFromQuorum`, `validateHere`,
  `endWait`, ... compared line by line): G0 ported epaxos-star's Fig. 5 code.

What does not:
1. **D = (seq, deps, base).** The base is not payload: a pre-acceptor raises it to its store
   (`storeBase`), the leader's slow path takes the max, l. 22/57 compare it, `initBase` records it. Put
   into `C`, `initUnique` and `keepsPayload` (Inv. 6) and A-payload become false. Needed instead: a
   `base` field in `Val`, `PreAccept`, `PreAcceptReply`, `Accept`/`Commit`, `PrepareReply`, `Validate`,
   `InstRec`, `LbRec`, `Ev`; `hPreAccept` takes the replica's store (a step parameter, like `alive`);
   a merge by carstamp. Agreement and Visibility are D-opaque, so the *arguments* carry over, but every
   per-handler lemma's text changes.
2. **Commit carries no ballot** (13.3 departure 3): a Commit is taken at any `bal` and leaves
   `bal`/`vbal`; a Validate can then meet a committed copy at its ballot. This changes `hCommit` and the
   conjuncts that read it (`stableDecided`, `abalDecided`, A-rok, A-net, `stateRecorded`).
3. **Nop is the empty list**, registered nowhere (epaxos-star: `[noopCmd]`, registered).
4. **Ballots** `(k << 4) | id`, every ballot below 16 initial, owner `b & 15` (epaxos-star: owner
   `b mod n`, initial `x.q`, recovery `≥ n`).
5. **`crtInstance` is the next free slot** (epaxos-star: the last used): A-crt/A-named shift by one.
6. **deps is a fixed `[5]int32`** (rows ≥ n are -1) where epaxos-star's are of length n.
7. **Gryff's network is a Kahn bag** (`Kahn/Defs.lean`: a message is delivered while its sent count
   exceeds its received count, in any order, with no sender field), where `EpaxosStar`'s `Sys` has FIFO
   streams per pair. M2's FIFO-based files (`LbNet` 1,183, `LbCnt` 814, `LbPA` 1,157, `Prep` 1,024,
   `Valid` 1,411) count one reply per stream and order a Validate before an Accept at its ballot. Under a
   bag these become multiplicity and causality arguments, as gryff's own `prepMult` already is.
8. w32 against `Int`, `AMap` conflict tables against `regs`, `Except Fail` totality against total
   functions.

Then gryff's top level still needs the facts over its own Kahn/w32 model: either a simulation from
gryff's runs to the ported `Sys` (the size of M3's §12.4 + B3, 3-6k), or a rebase of gryff's
`H2*`/`H3`/`Replica2` onto the ported model, which is M3 for gryff. And M2 is not finished: its branch
has ≈ 31.7k lines; the agreement/visibility cycle (h139's `FastGuard`), A-lb past l. 57 and the final
induction are still open. A port now would follow a moving target.

Cost: rework of most of M2's ≈ 32-40k lines (every per-handler obligation lemma, given 1-8) plus the
bridge, 25-40k lines in all. Gain: n-general for free, so G3's protocol half disappears.

### 2.2 (b) Rebuild gryff's recovery in `PureT`/`PureA`, M2 as the design

- Keep gryff's model style (w32 code mirror, `Except Fail`, Kahn bag, ghost `Gh` per instance) and
  everything that reads it. 52 % of PureA, 86 % of PureT and about 75k lines of the rest are copies
  or get new cases only.
- The new invariant is M2's, restated in gryff's vocabulary: §11.2's auxiliary list (A-init, A-rok 1-5,
  A-one, A-ack, A-fastQ, A-lb per phase, A-waitK, A-named/A-crt) and §11.4's table (fastSeen,
  validateFinds, waitingExcludesFast, chosenSafe, fastSafe, decidedOrigin), with gryff's
  simplifications:
  - one command kind, all conflicting;
  - no phase-1 restart (the `rst` ghost and G9/G32 disappear);
  - the l. 57 decision is covered by two-coverer arguments at e ≤ 1 (§3.3).
- Reuse at the Lean level: only representation-free lemmas (`Quorum.lean`'s `inter_count` and filter
  lemmas, next to gryff's own `qcard_inter`), and M2's proof-pattern lessons (§11.5).
- The new parts are written n-generic (`qcard`, not "two distinct replicas"). G1 then rewrites 48 % of
  PureA in counting form, and G3 is left with the surviving pair-based parts (AI's `Wp2`, AW's `Wit2`,
  the A1 frames) and the Go-side `Fin n` work.

Cost: §4's 21-35k lines for G1 + G2. **Recommended**: it reuses more of what gryff's top level stands on,
it does not wait for M2, and every departure in 2.1 is already in gryff's model or is a local change there.

### 2.3 What changes for the base (§9.2's (B) induction) under (b)

The witness invariant AW (`WInv`: a replica `w` *witnesses* base `b` of instance `(q, i)` when `w`'s store
at the instance's creation is at most `b`'s tag; STRONG copies have two distinct witnesses, `Wit2`, which
at n ≤ 3 is a majority) gains, by §9.2's cases:
- ballot 0, fast path: every reply equals the initial attributes, base included, so the leader and the
  n - e - 1 ≥ 1 repliers witness it (at N = 3, 2 witnesses; at N = 2, e = 0, both replicas);
- slow path: the max over n - f replies, unchanged from today's `Wit2`;
- l. 57 (R): a reply in R has its raised base equal to `initBase`, so its sender's store was at most
  `initBase` at pre-accept time, hence at creation (stores only grow). The leader's store at creation is
  `initBase`, and the leader is not in Q by l. 56. So `R ∪ {L}` (≥ n - f - e + 1) witnesses it: at
  N = 3 that is `Wit2`; G3's counting form is §9.2's condition `(n - f - e + 1) + (⌊n/2⌋ + 1) > n`;
- Validate: the bookkeeping's `(c, D)` is R's, and it carries its witnesses to the validated copies'
  `initBase` (a new `CopyW` clause);
- copied reported values (l. 54-55, 72-73, 76-79): by induction (an ACCEPTED reply is STRONG, so `Wit2`);
- Nop: no command, nothing to witness.

The consumer (`PureL/Witness`'s `witness_committed` against the majority frontier) is unchanged at N ≤ 3.
The two §9.6 obligations are model facts here: a pre-acceptor records its raised base as its own
(`inst.Base`) and the leader's separately (`initBase`), and the fast rule and recovery use the same
non-thrifty variant.

### 14.3 Notes for the proof

### 3.1 Configurations (G0's `configureQuorums`)
- N = 2: f = 0, e = 0, Q = both replicas, so the leader is always in Q. Only l. 53-56 are reachable;
  there is no Validate.
- N = 3: f = 1, e = 1, Q = the two non-leaders, |R| ≥ 1. Validate, ValidateOK and Waiting are all
  reachable (§13.4: 987 / 618 / 132 deliveries in 2000 runs).

### 3.2 The agreement/visibility cycle comes back (h139)
- The Nop branches need "x was not fast-committed":
  - l. 65's committed `y ∈ I` and l. 70 by Visibility of the fast-committed `x` with `y` (the
    validated `D` excludes `y`; the report excludes `x ∈ deps(y)`);
  - l. 65's Lemma 11 disjunct, at N = 3, by `coord(y) = L`: both instances are L's own, so the later one
    has the earlier in its initial deps;
  - l. 74 by Lemma 12.
- Old gryff proves AI's `IInv` separately, with A1's `CInv` as a helper; A1 never needed interference.
  Now A1 needs AI for fast-committed values. Break the cycle as `FastGuard` does: visibility of a
  fast-committed value comes from its creation and pre-accept facts alone (two coverers: the leader
  and the equal replier), without agreement.

### 3.3 e ≤ 1 makes the decision cheap
- Coverer sets: fast path n - e, slow path n - f, l. 57 `R ∪ {L}` ≥ n - f - e + 1. Any two meet at
  N = 2..5: `2(n - f - e + 1) > n` for (n, f, e) = (2, 0, 0), (3, 1, 1), (4, 1, 1), (5, 2, 1).
- So agreement of the l. 57 decision is the old `decide_eq`: two non-leaders in R carry the one
  initial value (`initUnique`).
- Visibility of the l. 57 decision is the old `Wp2`: the leader covers by creation; a member of R
  covers by an unchanged pre-accept.
- This agrees with 13.6's review ("validation never changes a decision"). The proof still has to show
  the Nop branches safe (3.2).

### 3.4 Gryff's bag network
- No FIFO, so the per-stream arguments of M2 (`LbPA`'s one reply per stream, A-net) become
  multiplicities (sent count ≤ 1 per (sender, kind, x, b), as `prepMult`) and causality.
- An Accept or Commit at β leaves the coordinator only after every ValidateOK of Q, so every member
  of Q handled its Validate first. Members outside Q get no Validate.
- Departure 3 (a Validate after a higher ballot's Commit) must be allowed by the invariant:
  `validateHere` rewrites `init*` on a committed copy but not its `cmds`.

### 14.4 Staged plan

### G1: the pure half (model, totality, invariant), 2 ≤ N ≤ 3, part `GryffStar/`

| step | what | files | lines | helper-days | lands |
|---|---|---|---|---|---|
| G1.0 | infrastructure: goose project `gryff-star` (`local` `examples/dsverify/gryff-star`, root `GryffStar`, `gryff`'s configuration); `etc/gen-init.py` part entry; `etc/copy-part.py` part `GryffStar` (sources `Gryff/`, then the main tree); `lakefile.toml` `lean_lib GryffStar`; `etc/exit-check.py` per-program resolution as for `EpaxosStar`; copies of `Kahn`, `Pure`, `PureL*`, `Proto*`, `Lib`, `Lab` | generated + configs | 0 hand | 2-3 | translation + copies; `lake build GryffStar` green |
| G1.1 | the model: `Types` (`Copy` + `initCmds/initSeq/initDeps/initBase/waitingK`; `LB` rewritten: ballot, status, union `cmds/seq/deps/base`, `preparing/validating/waiting`, `prepareReplies`, `qSize`, `rmax`, `validateOKs`, `inv*`; `RState` + `quorumF/fastE/waitingRecoveries`), `Msg` (Validate, ValidateOK, Waiting; PrepareReply's `init*`), `Codec` (three kind words; the trace prophecy's encoding), `StepEpaxos` (PreAccept's `init*` and `storeBase`, l. 22's fast rule, `commitAsLeader`/`acceptAsLeader`/`committedHere`), `StepRecovery` rewritten (`handlePrepare`/`recoverOK`, `handlePrepareReply`/`recoveryLB`/`recoverFromQuorum`/`acceptNop`, `handleValidate`/`validateHere`/`invalidating`, `handleValidateOK`/`addInvalidating`/`inQuorum`, `handleWaiting`, `checkWaiting` (fuel = entries + 1), `endWait`), `Step` dispatch; `Replay.lean` (by `decide`: a fast commit then a recovery through Validate at N = 3; a Waiting; l. 56's Nop) | `GryffStar/Proof/gryff/Model/*` | 1.2-2k | 5-8 | model + replays (non-vacuity) |
| G1.2 | totality | `PureT/{EpRecovery, EpSteps, EpReplies, Inv, Ghost, Total, Propose}`, `Pure/Totality` | 1.5-2.5k | 6-9 | `total_msg`/`total_free` over the new model |
| G1.3 | **agreement (A1)**: the ghost (`Gh`: drop `rst`; add validated, `recAccept`, `waitingSent`), `CInv` (M2's aux list in gryff's vocabulary, n-generic), the decision (`Decide` for l. 52-60, 61-68, 69-79), step cases for every handler, the final induction with the cycle broken (3.2) | `PureA/{Abstract, Concrete, Inv, Decide, PrepareReply, StepPrepare, StepPrepareReply, StepRecover}` rewritten; new `StepValidate`, `StepValidateOK`, `StepWaiting`, `CheckWaiting`; `StepPreAccept*`, `StepPreAcceptReply*`, `StepAccept*`, `StepCommit`, `StepRmw` re-proved; frames extended | 7-11k | 22-33 | `agree_run` over the new model |
| G1.4 | interference (AI): `validateHere`'s registration, the l. 57 and l. 72/73 decisions (`Wp2`), visibility for fast-committed values without agreement (3.2) | `PureA/Intf{Steps2,Steps3,Steps4,Inv}` + new cases | 1.5-2.5k | 5-8 | `interf` |
| G1.5 | witness (AW): §2.3 | `PureA/Wit{Defs,Steps,Shapes}` | 0.6-1.2k | 3-5 | `witness_cut` |
| G1.6 | the rest of the pure layer: `AEStep`, `Exec`, `PureP` (deps range of the new messages, `PropQ` through `acceptNop`), `Pure/Agree`'s `CommittedIn`, `PureL*`/`PureLc` where they peel handlers | as listed | 0.5-1.5k | 3-5 | `Pure/Agree`, `Lin` statements over the new model |
| **G1** | | | **12-20k** | **40-65** | |

Order: G1.0 → G1.1 → {G1.2, G1.3, G1.5} in parallel → G1.4 (with G1.3's cycle) → G1.6. Three helpers;
G1.3 splits, as M2 did, by conjunct group after its invariant is stated: (i) Paxos, (ii) fast path and
Validate, (iii) wait and Nop branches.

### G2: the code half and the top level, 2 ≤ N ≤ 3

| step | what | files | lines | helper-days |
|---|---|---|---|---|
| G2.0 | trace prophecy patch `etc/proph-patches/gryff-star/01-trace-prophecy.patch` (port of `gryff`'s 464 lines; the new events' resolutions), `etc/prophcheck` | patch | — | 1-2 |
| G2.1 | wire: Validate, ValidateOK (three slices), Waiting codecs; PrepareReply's `InitSeq/InitDeps/InitBase` (M3's C1 was 1.6k) | `Wire/{Enc,Specs}`, `N/{Marshal,WireDefs}` | 1.5-2.5k | 4-6 |
| G2.2 | heap ↔ model: `Instance`'s five fields, the new `LeaderBookkeeping`, `waitingRecoveries` | `Replica2/State`, `H2/{InstOpen,EpState}` | 0.8-1.5k | 3-5 |
| G2.3 | normal-path handlers | `H2` (PreAccept), `H2a` (attributes), `H2b` (phase 1, bcast), `H2c` (Accept, AcceptReply, Commit, `committedHere`), `H2c2` (PreAcceptReply; PreAcceptOK gone) | 2.5-4k changed | 8-12 |
| G2.4 | recovery handlers, `H3` rewritten: `handlePrepare`, `recoverOK`, `handlePrepareReply`, `recoveryLB`, `recoverFromQuorum`, `acceptNop`, `handleValidate`, `validateHere`, `invalidating` (scan loop), `handleValidateOK`, `addInvalidating`, `inQuorum`, `handleWaiting`, `checkWaiting` (a loop restarted by `endWait`), `endWait` (M3's B1 + C2: 5-7k) | `H3/*` + new | 4-6k | 13-18 |
| G2.5 | run loop and registry: three new RPC codes and channels (`Loop`), `NewEPaxosRMWHandler`, `configureQuorums` | `B/{Tables,Loop,Handler,NewReplica}`, `N` | 0.8-1.5k | 3-5 |
| G2.6 | top level: `TopLevelRobustness` (statement text unchanged but its header), `ProgsLinked`, `BootLinked`, `Link` (`etc/gen-link.py --gryff-star`), `etc/tcb-collections/gryff-star.txt`; then the swap (§7.1: delete `Gryff/` and `examples/dsverify/gryff`, project `gryff` → the star tree) | `examples/gryffnet/*` | 0.5-1k | 3-4 |
| **G2** | | | **9-15k** | **35-50** |

G2.1, G2.2 and G2.5 can start after G1.1, because the handlers refine the model's functions, not the
invariant (§12.5). G2.3 and G2.4 can start after G1.1 too, using `Pure/Totality`'s statements. Unlike
M3, gryff needs no code-level system (§12.4): its model already has the executor and the register.

### G3 (§7.2's G2): N = 4, 5
§7.2's 4-8k, 15-25 days, of which:
- `GrN` widened to 5;
- the surviving pair-based PureA parts in counting form (AI's `Wp2`, AW's `Wit2` → §9.2's
  condition, the A1 frames);
- the Go proofs' `Fin n` elements beyond 3 (ports, peers, `R.N`);
- `WellFormed` 2..5.

The model and G1's new parts need no change.

### 14.5 Risks

1. **Estimates.** M2 is at ≈ 31.7k lines and unfinished against 12-18k planned; M3 was re-estimated at
   18-26k against 6-10k. Treat the upper ends as likely, and budget one round of "an invariant is false
   of the code: a fork fix, then a re-proof" in G1.3.
2. **The cycle** (3.2). It is designed in M2 (`FastGuard`, h139) but has not been proved there end to
   end yet.
3. **The bag network** (3.4). Every M2 argument that leaned on FIFO is redone by multiplicity and
   causality. The old gryff A1 shows the technique works, but only at n ≤ 3 with pairs.
4. **Departure 3** (Commit without a ballot): the invariant must allow a Validate on a committed copy
   and `init*` rewritten there. 13.6 argued it sound; not yet stated as a conjunct.
5. **The driver's range.**
   - G0 set the copy's `NReplicas` to 5, so the copy's `WellFormed` takes 2..5.
   - A G2 top level at N ≤ 3 needs either `NReplicas = 3` in the copy (a one-line Go change with its
     test) or G3 first.
   - **Decision needed** (lead / Upamanyu) before G2.6.
6. **13.6's pre-existing defects**, to be recorded as nonissues before G1 (13.6 says so):
   - (1) a no-op'd request is never answered. It is liveness only, and l. 56 makes it more frequent.
     Check that `gryff_robust`'s "not stuck" is unaffected (a client blocked on a reply is not
     stuck in Perennial's sense; not verified here).
   - (2) `handleCommitShort` is unsafe if used. The model keeps CommitShort `never` (Exec = true).
7. **Struct ripple.** `Instance` gains five fields and `LeaderBookkeeping` is rewritten. Every Iris
   proof that opens them changes: `H2*`, `H3`, `X`'s executor reads, `Replica2`. `InstOpen` limits the
   ripple but does not remove it.
8. **The wait loop.** `checkWaiting`/`endWait` mutate the list they scan, and `invalidating` scans
   every row past D (§7.6 risk 3). These need costly Iris loop invariants in G2.4.
9. **Build cost.** `PureA` imports are deep (`PureT/Basic` imports `Pure/Agree`, which imports all of
   `PureA`). A rewrite of `Concrete` rebuilds most of the pure layer. Keep the new invariant's
   definitions in a defs module that changes rarely.

### 14.6 Decisions to ask for

1. Option (b) (recommended) over (a).
2. The copy's `NReplicas` = 3 for G2's top level, or G2 waits for G3 (5 above).
3. Whether G1's new parts are written n-generic (recommended: about +10-15 % on G1.3/G1.4, and it
   removes most of G3's PureA work).

### 14.7 Lead decisions (2026-12-02)

- Option (b), gryff's own model and proof, with M2's auxiliary list (§11.2) and case table (§11.4) as
  the design; the new parts are written N-generic (`qcard` counting), so G3 (N = 4, 5) shrinks.
- The copy's `NReplicas` (5) is left as is until G2's statement is drafted; the statement's range is
  chosen then (a one-line Go change to 3 if G3 is not done).
- The estimate (G1 + G2: 21-35k lines, 75-115 helper-days, about 2-3x §7.2's) is reported on #76.

# Notes for plan §14 (h144, G1.0 and G1.1; branch gryff-star-g1a/2026-12-02)

### 14.8 G1.0 and G1.1 as done (h144, 2026-12-02)

**G1.0 (infrastructure).**
- `etc/goose.py`: project `gryff-star` (`local` `examples/dsverify/gryff-star`, root `GryffStar`,
  gryff's configuration, `lean_roots` `gryff=GryffStar`). No prophecy patch yet (G2.0 ports
  `etc/proph-patches/gryff/01-trace-prophecy.patch`).
- **Go change needed for the translation** (commit "G1.0 (Go)"): goose's modelcheck refuses a copy of
  a struct or array between two memory places (`docs/design/unsafe-memory.md`, R4). G0's handler had
  twelve (`inst.initBase = preAccept.Base`, `lb.deps = inst.initDeps`, `lb.base = chosen.Base`, ...,
  `ValTag` and `[5]int32`). Each now goes through a local (`gooseCopy30`-`41`, the fork's existing
  T1 idiom). No behaviour change: `go vet` is clean and `go test ./src/gryff` passes. Note that
  `go test ./src/...` fails at `src/genericsmr` on vet's printf check (`genericsmr.go:370`,
  `log.Println` with `%v`). That file is unchanged from G0 and gryff's copy, so the failure is
  probably the Go toolchain's newer vet, not G0. §13.2 says the suite passed.
- `etc/gen-init.py`: `PLAIN_PARTS` entry `gryff-star` (gryff's, root `GryffStar`), with
  `gryff_star_special`. It is gryff's configuration but for the package `gryff`: the G0 series
  removed `tpa`, `paokr`, `aokr` and `deferMap`, and without the patch there is no `init()` (no
  `traceProph`). A first `gen-init.py` run, made before copy-part's copies existed, gave
  `gryffcommon/Init.lean` without `[HasExt reflectExt]`. A second run fixed it. Run copy-part first.
- `etc/copy-part.py`: part `GryffStar` (sources `Gryff/`, main tree; roots the 17 package facts
  `Proof/gryff/**/Base.lean` and `Model.Step`, `Model.Codec`). There are 42 copies: the model's
  closure, which is `Kahn/Defs`, `Lab/*`, `Names`, `Proto/{Inv,InvDefs,InvPure,InvSteps,Fire,Model,
  TagOrder,Epaxos}` and `Replica/{ExecModel,Tarjan}`.
  **Departure from §14.4's G1.0 row:** `Pure`, `PureL*`, `Proto2*` and `Lib` are not copied.
  - Each of them imports the model, directly or through `PureA`/`PureT`. `Lib/ReadFullLt` reaches
    `N`/`Wire`.
  - Copying them would copy most of `Gryff/`'s pure layer, which G1.1's model change then breaks.
  - They are added (a root in `gryffstar_roots`) when G1.2-G1.6 take them over.
- `lakefile.toml`: `lean_lib GryffStar` (glob `GryffStar.+`), in `defaultTargets`.
- `etc/exit-check.py` needed no change: M1's per-part resolution covers it. It passes.
- Checks: `lake build GryffStar` (VM, 5856 jobs) passes. `goose.py --check`, `gen-init.py --check`,
  `copy-part.py --check`, `tier-check.py --check` and `exit-check.py` are ok.

**G1.1 (the model, `GryffStar/Proof/gryff/Model/`).** The part's own files are `Types`, `Msg`,
`StepBase`, `StepEpaxos`, `StepRecovery`, `StepExec`, `Step`, `Codec` and the new `Replay`. `GrN`
and `StepGryff` stay copies.

| file | what changed |
|---|---|
| `Types` | `Copy` + `initCmds : Option (List Cmd)` (none = Go's nil, EPaxos*'s ⊥), `initSeq/initDeps/initBase`, `waitingK`; `LB` rewritten (ballot, status, allEqual, preAcceptOKs, preAcceptsSent, acceptOKs, the union `cmds/seq/deps/base`, `preparing/validating/waiting`, `prepareReplies`, `qSize`, `rmax`, `validateOKs`, `nValidateOKs`, `inv` as one list of triples, numReplicasExecuted, repliedClient); `RecoveryInstance` gone; `PrepareReplyM` moved here (with `initSeq/initDeps/initBase`); `RState.waitingRecoveries`; `nilDeps` (Go's `nilDeps()`) replaces the all-zero `nildeps` |
| `Msg` | `ValidateM`, `ValidateOKM` (three lists, as the wire), `WaitingM`; `preAcceptOK` gone |
| `StepBase` | `quorumF`, `fastE` (`configureQuorums` literally, `lowerE`), `fastPathQuorum`, `slowQuorum`, `iw`; `bcastIds` (id-order loop of `bcastPrepare` and the Waiting broadcast); `FPQ` gone (`NHALF` kept for `StepGryff`) |
| `StepEpaxos` | `conflictBatch`, `isPreAccepted`, `abal`, `inDeps`, `isNop`, `newInstance(Default)`, `newLB`, `raiseCrt`, `instOrDefault`, `modLB`, `storeBase`; `startPhase1` (records `preAcceptsSent`), `stepPreAccept` (EPaxos*'s pre, `init*`, `storeBase`), `acceptAsLeader`, `acceptNop`, `committedHere`, `commitAsLeader0`/`commitAsLeader`, `stepPreAcceptReply` (l. 22's rule with `fastPossible`), `stepAccept`, `stepAcceptReply`, `stepCommit`; and the wait: `recoveryLB`, `endWait` (`endWait70`, `endWait74`), `checkWaitingPass`, `checkWaitingF`, `checkWaiting` |
| `StepRecovery` | `recoverOK`, `stepRecover`, `stepPrepare`, `LB.inQuorum`, `invRange`/`invalidates`/`invalidating`, `validateHere`, `addInv`/`LB.addInvalidating`, `stepValidateOK`, `stepValidate`, `recoverFromQuorum`, `stepPrepareReply`, `stepWaiting` |
| `StepExec` | `handleExecuted`: no-op when `clientProposals` is empty (gryff-star); threshold `N/2 + 1` (was the constant 2) |
| `Step` | dispatch: `validate`, `validateOK`, `waiting`; `preAcceptOK` gone |
| `Codec` | 11 unused; 25-27 Validate, ValidateOK, Waiting; PrepareReply's `init*`; `decEv_enc`, `decEv_shorter` re-proved |
| `Replay` (new) | `kahn.enabledB`/`runSched` (a checked schedule is `kahn.Reach`), a simulator `G` producing the traces, `replay_sound`; `replay_fast_validate`, `replay_waiting`, `replay_nop` at N = 3 by `decide +kernel` |

**Modelling decisions (for G1.2-G1.6 and G2).**
- **`checkWaiting` is re-entrant in Go.** `endWait`'s l. 76 commit calls `commitAsLeader`, which
  ends with `checkWaiting()`. This nested call overwrites `e.waitingRecoveries`, and the outer pass
  overwrites it again when it ends.
  - The model mirrors this. `checkWaitingF fuel`: one pass over the list captured when the pass
    began. A nested `checkWaiting` runs with one less fuel and reads the current list. At the end
    of the pass, `still` is assigned.
  - Running out of fuel is `dead`. The fuel is `(L + 1)^2 + 1` (L = entries). G1.2 must show
    that this suffices.
- **`nil` against empty.**
  - `cmds` and `LB.cmds` keep `[]` for nil. Go distinguishes nil only in `isNop`, which is read only
    on committed copies, and those are never nil. This is a G2.2 representation obligation.
  - `initCmds` is an `Option`. EPaxos*'s ⊥ is visible to the invariant.
  - `clientProposals` uses `[]` for nil: non-nil means non-empty.
- **`inv` is one list of triples.** Go keeps three parallel slices, always appended together. This
  is a G2.2 representation obligation. `ValidateOKM` keeps three lists, as the wire does, and the
  handler zips them, as Go's `k < len(...)` loop does.
- **The quorum sizes are functions of `nR`**: `quorumF`, `fastE`, `fastPathQuorum`, `slowQuorum`.
  Go keeps them as handler fields, constant after `configureQuorums`. Every threshold in the new
  handlers is written with them, not with N = 3 constants, so the new handlers are N-generic.
  `GrN` still bounds N at 3: G3 widens it.
- Statistics globals (`happy`, `slow`, `conflicted`, `weird`), `maxSeq` and the durable log are
  not modelled, as before.

**Lessons.**
- With a bag network, a replay cannot name messages by sender. The simulator delivers "the n-th
  oldest message of kind k to replica i", and the traces are recomputed from the simulator, so no
  message is written by hand. `enabledB` re-checks every step against `kahn.Enabled`, so the
  simulator is not trusted.
- `as` is a keyword in Lean, so it cannot name a pattern variable (`a :: as`).
- `replay_sound`'s argument must name `acts` (`(acts := ...)`), or `decide` sees a metavariable.

**Lead decision (2026-12-02):** the gryff-star Go workaround (12 copies of a `ValTag`/`[5]int32` between
memory locations routed through locals, `gooseCopy30`-`41`, goose's rule R4) is accepted: it is the fork's
existing workaround, behaviour-preserving (`go vet` clean, `go test ./src/gryff` passes), not a protocol change.


### 14.9 G1.2 (totality) as done so far (h147, 2026-12-02)

Design: `<scratch>/design.md` (per handler: the `dead`/`never` branches and the invariant that
excludes each; the fuel argument). Every file below is the part's own (`GryffStar/Proof/gryff/PureT/`),
builds, no `sorry`, no axiom. Copies added (copy-part root `Proof.gryff.PureT.StepCoord` for now):
`Pure/Run`, `PureL/Peel`, `PureT/Coord` (unchanged from `Gryff/`).

| file | what |
|---|---|
| `Basic` | `Gryff/`'s, importing only `Pure.Run` and `PureL.Peel` (not the agreement proof) |
| `Inv` | the new invariant: `SI` without `own`/`ownOK`, with `wr` (waiting recoveries have copies) and `pq` (unit P's `ProposeChan` conservation moved in, so H2b-R3's guard is refuted in the same pass); `CopyOK`/`LBok` structures (LBok: proposals, `cmds`, RecoverOKs `RepOk`, set I in the box); `MInvE` state-free for every EPaxos kind (no `PropC`/`ExecC`: every reply handler of the new model returns on a missing copy), new kinds validate/validateOK/waiting; `Mono` without the copy clauses but copies persist (`isSome`); `OutE` |
| `Frame`, `StepPart`, `StepCoord` | `Gryff/`'s with the new fields (`EqE` keeps `waitingRecoveries`; `SI.ofCoord` takes `nReqs` growth, an auto-param) |
| `EpBase` | `Good`, `setInst` (now `pl new ≤ pl old`), `setC`, `setWR`, `move` (committedHere's resubmission), PropQ's sum lemmas, raiseCrt/updConf/updCommitted |
| `EpLeader` | `GO` (Good + state-free outputs); `CW` (checkWaiting's frame: copies persist, no waiting flag set, the waiting list only shrinks), `wB`/`cwB`; `committedHere_ok`, `acceptAsLeader_ok`, `acceptNop_ok`, `commitAsLeader0_ok` |
| `EpWait` | `recoveryLB_ok`, `endWait70/74_ok`, `endWait_ok`, `pass_ok`, **`cwF_ok`** (`checkWaitingF f` is `.ok` when `|waitingRecoveries| + wcnt + 1 ≤ f`), **`checkWaiting_ok`** (`(L+1)^2+1` suffices, `sq_bound`), `commitAsLeader_ok` |
| `EpSteps` | `stepPrepare_ok`, `stepPreAccept_ok`, `stepAccept_ok`, `stepCommit_ok` (from any `Good` state) |
| `EpReplies` | `stepPreAcceptReply_ok` (EPaxos*'s fast rule), `stepAcceptReply_ok`; `Good.setLB`, `commit_modLB` |
| `EpRecovery` | `bcastIds_ok`, `zip_maps`, `invalidating_ok` (I is in the box: pure, from `invRange`), `instB_of_guard` (the trigger's range), `stepWaiting_ok` |

**Finding (fuel):** h144's `(L+1)^2+1` is sufficient; the tight bound is `L + w + 1` (w = waiting
entries ≤ L). The measure: a nested `checkWaiting()` (endWait l. 76) runs after its entry was
un-waited (`commitAsLeader0` clears `waiting`; nothing inside checkWaiting sets a flag), so with one
waiting entry fewer and the list no longer; a further pass runs after an entry was dropped.

**Left for G1.2** (each from any `Good` state, `Ok _ (GO st r)`, same patterns):
- `EpRecovery`: `stepRecover_ok` (guard → `instB_of_guard`; new bookkeeping's LBok: the copy's
  proposals, `[recoverOK]` whose acceptor is `rid32 r`; `bcastPrepare` via `bcastIds_ok`, split on its
  match: some → `OkO.of_eq`, none → `OkO.not_none`), `validateHere`/`stepValidate_ok` (reply's set I:
  `zip_maps` + `invalidating_ok`), `stepValidateOK_ok` (needs `addInv`/fold lemmas: proposals, cmds,
  replies unchanged, InvOk kept given `ZipOk`; then accept/nop/wait branches: `Good.setWR` for the
  appended entry, `bcastIds_ok`, `checkWaiting_ok`), `recoverFromQuorum_ok` (Q ⊆ prepareReplies:
  `RepOk` gives cmds and acceptor ids; sends to Q \ {id} by `sendPeer_L`), `stepPrepareReply_ok`.
- `EpExec` (handleExecuted: only inBox now; executeOverwrite; stepExec), `Propose` (startPhase1 with
  the new `modLB preAcceptsSent`; handlePropose's two guards: R2 from `SI.inst`, R3 from `SI.pq`;
  the copy's proposals are the +1 of `pq`), `Total` (as `Gryff/`'s, `hpq` from `SI.pq` instead of
  `pureP.runP_Q`), `Pure/Totality` (as `Gryff/`'s, without `Pure.Lin`); then the copy-part root
  becomes `Proof.gryff.Pure.Totality`. `Ghost` (nReqs/used frame, G2's consumer) not started.

**Lessons.**
- A structure instance continued on the next line must keep its fields at or right of the column
  of the `{` (else "unexpected identifier; expected '}'"); `joinrec.py` in the scratch dir joins them.
- `exact f rfl rfl ...` where the result type determines implicit records fails (the args elaborate
  first, `?c.cmds =?= c.cmds` is not first-order); state helper lemmas with the record shape in the
  conclusion (`commit_modLB`'s `{ c with lb := some lb2 }`) and use `refine f ?_ … <;> rfl`.
- `split` after a `let (s, c) := s.instOrDefault q i`: first rewrite with `iod_ok`'s equation; on a
  local variable `split` substitutes (no equation hypothesis).
- Nested `if`s inside a bookkeeping record (preAcceptReply's `lb`): `repeat' split` and close every
  leaf with one `first | …` block, rather than splitting by hand.
- Named holes `?G` must be distinct inside one proof.


(Continues h147's `/shared/tmp/zeldovich-proving-3/i76/h147/notes-14.md`, §14.9.)

### 14.9 (cont.) G1.2 done (h152, 2026-12-02)

`total_msg`/`total_free` hold over gryff-star's model (`GryffStar/Proof/gryff/Pure/Totality.lean`), from
`PureT/Total`'s `inv_reach` (the invariant in every reachable configuration). No `sorry`, no axiom; the
copy-part root is now `Proof.gryff.Pure.Totality` (`etc/copy-part.py`, `gryffstar_roots`).

| file | what |
|---|---|
| `PureT/EpRecovery2` | `Good.modLB'` (a write through `inst.lb`), `stepRecover_ok`, `validateHere_ok`, `stepValidate_ok`, `addInv_ok`/`fold_addInv` (`addInvalidating`'s fold keeps proposals, `cmds`, RecoverOKs, and I in the box), `Good.addWR`, `stepValidateOK_ok` |
| `PureT/EpRecovery3` | `sendQ_ok` (the Validates to Q's acceptors ≠ id), `recoverFromQuorum_ok`, `stepPrepareReply_ok` |
| `PureT/EpExec` | `Good.ofEq`, `handleExecuted_ok`, `stepExecuteOverwrite_ok`, `stepExec_ok` (all from any `Good` state, `GO`) |
| `PureT/Propose` | `Post.trans`, `Good.refl'`, `Good.setInstQ` (`setInst` with `PQ` given: the one place a copy gains proposals), `Good.modLB`, `preAccept_out`, `startPhase1_ok`, `propS` (the leader's state after `handlePropose`'s first lines), `propose_SI` (`propS` valid for the configuration with row `r` one longer), `propose_room` (the new copy's proposals: `pq`'s +1 with `nReqs + 1`), `stepClientRMW_ok` (H2b-R2 from `SI.inst`, H2b-R3 from `SI.pq`) |
| `PureT/Total` | `Gryff/`'s, without unit P's hypothesis (`hpq` is `SI.pq`); `stepReq_ne_disabled'` states a client request by its event's shape |
| `PureT/Ghost` | `stepR_ghost` (R-I-1: only client requests change `nReqs`, by one, and `used`, by the request's key; any state) over the new model: `ghost_pass` by induction on the pass's list, `ghost_cwF` on the fuel, `ghost_endWait` given its nested `checkWaiting`; handlers by inversion with a recursive leaf tactic (`gall`: a result, a tail call, or a call whose result the rest reads). A client request is `Ev.reqKey` (new, in `model`), not `Ev.clientReq` |
| `Pure/Totality` | `Gryff/`'s, without `Pure.Lin` (`Ev.clientReq` is `Pure/LinDefs`'s, which imports the agreement proof): `stepReq_ne_disabled` takes the event's shape (read/write/rmw with key `(cid, rid)`) |

**Departures (for G2):** `stepR_ghost` is stated with `Ev.reqKey : Ev → Option (w32 × w32)` (`some (cid, rid)`
for read/write/rmw) instead of `Ev.clientReq` (which carries the `RegInput`); `Proto2P/Model`'s port maps one to
the other. `stepReq_ne_disabled` no longer takes `e.clientReq = some (cid, rid, i)`; G2's
consumer (`Proto2/Laws`' `step_ok_req`) derives the disjunction from `clientReq` when `LinDefs` is ported.

**Lessons.**
- After `rintro ⟨s1, _ | lb⟩` on `recoveryLB`'s result, `simp only [] at hr1 hG1 ⊢` reduces
  `(s1, some lb).fst`; then `obtain ⟨rfl, c, hc, hlb⟩ := hr1 lb rfl`.
- A `fold` inside a handler: state the fold lemma with the handler's lambda verbatim, `obtain` its facts
  for the concrete start, then `generalize <fold term> = lb2 at f1 f2 f3 f4 ⊢` (works after `simp only []`).
- A `let s := if c then s.setInst .. else s` in a do-block becomes `{ id := (if ..).id, ... }` after
  zeta: leave it, let `?G : Good st r S` unify with it (`Good.addWR ?G5 ?hq`), then `split` inside the
  named case.
- `X.mono` on a lemma whose `r` appears only in the postcondition needs `(r := r)` (else "don't know how
  to synthesize implicit argument r"); same for `bcastIds_ok` when its id hypothesis is a `by` block.
- `(lemma ...).1` against an expected type does not propagate the expected type to the lemma's
  implicits (`f`, `c`, `lb` left unassigned): use a lemma whose conclusion is the conjunct
  (`Good.modLB`), and `(c := ?c) (lb := ?lb)` with named cases solved in order (`hc` assigns `?c`).
- `repeat' split` also splits a `match c.lb with` inside a record field: case on `c.lb` first
  (`rcases hcl : c.lb with _ | lb0`, then `simp only [..., hcl]`).
- A recursive leaf tactic (`syntax "gall"` + `macro_rules`, `set_option hygiene false in`) closes inversion
  leaves through sub-calls; but on `stepPreAcceptReply` (many nested ifs, tail calls into `commitAsLeader`) its
  bind alternative timed out (`whnf`, even at 1.6M heartbeats): there, split the `inBox` guard by `by_cases`
  first and use only non-recursive alternatives.
- `split` sometimes does not split a guard `if (!inBox ..) = true then dead else ..` left by `simp only [f]`;
  `by_cases` on the guard and `simp only [f, hbx, ...]` does.
- `swap` is Mathlib's: not available; order the `by_cases` branches instead.
- `List.filter_cons_of_pos` needs `(p := fun (x : T) => ...)` or it infers `bne x.f`.

**VM builds (h152):** 41 `lean-check` runs, `lake build` of each new module, two full `lake build GryffStar`
(5898, then 5900 jobs, green). Checks at each commit: `etc/copy-part.py --check --part GryffStar` (0 differ),
`etc/tier-check.py --check` (ok, 204 known).

### 14.10 G1.3a: the agreement invariant, design (h156, 2026-12-02; stopped at the gryff-star pause, #76 7358502839)

`PureA/Abstract.lean` on this branch is committed but was never built. The design note follows as written.

# G1.3a: gryff-star's agreement invariant (design, h156, 2026-12-02)

Branch `gryff-star-g1c/2026-12-02` (off g1b `d594105a64`). Plan §14.4's G1.3 row, first step: the ghost,
the invariant `CInv`, the case table, then the Lean statement (`GryffStar/Proof/gryff/PureA/`). Written
before any tactic. Notation: an instance `x = (q, i)`, its leader `L = rowOf q`, its ghost `g = G q i`;
`n = nR`, `f = quorumF`, `e = fastE`, `n - f = slowQuorum`, `n - e = fastPathQuorum`. The configurations
satisfy `f < n - f`, `e + 1 ≤ n - f`, `2e ≤ n - f` (n = 2: f = e = 0; n = 3: f = e = 1; and at G3's n = 4, 5
too: (1, 1), (2, 1)); `Cfg.lean`'s three lemmas state them, nothing else depends on `n ≤ 3`.

## 0. The answer in one paragraph

Agreement does **not** need Visibility (the §14.3 3.2 cycle is broken differently from M2's `FastGuard`):
every Nop proposal of the recovery (l. 56, 65 both disjuncts, 70, 74, 76's leader case, 80) is safe because
either `L` itself promised the recovery ballot before any fast commit (l. 56, 76), or **more than `e`
non-leaders are blocked**, a per-replica, stable, state-based fact (`FBlk`: not an equal pre-acceptor, and
can never become one: its copy left (ballot 0, NONE), or its conflict table holds an entry of another row
above `cre.deps` there, so any later pre-accept raises the deps). The blocked replicas come from:
Q \ R (l. 80, l. 65's Lemma 11 case), the covering set of a committed `y` found by validation (l. 65, 70:
a value-level origin, `Orig`, no agreement needed), the `R` of a Waiting `y` (l. 74), and `coord(y)`
(l. 65 Lemma 11). The non-Nop proposals of the recovery are `cre` itself (l. 64, 72: at e ≤ 1 / 2e ≤ n - f,
reaching l. 57 means Q accepted nothing below β, and only `cre` can be fast-chosen) or copies (l. 54, 55,
76), all Paxos. The cross-instance facts behind `FBlk` are Inv. 8 (`preCover`) and Inv. 6 (`regCovers`),
both per replica, proved without agreement. So `CInv` is one induction, with no time-ordered cycle.

## 1. The ghost `Gh` (per instance, `Abstract.lean`, generic in the value type `V`)

| field | meaning | old | rule in `ghNext` (the step's witness, §4) |
|---|---|---|---|
| `acc a b v` | `a` accepted `(b, v)` | kept | `a`'s copy after the step ACCEPTED at `vbal = b` with value `v` |
| `prop b v` | an Accept `(b, v)` was issued | kept | an Accept for `x` at `b` with `v` in flight after the step |
| `cre v` | `L` created `x` with `v = (cmds, initSeq, initDeps, initBase)` | kept | `L`'s copy after the step has `initCmds = some cs`, `v` its init* |
| `pre a v` | `a` pre-accepted `x` reporting `v` (`L`: its creation, `pre L = cre`) | replaces `eq` | `a`'s copy after the step is PREACCEPTED(_EQ) with value `v` |
| `fast v` | `L` committed `v` on the fast path | kept | the step is a PreAcceptReply for `x` at `L` and `L`'s copy turned committed |
| `val a b` | `a` validated `x` at `b` | new | a ValidateOK of `a` at `b` in flight after the step, or `a` counted in its coordinator's `validateOKs` at `b` |
| `recAcc b v` | the recovery at `b` proposed `v` from the Validate phase (l. 64, 72) | new | a new Accept at `b` with `v`, issued by `a` whose bookkeeping at `b` was validating/waiting with value `v` before the step |
| `wsent k` | a Waiting(`x`, `k`) was sent | new | a Waiting for `x` with `k` in flight after the step |
| ~~`rst b`~~ | phase-1 restart | dropped (no restart in EPaxos*) | |

Derived: `eq a := a ≠ L ∧ ∃ v, cre v ∧ pre a v` (an equal pre-acceptor: its report is the initial value).

Abstract state per instance besides `g`: `bal a` (a's copy's ballot, as before) and the new **`shut a`**
(`shutOf`, Concrete): `a` can never newly pre-accept `x` equal: its copy exists and is not (ballot 0 ∧ NONE),
or `cre v` and `a`'s conflict table has, in a row `r ≠ L`, an entry `> v.deps[r]`.

## 2. The abstract layer (`Abstract.lean`), N-generic (`qc P` = `qcard nR P`, classical)

- `Blk a b' w` (old): `bal a > b'`, `¬ acc a b' w`.
- `SlowNoChoice b' w := (∃ u ≠ w, prop b' u) ∨ f < qc (Blk · b' w)` (old: two blocked).
- `FBlk a := ¬ eq a ∧ shut a`; `ManyBlk := e < qc (fun a => a ≠ L ∧ FBlk a)`.
- `FastNoChoice w := (∃ v, cre v ∧ w ≠ v) ∨ (bal L > 0 ∧ ∀ v, ¬ fast v) ∨ (∃ u, prop 0 u) ∨ ManyBlk`
  (old's 4th disjunct, "every non-leader blocked", is `ManyBlk` at n - 1 > e).
- `SafeAt b v`, `SafeAll b` (old, over the new `NoChoice`s). `Chosen v := fast v ∨ ∃ b, n - f ≤ qc (acc · b v)`.
- `AInv`: `prop_uniq`, `acc_prop`, `prop_nonneg`, `prop_safe`, `cre_uniq`, `pre_uniq` (pre-accept once),
  `pre_L` (`pre L v ↔ cre v`), `fast_cre`, `fast_eq` (`n - e ≤ qc (· = L ∨ eq ·)`), `fast_noprop`.
- `Evolve` (old, plus): `shut_mono`, `eq_new` (a new `eq a` needs `¬ shut a` before), `fast_new` (`bal L ≤ 0`
  before); `rst` clauses gone.
- `chosen_unique` (proved): slow × slow by `qc_inter` (`(n - f) + (f + 1) > n`), fast × slow by `SafeAt`'s
  fast part: `ManyBlk` against `fast_eq` (`(n - e) + (e + 1) > n`), disjuncts 1-3 as before.

## 3. The invariant `CInv c G` (`Concrete.lean`): three groups

Vocabulary (Concrete): `rowOf`, `cpOf`, `balOf`, `shutOf`, `Val`, `valA` (copy, replies, Accept, Commit,
Validate), `Own b R` (`b = 16k + R`, `k ≥ 1`), `DepsLe d d'` (rows `< n`, signed), `inD d y` (`inDeps`).
`Orig g w := e + 1 ≤ qc (fun a => ∃ v, pre a v ∧ DepsLe v.deps w.deps)` (Props. 17-18 in counting form: the
value's coverers). `R(Q)` = `Q.filter` of l. 57 (`rFilt`). Every group is a structure; `CInv := P ∧ F ∧ W`.

### Group (i) Paxos: `CInvP`
| name | statement |
|---|---|
| P-ids | `(c.st a).id = rid32 a` |
| P-ainv | `AInv (G q i) (balOf c q i) (shutOf c G q i) (rowOf q)` |
| P-copy (`CopyP`) | ballot `≥ 0`, `= 0 ∨ Own`; `vbal ≤ ballot`; status in range; NONE/PRE ⇒ no votes; ACCEPTED ⇒ `acc a vbal valA`, votes `≤ vbal`; committed ⇒ `Chosen valA`; PRE ⇒ `vbal = 0`; `0 < vbal` ⇒ ACCEPTED or committed (A-rok 5's source); `L`'s ballot-0 PREACCEPTED copy ⇒ no `prop 0`, no `fast`; an own recovery bookkeeping with a flag at its ballot ⇒ no `prop` there |
| P-noCopy | no copy ⇒ no `acc`, no `pre` |
| P-fastL | `fast v` ⇒ `L`'s copy committed |
| P-ownMono | `prop b v`, `Own b R` ⇒ `bal R ≥ b` |
| P-accLb (A-lb ACCEPTED) | an owner's bookkeeping ACCEPTED at `β`, copy ACCEPTED at `β`: `acc owner β lbVal`, `prop β lbVal`, and the AcceptOKs (counted + in flight) inject into distinct acceptors `≠ owner` with `acc · β lbVal` |
| P-recLb (A-lb, A-rok) | a recovery bookkeeping of `R` at `β` (flag set): every reply `RepOk` at `β` (below), no `prop β`; past l. 57 (`validating ∨ waiting`): `qSize = n - f ≤ |replies|`, every reply of Q below ACCEPTED, `L ∉ Q` |
| P-msg | Accept: `prop`, `acc sender`, sender owns `b` and `≠ d`; AcceptReply OK: accounted (P-accLb); Commit: `Chosen`; Prepare: sender owns `β`, `bal sender ≥ β`; PrepareReply: `RepOk`, committed ⇒ `Chosen` |
| P-struct | `crtOwn`, `copyBelow`, `msgBelow`, `crtLen`, `leaderHas`, `leaderCopy`, `fresh` (old A1a) |

`RepOk g bal shut L β Y m` (a RecoverOK of `Y` at `β`, stable): `bal Y ≥ β`; ACCEPTED ⇒ `acc Y vbal valA`;
committed ⇒ `Chosen valA`; every vote of `Y` below `β` is `≤ vbal` and needs status `≥ ACCEPTED`;
PRE ⇒ `pre Y valA`; `rFilt m` ⇒ `cre valA`; status `< ACCEPTED ∧ ¬ rFilt m ∧ Y ≠ L` ⇒ `FBlk Y`;
`Y = L ∧` status `< ACCEPTED` ⇒ `∀ v, ¬ fast v`.

### Group (ii) fast path and Validate: `CInvF`
| name | statement |
|---|---|
| F-cre | `cre v` ⇒ `v.cmds ≠ []`, `cmdsOk` |
| F-pre (A-deps) | `pre a v` ⇒ `∃ c, cre c ∧ v.cmds = c.cmds ∧ DepsLe c.deps v.deps` |
| F-copy | PRE ⇒ `pre a valA`; `initCmds = some cs` ⇒ `cre (cs, init*)` (Inv. 6 `initUnique`) |
| F-paLb (A-lb PA) | `L`'s bookkeeping at ballot 0, PREACCEPTED: the PreAcceptReplies (counted `preAcceptOKs` + OK ones in flight to `L`) inject into distinct `pre`-ers `≠ L` with their reports; `allEqual` ⇒ the counted are `eq`; `lb.cmds = cre.cmds`, `DepsLe` of every counted report and of `cre` into `lb.deps` |
| F-origin (Props. 17-18) | `prop b w ∨ fast w` ⇒ `w.cmds = [] ∨ (∃ c, cre c ∧ w.cmds = c.cmds) ∧ Orig g w` |
| F-recAcc | `recAcc b v` ⇒ `prop b v ∧ cre v ∧ n - f - e ≤ qc eq` |
| F-val | `val a b` ⇒ `a`'s copy has `initCmds ≠ none` (so `cre`), its conflict table registers `x` |
| F-recLbF | past l. 57: `rmax = |R(Q)| ≥ 1`, `qSize - e ≤ rmax`, `lbVal = cre`, `R(Q)`'s acceptors `eq`; `validateOKs` true only for Q's acceptors, each with `val · β` |
| F-msg | PreAccept: ballot 0, from `L`, to `d ≠ L`, `cre valA`, at most one per `d`; PreAcceptReply: ballot 0, OK (accounted in F-paLb); Validate(`β`, `v`) to `d`: `cre v`, `d` in the sender's Q at `β`, no `prop β`, `d`'s votes all `≥ β`, `d`'s copy at ballot `β` below ACCEPTED or committed; ValidateOK: `val Y β`, its I sound (W-inv) |
| F-preCover (Inv. 8) | `x ≠ y`, `pre_x a vx`, `pre_y a vy` ⇒ `inD vx.deps y ∨ inD vy.deps x` |
| F-regCovers (Inv. 6) | `pre_x a v` or `val_x a b` ⇒ `a`'s conflict table, row `x.q`, `≥ x.i` |

### Group (iii) wait and Nop: `CInvW`
| name | statement |
|---|---|
| W-inv (Lemma 9's output) | every entry `(yq, yi, st)` of a past-l. 57 bookkeeping's `inv` and of a ValidateOK's I: `y ≠ x`, `¬ inD lbVal.deps y` (`y ∉ D`), `∃ cy, cre_y cy ∧ ¬ inD cy.deps x`; `st ≥ COMMITTED` ⇒ `∃ w, Chosen (G y) w ∧ w.cmds ≠ [] ∧ ¬ inD w.deps x` |
| W-wait (A-waitK) | `waiting` ⇒ `(q, i)` in the owner's `waitingRecoveries`, `wsent rmax` |
| W-wsent | `wsent k` ⇒ `1 ≤ k ∧ k ≤ qc eq` |
| W-waitK | a copy's `waitingK > 0` ⇒ `wsent waitingK`; a Waiting(`k`) in flight ⇒ `wsent k` |

Derived lemma (W, the heart): **`crossBlk`**: `x ≠ y`, `¬ inD cre_x.deps y`, `pre_y a vy`, `¬ inD vy.deps x`
⇒ `a ≠ L_x ∧ FBlk_x a`. Proof: if `pre_x a vx`, `preCover` gives `inD vx.deps y`, so `vx ≠ cre_x` (so
`a ≠ L_x` by `pre_L`, `¬ eq a` by `pre_uniq`), `shut` by the copy's status; otherwise `a ≠ L_x` (`L_x` has
`pre_x L_x cre_x`), `¬ eq a`, and `regCovers` puts `y` in `a`'s table at row `y.q`; `y.q ≠ x.q`, since
same-row instances are both created at `L` and `preCover` at `L` (no row skipped at the leader) with
`F-pre`'s `DepsLe` contradicts; so the table's entry `≥ y.i > cre_x.deps[y.q]` makes `shut`.

## 4. The step and the final statement (`Inv.lean`)

`ghNext c a e c1 G` (§1's rules: `G`'s facts, or'ed with what `c1` shows of the step). Statements, each a
`def … : Prop` (no `sorry`):
- `StepP := ∀ c G a e c1 x, CInv c G → GStep c a e c1 x → CInvP c1 (ghNext …) ∧ ∀ q i, Evolve …`
- `StepF`, `StepW` (the same with `CInvF`, `CInvW`);
- proved: `inv_init : CInv (Cfg.init gNet) (fun _ _ => Gh.empty)`, `inv_reach_of (hP hF hW) : GRun init l c →
  ∃ G, CInv c G`, `inv_run_of`, and `agree_run_of (hP hF hW)`: `agree_run`'s statement (G1.6 takes it).

## 5. The atoms (gryff's steps decomposed, as §11.3)

| atom | where |
|---|---|
| **quiet** | the register (`StepGryff`), `exec`, `executed`, `executeOverwrite`, `forceWrite`, a reply/message whose guard fails, `recoveryLB`'s flag clear |
| **create** | `startPhase1` (`handlePropose`): `cre`, `pre L`, `L`'s table, PreAccepts, `L`'s PA bookkeeping |
| **preAcc** | `stepPreAccept` (default copy + `raiseCrt` if the guard fails, else `pre a`, table, PreAcceptReply) |
| **paCount** | `stepPreAcceptReply` below its thresholds |
| **fast** | `stepPreAcceptReply` l. 23 → `commitAsLeader` |
| **acc** | `stepAccept` (OK or FALSE), `acceptAsLeader` (slow path l. 25, l. 55, 64, 72, 76), `acceptNop` (l. 56, 65, 70, 74, 76, 80) |
| **accCount** | `stepAcceptReply` below its threshold |
| **commit** | `stepCommit`, `commitAsLeader0` (`stepAcceptReply`, l. 54, 76), `committedHere` |
| **recover** | `stepRecover`: new bookkeeping at `β`, own reply, Prepares |
| **promise** | `stepPrepare`: `bal := β`, RecoverOK |
| **repCount** | `stepPrepareReply`: reply stored (Q's or beyond) |
| **decide** | `recoverFromQuorum`: l. 54, 55, 56, 80 (into acc/commit) or l. 58-60 (validate, own ValidateOK) |
| **validate** | `validateHere` (`stepValidate`, the coordinator's own): I, cmds unless committed, init*, table, ValidateOK |
| **valCount** | `stepValidateOK`: I folded, then l. 64 (acc), l. 65 (acc Nop), or **wait** |
| **wait** | `stepValidateOK` l. 67-68: `waiting`, own `waitingK`, Waitings, `waitingRecoveries` |
| **waitingK** | `stepWaiting` |
| **endWait** | `checkWaiting`'s passes: l. 76 (commit / acc / acc Nop), 70 (acc Nop), 72 (acc), 74 (acc Nop); none |
| **net** | every message step consumes one message (bag: `erase`) |

## 6. The case table (conjunct × atom; "frame" = the atom does not touch the conjunct's support)

Ordering inside a step: the ghost is `ghNext` of the whole step, so every intermediate atom is argued
against the pre-state's facts plus what earlier atoms of the step established (as M2's `JSt`/`KeepProv`:
`checkWaiting` runs `endWait` for other instances after the step's first block).

| conjunct | atoms that touch it | why preserved |
|---|---|---|
| P-ids | none | frame (no step writes `id`) |
| `prop_uniq` (A-one) | acc | `acceptAsLeader` at `β` runs once per bookkeeping: it clears the flags and sets ACCEPTED; every caller needs a flag (recovery) or PREACCEPTED (slow path); P-recLb's "no `prop β`" before; ballot 0 only `L` (one PA bookkeeping) |
| `acc_prop` | acc | `stepAccept` copies an Accept (P-msg `prop`); `acceptAsLeader` broadcasts its Accept in the same atom (`n ≥ 2`: one peer) |
| `prop_nonneg` | acc | ballots `≥ 0` (P-copy) |
| `prop_safe` (A3) | acc (new prop); every atom for stability | new prop at `β`: l. 25 (`β = 0`: nothing below); l. 55: Paxos at `bmax` (old `decide_acc`, Q-block above `bmax`: RepOk "votes below β ≤ vbal"); l. 64/72 (`cre`): Q-block for every `b < β` (l. 57 reached ⇒ Q below ACCEPTED ⇒ no vote below `β`, `f < n - f`) and `FastNoChoice w` for `w ≠ cre` by disjunct 1; l. 76 ACCEPTED copy `u` at `b'`: Q-block, fast by `prop 0 u` (`b' = 0`) or `SafeAt b' u`; Nops: `SafeAll β`: Q-block + fast `cre` excluded by: l. 56/76-leader: RepOk's `L` clause (disjunct 2); l. 80: Q \ R `FBlk` (RepOk), `|Q \ R| > e`; l. 65 committed / 70: W-inv's `Chosen (G y) w` ⇒ `Orig` (F-origin, via `acc_prop`) ⇒ `e + 1` coverers, `crossBlk` each; l. 65 Lemma 11: Q \ R (`= e`) plus `coord(y) ∉ Q` (`crossBlk` with `pre_y L_y cre_y`); l. 74: `wsent k` (W-waitK) ⇒ `k ≥ 1` eq-coverers of `y` plus `L_y` (`k + 1 > e`), `crossBlk`; stability: `Evolve` |
| `cre_uniq`, `pre_L` | create | `startPhase1` at `L` writes a fresh slot (`ownRowFresh` from P-struct `leaderHas`/`copyBelow`); `L`'s init* never rewritten (no Validate reaches `L`: `L ∈ Q` ⇒ l. 56) |
| `pre_uniq` | preAcc | `stepPreAccept` needs status NONE; PRE copies never return to NONE |
| `fast_cre`, `fast_eq`, `fast_noprop` | fast | the committed value is `(lb.cmds, init*)` = `cre` (F-paLb); `allEqual ∧ preAcceptOKs ≥ n - e - 1` ⇒ `n - e - 1` distinct `eq` (F-paLb injection) plus `L`; PA phase ⇒ no `prop 0` (P-copy's `L` ballot-0 clause) |
| `Evolve` (stability) | every atom | ballots only rise (`stepPrepare`, `stepAccept` `≥`, `acceptAsLeader`/`commitAsLeader0` at `lb.ballot ≥ c.ballot` by `recoveryLB`/the guards); `shut` only grows (status never back to NONE, ballots rise, tables only grow, `cre` unique); new `acc` at `≥ bal`; new `eq` only from (ballot 0, NONE) with no table entry above `cre.deps` (else `updateAttributes` raises and the reply is not equal); new `fast` only at ballot 0 |
| P-copy: shape, `vbalLe`, `stOk` | preAcc, acc, commit, promise, validate, recover, create | each write sets `vbal := ballot` or leaves both; `stepCommit` leaves them (departure 3), a new copy `vbal 0`; `validateHere` keeps status |
| P-copy: votes | acc, commit | `acceptAsLeader`/`stepAccept` log `acc` (ghNext); a commit leaves `vbal`; `stepAccept` refuses a committed copy |
| P-copy: committed ⇒ Chosen | commit | `stepCommit`: P-msg Commit; fast: `fast` (ghNext); `stepAcceptReply`: P-accLb injection, `acceptOKs + 1 ≥ n - f` acceptors at `β` with `lbVal`; l. 54/76: RepOk committed ⇒ `Chosen` |
| P-copy: `0 < vbal ⇒ ≥ ACCEPTED`, PRE ⇒ `vbal = 0` | preAcc, acc, commit | `vbal` set to a recovery ballot only with ACCEPTED/COMMITTED; preAcc sets `vbal = 0` |
| P-copy: `L` ballot-0, own-fresh | create, paCount, fast, acc, recover | create: fresh; PA phase has no Accept; `stepRecover` moves to a new ballot with no prop (ownMono + `prop_uniq` per ballot) |
| P-noCopy, P-fastL | create, preAcc, commit (fast) | a copy is created before any `pre`/`acc` of it; fast commits `L`'s copy |
| P-ownMono | promise (other replicas), acc | the owner's own ballot is `β` when proposing; ballots rise |
| P-accLb | acc, accCount, commit | `acceptOKs := 0` with the Accepts; an OK reply means an `acc` at `β` (`stepAccept` replies TRUE only after accepting; one Accept per acceptor per `β`, consumed once: injection); counted on consumption |
| P-recLb | recover, promise, repCount, decide, validate, valCount, wait, endWait | `stepRecover`'s own reply is a `RepOk` of the then copy (`selfReply`, head); replies dedup'd by acceptor; flags cleared by every proposal; l. 57 reached ⇒ Q below ACCEPTED (if `bmax > 0` A-rok 5 puts U at ≥ ACCEPTED: l. 54/55; if `bmax = 0`, U = Q) and `L ∉ Q` (l. 56) |
| RepOk (stable) | promise (new), every atom (stability) | at `stepPrepare`, the reply is the copy; later: ballots rise, votes only at `≥ bal ≥ β`, `pre` once and only at ballot 0, `shut` grows |
| P-msg | net, every send | Accept: `acceptAsLeader` logs `acc owner` first; Commit: the committer's copy is `Chosen`; Prepare: `stepRecover` at `β`; consumed messages leave only facts that are stable |
| P-struct | create, preAcc, promise, accept, commit, waitingK (default copies, `raiseCrt`) | old A1a, with `crtInstance` the next free slot |
| F-cre | create | the batch is non-empty (`cmds.head?`), `cmdsOk` from the proposals |
| F-pre | preAcc, create | report = `updateAttributes` from the message's deps (= `cre.deps`): only raises (`DepsLe`), cmds = message's |
| F-copy (PRE ⇒ pre; init ⇒ cre) | preAcc, create, validate | `validateHere` writes `cre`'s payload/attrs (F-msg Validate `cre v`) and on a PRE copy the same cmds (= `cre.cmds`); **departure 3**: on a committed copy it writes init* only, `valA` unchanged |
| F-paLb | create, paCount, fast, acc (slow path), net | `preAcceptsSent := |outs|`; a reply is consumed when counted (injection moves `Pf → Pc`); `mergeAttributes` only raises, skips `L`'s row (where every report equals `cre`: F-pre and `updateAttributes`' skip of the instance's row at a non-leader) |
| F-origin | acc, commit (fast) | slow path: `L` + `n - f - 1` counted (F-paLb), `n - f ≥ e + 1`; fast: `L` + `n - e - 1` `eq`; l. 64/72: `cre` with `R ∪ {L}`, `|R| + 1 ≥ n - f - e + 1 ≥ e + 1` (`2e ≤ n - f`); copies (l. 55, 76): induction on `prop`; l. 54 commits: `Chosen` ⇒ `fast` or `acc` ⇒ `prop`; Nops: `w.cmds = []` |
| F-recAcc | acc (l. 64, 72) | `lbVal = cre`, `R(Q)` eq (F-recLbF), `|R| ≥ n - f - e` |
| F-val, F-regCovers | validate, preAcc, create | `validateHere`/`stepPreAccept`/`startPhase1` call `updateConflicts` with a non-empty payload in the same atom; tables only grow |
| F-recLbF | decide (l. 58), valCount, wait | `rmax := |R|`, `lbVal := head R` = `cre` (RepOk `rFilt ⇒ cre`); a ValidateOK is counted only from Q (`inQuorum`), dedup'd |
| F-msg PreAccept/Reply | create, preAcc, net | one PreAccept per peer; reply only on success, OK, ballot 0 |
| F-msg Validate | decide, validate, net, acc | sent only to Q at `β` with `cre`; no `prop β` until every ValidateOK of Q is counted (each member answers its one Validate: when the phase ends no Validate at `β` is in flight); `d ∈ Q` voted nothing below `β` (Q below ACCEPTED) and votes at `β` need `prop β` |
| F-msg ValidateOK | validate, net | `val` (ghNext) and W-inv at `validateHere` |
| F-preCover (Inv. 8) | preAcc, create | the earlier instance is registered (F-regCovers) and `updateAttributes` raises every row but the instance's own at a non-leader; same row at a non-leader: `L` created both (F-pre's `DepsLe` from `cre`), and `L` skips no row |
| W-inv | validate (computes I), valCount (fold: `addInv` keeps the higher status), net | `invalidating` skips `x`, scans from `D[q] + 1` (`y ∉ D`); a committed `y` reported: `Chosen (G y)` (P-copy), non-empty, `¬ inD` deps; else `initCmds = some _` ⇒ `cre_y` (F-copy) with `¬ inD initDeps x`; stable (ghost facts only) |
| W-wait, W-wsent, W-waitK | wait, waitingK, endWait, net | `wait` sends Waiting(`rmax`) with `rmax ≥ 1` R-members `eq`; `waitingK` only takes larger `k` of a Waiting; `checkWaiting` drops entries only (PureT `CW`) |
| `crossBlk` (lemma) | — | §3 (from F-preCover, F-regCovers, F-pre, `pre_L`, `pre_uniq`, P-copy status) |

## 7. Open questions and findings

1. **No conjunct found false of the model** in this pass (argued against `StepEpaxos`/`StepRecovery` line by
   line). Two near-misses, both handled by the statement: (a) l. 76 may accept a late replier's ACCEPTED
   value `u ≠ cre` (a ballot-0 slow-path union), so `recAcc` is restricted to l. 64/72 (the bookkeeping's
   own value), not "every Accept after validation"; (b) `validateHere` on an ACCEPTED copy would change its
   `valA`; F-msg's Validate clause shows it never meets one at `β` (departure 3's committed copy is fine).
2. **The l. 74 threshold does not matter to agreement here**: any `waitingK > 0` gives `k + 1 ≥ 2 > e`
   blocked replicas at `e ≤ 1` (generally `2e ≤ n - f`), consistent with §13.6 ("l. 74's threshold does not
   matter to safety"). Lemma 12's `k > n - f - e` is not used.
3. **Visibility is not needed for agreement** (§14.3 3.2's cycle): `Orig` (value-level) plus per-replica
   Inv. 8 suffice. G1.4 (interference) may then use agreement freely. Worth confirming by the helper of (iii).
4. `ghNext`'s rules read the post-state; they rely on "no instance is accepted and then committed (or
   pre-accepted then accepted) within one step" (argued in §1's rules: `acceptAsLeader` ends its caller's
   work on that instance, `commitAsLeader0` is reached only from ACCEPTED/fast/committed replies). If a
   helper finds a counterexample, the rule is the one def to change.
5. `AcceptReplyM` and `PreAcceptReplyM` carry no sender: the counting invariants are injections into the
   ghost (`pre`/`acc` senders), with one reply per (sender, `x`, `β`) from "one Accept per peer per `β`" and
   "pre-accept once"; the bag network's `erase` removes one copy (§14.3 3.4).
6. The old `prepMult` (a Prepare or OK reply per peer at most once) is not needed: `stepPrepareReply`
   dedups by `acceptorId` (RecoverOKs carry their sender).

### 14.11 G2.1: the wire codecs, notes (h157; stopped at the pause, nothing committed)

# h157 (G2.1 wire codecs): stopped at setup by the lead (gryff-star paused, #76 7358502839)

No Lean written, nothing committed. Findings for whoever resumes:
- copy-part roots `Proof.gryff.N.Marshal`, `Proof.gryff.N.WireLaws` bring in only the wire layer: N/{Generic,Marshal,SliceMarshal,WireDefs,WireInj,WireLaws}, Replica/Base, Wire/Enc, Wire/Specs, Wire/Proof/{Client,Epaxos,Genericsmr,Gryff1,Gryff2,Lemmas,Slices,SlicesM,State,Varint,VarintWp} (diff: copy-part-roots.diff here).
- Own files needed: Wire/Enc (PrepareReply.goVal gets 14 fields; new Validate/ValidateOK/Waiting), Wire/Proof/Lemmas (u1_enc_norm/u1_dec_norm lists), Slices/SlicesM (PrepareReply), N/WireDefs (+WireInj/WireLaws). Wire/Specs can stay a copy; new specs in a new file.
- Validate's Marshal/Unmarshal are gryff's TryPreAccept's byte for byte (same struct layout): its proofs are TryPreAccept's renamed.
- Waiting: 12-byte fixed type, Unmarshal on the plain io.Reader (as epaxosproto.AcceptReply): u1_marshal_auto/u1_unmarshal_auto should do it.
- PrepareReply: InitSeq + InitDeps written/read by a `for k := 0; k < 5; k++` loop (not unrolled), then InitBase: needs a wp_for invariant (suggest ∃ j ≤ 5, k ↦ W64 j ∗ buffer/array = g j, case-split j ∈ 0..4 so each body is concrete for the u1 tactics).
- ValidateOK: helpers marshalInt32s/unmarshalInt32s (varint length, loop, append; negative length is an error). Unmarshal still needs nextOk (∃ wf m, comparable) for wp_ReadVarint's `vok` on each of the three varints (comparable_append_eq after equal-length element bytes).
- RPC codes change (gryff-star registers 12 handler RPCs, no PreAcceptOK/TryPreAccept*/OKReply): prepare 8, prepareReply 9, preAccept 10, preAcceptReply 11, accept 12, acceptReply 13, commit 14, commitShort 15, validate 16, validateOK 17, waiting 18, executed 19, read1 20, read2 21, write1 22, write2 23, read1Reply 24, read2Reply 25, write1Reply 26, write2Reply 27. N/WireDefs' msgCode/kindCode must follow.

h157's copy-part roots (reverted: the copied `Wire/Enc` does not compile, because PrepareReply has 14 fields where gryff's has 11):

```diff
diff --git a/etc/copy-part.py b/etc/copy-part.py
index c737356e79..e2f45aad01 100755
--- a/etc/copy-part.py
+++ b/etc/copy-part.py
@@ -409,7 +409,7 @@ def gryffstar_roots(part):
         ["Proof.gryff.Model.Step", "Proof.gryff.Model.Codec",
          # (G1.2) totality over the new model: the part's own `PureT/*` and `Pure/Totality`, and the
          # copies they reach (`Pure.Run`, `PureL.Peel`, `PureT.Coord`)
-         "Proof.gryff.Pure.Totality"]
+         "Proof.gryff.Pure.Totality", "Proof.gryff.N.Marshal", "Proof.gryff.N.WireLaws"]
 
 
 def gryffstar_gen_init_paths():
```

### 14.12 G2.2: the heap representation, notes (h158; stopped at the pause)

# h158 (G2.2), paused at the start (gryff-star stopped, #76 7358502839)
Branch gryff-star-g2b/2026-12-02, head 4105070ea7: only the copy-part root Proof.gryff.Replica.ExecDefs
(copies Replica/{Base,ExecDefs}); `lake build GryffStar` green on the VM (5914 jobs).
Design, not yet written in Lean:
- The old Replica2/State cannot be ported whole: its imports (Proto2, Wire, N, PureLc) are not in GryffStar.
  Plan: the part's own Replica2/State holds only the heap representation (projections, cmdsRep, proposalsRep,
  lbRep, copyRep, confRep, epaxosRest, epaxosOwn). msgAt, the network side and the lock invariant come
  with G2.5/G2.6, once the wire and Proto2 are in the part.
- nil vs empty: copyRep gets `status ≠ NONE → Cmds ≠ nil` (isNop only reads committed copies).
  initCmds: `none ↔ slice nil`, and `some cs` means a non-nil cmdsRep. lbRep gets
  `(status ≠ NONE ∨ validating ∨ waiting) → cmds ≠ nil`. A prepareReply gets `status ≠ NONE → Command ≠ nil`.
  The wire's decode must give a non-nil Command (G2.1/G2.5 obligation).
- inv: three ↦* slices, each with ownSliceCap (they are appended). The proofs are persistent (↦□);
  prepareReplies and waitingRecoveries are ↦* with ownSliceCap, and the elements they point to are ↦□.
