---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a recovery's TryPreAccept sends the recovering replica's own copy instead of the value it recovers, crashing receivers or committing an unchecked value

When a recovery tries to pre-accept its candidate and the recovering replica's own copy of the
instance conflicts, it keeps its own copy and sends that copy's command and attributes in the
TryPreAccept, not the candidate's. If its copy has no command (it learned of the instance only
through a Prepare), the receivers panic with `index out of range [0] with length 0`. Otherwise, once
enough replicas answer OK, the recovery accepts and commits the candidate, a value the answering
replicas never checked for conflicts: two interfering RMWs can commit with neither depending on the
other, and replicas apply them in different orders.

**Expected:** the TryPreAccept should carry the value the recovery will accept if it succeeds (the
candidate), as in the EPaxos tech report's recovery (step 6: "R sends TentativePreAccept(Q.i, γ, deps,
seq)" for the tuple it found pre-accepted; step 7(a) accepts that tuple).

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default), once the crashes
before it are fixed (`gryff-epaxos-trypreaccept-crash`, `-wrong-buffer`, `-base-refusal`). The same
line is in Gryff's own EPaxos package (`src/epaxos/epaxos.go:1726`). Found at `faea8bf` (`master`).

**Reproduction:** `TestGStaleAttributesSeed` in [`issues/gryff-epaxos-trypreaccept-stale-attributes/staleattrs_test.go`](gryff-epaxos-trypreaccept-stale-attributes/staleattrs_test.go) (`RUN=TestGStaleAttributesSeed` in place of `TestGSeed` below), the explorer's schedule N = 5, seed 5 (`TestGSeed` in
[`issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`](gryff-epaxos-trypreaccept-crash/recovery_test.go)),
against matthelb/gryff@faea8bf with the crash fixes F1, F2, F3 and the base-refusal fixes F7, F9
(`fixes.py`), go1.26.0 linux/amd64:

```
$ FIXES=F1,F2,F3,F7,F9 GRYFF_N=5 GRYFF_SEED=5 RUN=TestGSeed issues/gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT
--- FAIL: TestGSeed (0.01s)
    zz_recovery_test.go:375: replica 0 panicked in Loop(TryPreAccept 2->0 (1.0)): runtime error: index out of range [0] with length 0 (at gryff. epaxosrmwhandler.go:1974)
```

`TestGExplore` with those fixes: 36 of 1000 runs at N = 4 and 82 at N = 5 end in this panic. The
dependency violation (the second outcome) is shown on our fork, which carries the fixes of upstream's
other recovery bugs: with every fix but this one (F10), 10 of 5000 runs at N = 5 commit two
interfering CASes neither of which depends on the other (`FIXES=F1,F2,F3,F4,F5,F6,F7,F9,F11
GRYFF_N=5 GRYFF_SEED=831 RUN=TestGSeed run.sh fixed`). On upstream the explorer's agreement and
dependency failures cannot be attributed to this line alone: upstream fails them in 16-40% of runs
with TryPreAccept disabled altogether (`notes/epaxos-optimized-quorum-plan.md`, §3).

**Cause:** [`handlePrepareReply`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1914-L1933)
copies the candidate `ir` into `inst` only when the local conflict check passes, then sends
`inst.Cmds, inst.Seq, inst.Deps, inst.Base`; `handleTryPreAcceptReply` accepts `ir`'s value.

## Proof

no: dead at N = 3. Restoring the optimized fast quorum needs it fixed (F10: send `ir`'s command,
attributes and base).

## Fix

`e.bcastTryPreAccept(preply.Replica, preply.Instance, inst.ballot, ir.cmds, ir.seq, ir.deps, ir.base)`
(F10 of `gryff-epaxos-trypreaccept-crash/fixes.py`).

## Notes

Found 2026-12-02 by helper h74 of track i76 (`notes/gryff-general-plan.md`, step 0), tracing seed 831,
as a nonissue; reproduced on upstream with the earlier crash fixes and moved here 2026-12-02 by helper
h91.
