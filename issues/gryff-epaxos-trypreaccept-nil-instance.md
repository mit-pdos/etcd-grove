---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a replica that has never seen an RMW crashes on that RMW's TryPreAccept

With four or five replicas, a replica that receives a recovery's TryPreAccept for an RMW instance it
holds no copy of panics with a nil pointer dereference, whether it refuses or accepts it. In the
thrifty configuration (Gryff's NSDI'20 experiments, `server_thrifty: true`) this is common: the
replicas outside the leader's chosen quorum never received the PreAccept.

**Expected:** a replica should answer a TryPreAccept for an instance it does not know (EPaxos's
recovery sends it precisely to "the respondents that have not pre-accepted" the command, tech report
step 6).

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default), once the earlier
TryPreAccept crashes are fixed (`gryff-epaxos-trypreaccept-crash`, `-wrong-buffer`, `-base-refusal`).
Found at `faea8bf` (`master`).

**Reproduction:** `TestGNilInstanceSeed` in [`issues/gryff-epaxos-trypreaccept-nil-instance/nilinstance_test.go`](gryff-epaxos-trypreaccept-nil-instance/nilinstance_test.go) (`RUN=TestGNilInstanceSeed` in place of `TestGSeed` below), the explorer's schedule N = 5, seed 1, thrifty (`TestGSeed` in
[`issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`](gryff-epaxos-trypreaccept-crash/recovery_test.go);
`GRYFF_THRIFTY=1` builds the replicas thrifty), against matthelb/gryff@faea8bf with the crash fixes F1,
F2, F3 and the base-refusal fixes F7, F9 (`fixes.py`), go1.26.0 linux/amd64:

```
$ FIXES=F1,F2,F3,F7,F9 GRYFF_THRIFTY=1 GRYFF_N=5 GRYFF_SEED=1 RUN=TestGSeed issues/gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT
--- FAIL: TestGSeed (0.02s)
    zz_recovery_test.go:375: replica 4 panicked in Loop(TryPreAccept 0->4 (3.0)): runtime error: invalid memory address or nil pointer dereference (at gryff. epaxosrmwhandler.go:1988)
```

`TestGExplore` with those fixes and `GRYFF_THRIFTY=1`: 28 + 4 of 1000 runs at N = 4 and 448 + 109 at
N = 5 end in this panic, at the refusal (`:1988`) or at the acceptance (`:2016`); without thrifty, it
is rarer (none in 1000 runs).

**Cause:** [`handleTryPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1957-L2016)
loads `inst := e.InstanceSpace[tpa.Replica][tpa.Instance]`, which is nil for an unknown instance, and
reads `inst.ballot` for the reply in both branches: the refusal (`:1988`) and, after storing a new
instance in `InstanceSpace` (not in `inst`), the acceptance (`:2016`).

## Proof

no: dead at N = 3. Restoring the optimized fast quorum (thrifty) needs it fixed.

## Fix

Reply with `tpa.Ballot` (F5 of `gryff-epaxos-trypreaccept-crash/fixes.py`, which also returns after
refusing a lower ballot: `nonissues/gryff-epaxos-trypreaccept-lower-ballot.md`).

## Notes

The dsverify lab's Gryff review lists it by reading (its G8, with the lower-ballot defect). Split out
of `nonissues/gryff-epaxos-trypreaccept-lower-ballot.md` and reproduced on upstream 2026-12-02 by helper
h91 of track i76 (`notes/epaxos-optimized-quorum-plan.md`).
