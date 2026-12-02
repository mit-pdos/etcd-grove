---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a recovery's TryPreAccept carries the recovering replica's last PreAccept instead of the recovered RMW, and its receivers crash

With four or five replicas, once the TryPreAccept message decodes as the type its handler expects
(the fix of `gryff-epaxos-trypreaccept-crash`), recovering an RMW still crashes the replicas: the
TryPreAccept they receive is not the recovered RMW but whatever PreAccept the recovering replica last
sent, or an all-zero message if it never sent one. A receiver of the zero message panics with
`index out of range [0] with length 0`; a receiver of a stale PreAccept pre-accepts or refuses an
unrelated instance and replies to whichever leader that PreAccept names, which can be itself (a nil
writer: `nil pointer dereference`).

**Expected:** a TryPreAccept should carry the command, attributes and base of the RMW being recovered,
which `bcastTryPreAccept` is given as arguments.

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default), once the message
registration is fixed; with the registration as released every TryPreAccept already crashes its
receiver (`gryff-epaxos-trypreaccept-crash`). Thrifty or not. Found at `faea8bf` (`master`).

**Reproduction:** `TestGWrongBuffer` in [`issues/gryff-epaxos-trypreaccept-wrong-buffer/wrongbuffer_test.go`](gryff-epaxos-trypreaccept-wrong-buffer/wrongbuffer_test.go) (`TestGTryPreAccept`'s schedule at N = 4; `run.sh` overlays it), and `TestGTryPreAccept` in
[`issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`](gryff-epaxos-trypreaccept-crash/recovery_test.go)
(cluster: [`cluster_test.go`](gryff-epaxos-trypreaccept-crash/cluster_test.go)), against
matthelb/gryff@faea8bf with only the two crash fixes applied (registration, F1, and the scan from
`ExecedUpTo + 1`, F3; `fixes.py`), go1.26.0 linux/amd64:

```
$ FIXES=F1,F3 RUN='TestGTryPreAccept$|TestGTryPreAcceptAfterDependency' issues/gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v
    zz_recovery_test.go:28: replica 2 panicked in Loop(TryPreAccept 1->2 (0.0)): runtime error: index out of range [0] with length 0 (at gryff. epaxosrmwhandler.go:1974)
--- FAIL: TestGTryPreAccept (0.01s)
    zz_recovery_test.go:28: replica 0 panicked in Loop(TryPreAccept 1->0 (0.0)): runtime error: invalid memory address or nil pointer dereference (at gryff. epaxosrmwhandler.go:583)
--- FAIL: TestGTryPreAcceptAfterDependency (0.00s)
```

In the first, replica 1 never proposed anything, so the buffer is zero; in the second, the stale PreAccept
names replica 0 as its leader, so replica 0 replies to itself, through a writer it does not have. With `FIXES=F1,F2,F3` (F2 sends `&tpa`) both tests pass. The random explorer
(`TestGExplore`, 1000 runs, `FIXES=F1,F3`): 84 + 45 of 1000 runs at N = 4 and 158 + 108 at N = 5 end in
these two panics (and 173 + 36, 354 + 43 with `GRYFF_THRIFTY=1`).

**Cause:** [`bcastTryPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L656-L670)
fills the package's TryPreAccept buffer `tpa` and then sends `args := &pa`, the PreAccept buffer, under
the TryPreAccept code. `gryffproto.PreAccept` and `gryffproto.TryPreAccept` have the same layout, so
the receiver decodes the stale PreAccept as a TryPreAccept without error.

## Proof

no: dead at N = 3, the replica count `WellFormed` fixes today. Restoring the optimized fast quorum
(`notes/epaxos-optimized-quorum-plan.md`) needs it fixed (F2: `args := &tpa`).

## Fix

`args := &tpa` (one line; F2 of `gryff-epaxos-trypreaccept-crash/fixes.py`, in
`upstream-crash-fixes.patch` with F1 and F3).

## Notes

The dsverify lab's Gryff review found it by reading (its G6). Found again 2026-12-02 by helper h74 of
track i76 (`notes/gryff-general-plan.md`, step 0), as a nonissue behind the registration crash;
reproduced on upstream with the crash fixes alone and moved here 2026-12-02 by helper h91
(`notes/epaxos-optimized-quorum-plan.md`).
