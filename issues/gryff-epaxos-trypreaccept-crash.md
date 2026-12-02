---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with four or five replicas, a recovery's TryPreAccept crashes every replica that receives it

In a Gryff deployment of four or five replicas, recovering a read-modify-write whose leader is slow
can kill the other replicas. When the recovering replica finds the RMW pre-accepted at only one
replica, it sends TryPreAccept messages, and each replica that receives one panics with
`interface conversion: fastrpc.Serializable is *epaxosproto.TryPreAccept, not *gryffproto.TryPreAccept`.
This uses the default RMW handler (`epaxos`).

**Expected:** recovering an RMW should leave the replicas running. Recovery is what lets the RMWs of a
slow or failed leader finish, so every replica must handle the messages it sends.

**Impact:** deployments of 4 or 5 replicas with `-rmwHandler epaxos` (the default). A replica starts
recovering an RMW when the RMW has been pre-accepted but not committed for 10 seconds
(`COMMIT_GRACE_PERIOD`), for example when its leader's other messages are delayed. If at most one
replica other than the leader has the RMW as the leader proposed it, the recovery sends TryPreAccepts
to every other replica, and each of them crashes. With 3 replicas this branch is never taken, and 6 or
more replicas fail earlier (`gryff-epaxos-rmw-six-replicas-panic.md`). Found at `faea8bf` (`master`,
the NSDI'20 artifact).

**Reproduction:** `TestGTryPreAccept` in
[`issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`](gryff-epaxos-trypreaccept-crash/recovery_test.go),
with the in-memory cluster of
[`cluster_test.go`](gryff-epaxos-trypreaccept-crash/cluster_test.go), copied into `src/gryff` at
matthelb/gryff@faea8bf (imports `gryff/src/X` rewritten to `X`, `genericsmr.NewReplicaDurable(...,
false)` to `genericsmr.NewReplica(...)`, and the stale `epaxos_test.go`, which does not compile, left
out), go1.26.0 linux/amd64 (GOPATH mode).

The cluster builds the replicas as the server builds them by default (not thrifty, executing,
replying after execution), less the network.
The test delivers the messages a replica sends through the receiver's own decoding (the RPC table, as
`replicaListener`) and its run loop (`EPaxosRMWHandler.Loop`). A panic counts as the replica's crash.

The schedule is this. Replica 0 proposes a CAS, and its PreAccept reaches replica 1 only. Replica 1
recovers the instance, and replicas 2 and 3, which never heard of it, answer its Prepare. Replica 1
then sends TryPreAccepts.

```
$ GO111MODULE=off GOPATH=$PWD/../.. go test -run 'TestGTryPreAccept$' -count=1 .
--- FAIL: TestGTryPreAccept (0.01s)
    --- FAIL: TestGTryPreAccept/N=4 (0.00s)
        zz_recovery_test.go:28: replica 2 panicked in Loop(TryPreAccept 1->2 (0.0)): interface conversion: fastrpc.Serializable is *epaxosproto.TryPreAccept, not *gryffproto.TryPreAccept (at gryff. epaxosrmwhandler.go:429)
    --- FAIL: TestGTryPreAccept/N=5 (0.01s)
        zz_recovery_test.go:28: replica 2 panicked in Loop(TryPreAccept 1->2 (0.0)): interface conversion: fastrpc.Serializable is *epaxosproto.TryPreAccept, not *gryffproto.TryPreAccept (at gryff. epaxosrmwhandler.go:429)
FAIL
```

Replicas 0, 3 and (at N = 5) 4 panic the same way.

**Cause:** the handler registers the TryPreAccept message as
[`epaxosproto.TryPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L216),
so the receiver decodes it into that type. The run loop then
[asserts `*gryffproto.TryPreAccept`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L429),
the message the sender means (it carries a base), and the assertion panics.

The sender has a second defect. `bcastTryPreAccept`
[sends the PreAccept buffer](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L670)
`pa`, a `gryffproto.PreAccept`, under the TryPreAccept code. Its trailing base is left unread in the
stream, and later messages on the link are misdecoded
(`gryff-epaxos-trypreaccept-wrong-buffer.md`).

## Proof

no: our deployment's `WellFormed` requires exactly 3 replicas, where the TryPreAccept branch is dead
(count 1 >= N/2 takes the Accept branch). It blocks step 3 of `notes/gryff-general-plan.md` (N = 4, 5):
the fork needs the fix first.

## Fix

Not on a branch. For upstream, [`upstream-crash-fixes.patch`](gryff-epaxos-trypreaccept-crash/upstream-crash-fixes.patch)
(6 lines, `fixes.py` F1, F2, F3: this registration, the buffer, and the scan of
`gryff-epaxos-trypreaccept-scan-below-row`): with it, `TestGTryPreAccept` and
`TestGTryPreAcceptAfterDependency` pass on `faea8bf` (`FIXES=F1,F2,F3 run.sh upstream DIR`). The crashes
behind them on upstream are `gryff-epaxos-trypreaccept-base-refusal`, `-nil-instance` and
`-stale-attributes`; `upstream-tpa-fixes.patch` is every fix of `fixes.py` that applies to upstream
(F11 as F11u), which still leaves the TryPreAccept recovery unsafe with the fast path on
(`notes/epaxos-optimized-quorum-plan.md`). For our fork: register the type the run loop asserts:
`e.R.RegisterRPC(new(gryffproto.TryPreAccept), e.tryPreAcceptChan)`. `bcastTryPreAccept` must also
send `&tpa`. `fork-fixes.patch` in the test directory (generated by `fixes.py`) holds both (F1, F2)
for our fork, with ten more fixes the TryPreAccept path needed in our schedule explorer.
`run.sh fixed` runs every test of the directory against the patched handler. Even with all of them,
some N = 5 schedules still break the ordering of interfering RMWs (`notes/gryff-general-plan.md`,
step 0). For our fork we recommend `fork-notpa.patch` instead: recovery never takes the TryPreAccept
branch and runs phase 1 again. That is safe in this handler because, with 4 or 5 replicas, no RMW
commits on the fast path.

## Notes

Found 2026-12-02 by helper h74 of track i76 (step 0 of `notes/gryff-general-plan.md`), first by the
random schedule explorer `TestGExplore` on our fork (`run.sh fork`: 230 of 1000 runs at N = 5, 152
at N = 4), then by the deterministic `TestGTryPreAccept` on the fork and on upstream. The dsverify
lab's Gryff review lists the wrong buffer (its G6) but not the registration, because it never
delivered a TryPreAccept through the decoder.
