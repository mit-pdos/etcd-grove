---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# antithesis-fm: a TimeoutNow reported as received before raft takes it makes a correct leadership transfer fail the trace check

The traced transport reports `rpc.recv timeoutnow` when it hands the request to raft, before raft's
main loop has taken it. `RaftBinding.tla` gives the node's next `role candidate` to that pending
TimeoutNow. If the node's own heartbeat timeout makes it a candidate first, and it wins that election
before raft takes the TimeoutNow, the binding counts that ordinary candidacy as the transfer's. When raft
then takes the TimeoutNow, it becomes a candidate again and starts the transfer's election without a
pre-vote, which is what hashicorp/raft is meant to do. The binding has no transfer left to allow that
election, and TLC rejects the stream at the election's term write (`REJECTED`). Raft did nothing wrong
in this run.

**Expected:** every run of raft should be accepted, since the trace check is meant to reject only
behaviour the model `spec/HashicorpRaft.tla` does not allow. `README.md`'s claim 3 says the check is
whether "the sequence of reported steps is a behaviour of the model". The run here is one: its control
run (below) differs from it only in when the receive is reported, and that run is accepted.

**Impact:** the default build (pre-vote on, `RaftBinding.cfg`/`RaftBinding5.cfg`) with leadership
transfers, which the driver requests. It produces a false `REJECTED`, which shows up as a failed
"the nodes' reported steps are a behaviour of the model" assertion. It never makes the check
accept a wrong run, but a run it stops on is checked no further. It is rare: to happen without forcing, the transport's delivery goroutine must stay unscheduled between its
report and its hand-off to raft for a whole election (see Notes). It was found by etcd-grove's
verification of a port of this harness (etcd-grove issue #68), not seen in an Antithesis run. Builds
with pre-vote off (`RaftBindingNoPV*.cfg`) are not affected, because `MayStartElection` always holds
there.

**Reproduction:** `TestTimeoutNowRecvBeforeHandoff` and `TestTimeoutNowRecvControl` in
[`antithesis-hraft-timeoutnow-recv-before-handoff/s2_test.go`](antithesis-hraft-timeoutnow-recv-before-handoff/s2_test.go)
(the harness is
[`race_harness_test.go`](antithesis-hraft-timeoutnow-recv-before-handoff/race_harness_test.go)). They
are copied into `antithesis-fm/server` at antithesishq/hashicorp-raft-formalized@abcc6e40 (the head of
`antithesis-fm-demo`, 2026-12-01), with the patches R1-R5 applied as `server/Dockerfile` does, and run
with go1.27.3 linux/amd64 and OpenJDK 21.
[`run.sh`](antithesis-hraft-timeoutnow-recv-before-handoff/run.sh) does all of this, including
`scripts/setup.sh`.

The tests start three servers in one process, built exactly as `main()` builds them: `wrap.go`'s tracer
and its traced stores, transport and state machine, `sumFSM`, BoltDB, `NetworkTransport` with `main.go`'s
defaults, and pre-vote on. Only the network is the test's own (TCP on loopback, with links it can cut).
The tests record each node's reports as its `tracekit.Sink` emits them, as the collector writes
`stream.ndjson`, and run `tracekit/check/streamcheck.py` with `RaftBinding.cfg` on the result.

The run: leader L transfers leadership to T. T's transport reports `rpc.recv timeoutnow` and hands the
request on, and the test keeps it from raft's main loop. Then L is partitioned. T's heartbeat timeout
fires: T becomes a candidate, pre-votes with the third server, wins the next term and stores its noop.
Then raft's main loop at T takes the TimeoutNow. The control run is the same, except that the
TimeoutNow is kept in the network on L's connection to T, so T receives it (and reports it) only once
it leads.

```
$ issues/antithesis-hraft-timeoutnow-recv-before-handoff/run.sh
raft patches: R1 R2 R3 R4 R5; fix.patch: 0; go version go1.27.3 linux/amd64
=== RUN   TestTimeoutNowRecvBeforeHandoff
    s2_test.go:98: leader raft3, transferee raft1, other raft2
    s2_test.go:130: raft1 leads term 3
    s2_test.go:152: wrote .../s2-timeoutnow-recv-before-handoff.ndjson: 235 events; raft1's rpc.recv timeoutnow at 75, its first role candidate at 94; raft1 ended in term 4 as Leader
    s2_test.go:159: stream check: REJECTED 142 {"boot":"1796116151713612330","e":"stable.set","k":142,"key":"CurrentTerm","node":"raft1","seq":45,"value":4}
    s2_test.go:161: a correct run of raft is not accepted by the stream check: REJECTED 142 {...,"e":"stable.set","key":"CurrentTerm","node":"raft1","value":4}
--- FAIL: TestTimeoutNowRecvBeforeHandoff (14.64s)
=== RUN   TestTimeoutNowRecvControl
    s2_test.go:98: leader raft3, transferee raft1, other raft2
    s2_test.go:130: raft1 leads term 3
    s2_test.go:152: wrote .../s2-control-timeoutnow-in-network.ndjson: 239 events; raft1's rpc.recv timeoutnow at 135, its first role candidate at 93; raft1 ended in term 4 as Leader
    s2_test.go:159: stream check: ACCEPTED 239
--- PASS: TestTimeoutNowRecvControl (12.84s)
FAIL
```

Out of 11 runs, the first test was `REJECTED` 11 times, every time at the transferee's `stable.set
CurrentTerm` of the transfer's election. The control was `ACCEPTED` 11 times out of 11. One stream of
each is in
[`streams/`](antithesis-hraft-timeoutnow-recv-before-handoff/streams/), and the events in question
are below.

```
67  raft1 rpc.recv   timeoutnow from raft2       binding: tn := {raft1}
88  raft1 role       candidate                   raft1's own heartbeat timeout; binding: TimeoutNow(raft1), transfer, tn := {}
109 raft1 stable.set CurrentTerm 3               the pre-vote election (transfer used up)
121 raft1 role       leader
134 raft1 role       candidate                   raft takes the TimeoutNow as leader; binding: BecomeCandidate (no transfer)
135 raft1 rpc.reply  timeoutnow to raft2         binding: raft1 not in tn, no step
136 raft1 stable.set CurrentTerm 4               the transfer's election, no pre-vote: REJECTED
```

**Cause:** [`tracedTransport.deliver`](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/antithesis-fm/server/wrap.go#L436-L439)
emits `rpc.recv timeoutnow` before
[`tt.consumer <- handed`](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/antithesis-fm/server/wrap.go#L447).
Raft's main loop can do other work first, its heartbeat timeout among it, and a whole election. The
binding's [`Role`](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/antithesis-fm/spec/RaftBinding.tla#L211-L217)
step takes the first `role candidate` after the receive (`n \in tn`,
[`tn`](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/antithesis-fm/spec/RaftBinding.tla#L773-L775))
to be the TimeoutNow's, and consumes it. When raft finally runs
[`timeoutNow`](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/raft.go#L2232-L2237),
its `role candidate` is a `BecomeCandidate` with `transfer` false, and its reply is no step. `runCandidate`
then skips the pre-vote ([`raft.go` 297](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/raft.go#L297)),
which `StartElection`'s `MayStartElection` does not allow
([`HashicorpRaft.tla` 161](https://github.com/antithesishq/hashicorp-raft-formalized/blob/abcc6e40ec7a082a480be956981f345aa989664c/antithesis-fm/spec/HashicorpRaft.tla#L161)).
The comment at 437 ("the change of role it causes is reported before its reply") assumes that the next
change of role is the one the TimeoutNow causes. It need not be.

## Proof

no: this is Antithesis's own tracer (`antithesis-fm/server/wrap.go`), which etcd-grove's results do not
rest on. etcd-grove's port of the tracer carried the same race, and it was fixed there the same way as
below (etcd-grove issue #68, `notes/hraft-antithesis-h2-refinement.md` §12.5 and §12.7 on branch
`hraft-antithesis-h2b/2026-11-30`).

## Fix

No fix branch. [`fix.patch`](antithesis-hraft-timeoutnow-recv-before-handoff/fix.patch) (4 lines
added, 4 deleted, `wrap.go` only) stops reporting the TimeoutNow's receive at the hand-off. It reports
the receive together with the reply instead, in `reportReply`'s TimeoutNow case: `rpc.recv` and then
`rpc.reply`, both under `replyMu`, and neither for an error answer. Raft changes role for the request
before it answers it, so that change is reported before the receive, and on the streams this emits
`tn` is non-empty only between those two events. The binding's `Role` then never consumes it,
and the reply's `TimeoutNow(n)` grants the transfer. With the patch both tests pass (`FIX=1 run.sh`: 3
runs, all `ACCEPTED`; one stream is `streams/s2-timeoutnow-recv-before-handoff-fixed.ndjson`). The
binding needs no change.

A fix in the binding is the alternative: `role candidate` always `BecomeCandidate`, and `tn` left only
at the reply or at `boot`. That also accepts this stream, and it accepts any tracer that reports the
receive at the transport. Do not "emit after the hand-off" instead. Raft can reach the transfer
election's term write, which flushes the reply, before the delivery goroutine runs again. The receive
then comes after its reply and the election is rejected in the control run too (etcd-grove measured
both, §12.5).

## Notes

- **The test's one intervention.** The test gives raft a transport whose `Consumer()` channel is fed
  from the traced transport's, and delays one request on it. Nothing in `wrap.go`, `fsm.go` or raft is
  changed. For the tracer's reports this is the same as raft's main loop taking the request later. The
  delivery goroutine has already reported it and set it in flight, and it reports nothing more until
  raft answers (`flushReply` finds no answer).
- **How it happens without forcing.** Once the delivery goroutine is blocked on the unbuffered
  `tt.consumer <- handed`, raft's main loop takes the request at its next `select`, since every loop
  (`runFollower`, `runCandidate`, `leaderLoop`) reads `rpcCh`. Only a `select` where another case is
  ready at the same moment can pass it over. So the rejected run needs the goroutine to stay
  unscheduled between `Emit` (439) and the send (447), on `replyMu` or simply off-CPU, for as long as
  the node's election takes: pre-vote and vote round trips and the vote's disk writes, milliseconds.
  It also needs the node's own heartbeat timeout to fire in that window. Either a partition or pause
  that kept L's heartbeats from T for the heartbeat timeout heals as the TimeoutNow arrives, or the
  stall is itself that long, since heartbeats are delivered by the same goroutine. That calls for a
  starved or paused thread, which is rare. It is consistent with the ~2,010 hours of Antithesis runs
  with no rejection. The more likely variant, where raft takes the TimeoutNow during the candidacy the
  binding credited to it, is accepted (the binding is only more permissive there).
- **Related, not a confirmed bug:** the role reads off raft's main loop (`attach` 199, `tracedSink.Close`
  370-371, and `tracedLogs.DeleteRange` 305-306 when called by snapshot compaction) are
  [`../nonissues/antithesis-hraft-role-read-off-main-loop.md`](../nonissues/antithesis-hraft-role-read-off-main-loop.md).
