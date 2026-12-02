---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# quepaxa: with one or two replicas in leader mode 2, a replica panics executing its epoch summary as a key-value command

A QuePaxa deployment of one or two replicas in leader mode 2 (MAB leader selection) with the default
key-value store crashes a few requests in: at the first slot of each epoch from epoch `2N` on, a
replica proposes the previous epochs' leader sequence (`"Epoch1"`, `"Epoch1,2"`) as a batch, and once
it is decided executes it like a client command. The store slices the command's key out of it,
`cmd[1:1+keyLen]`, and with the default 8-byte keys the summary is too short: `panic: runtime error:
slice bounds out of range [:9] with length 6` (one replica), `[:9] with length 8` (two).

**Expected:** a replica should not execute its own epoch summary as a client command (or at least not
crash on one), whatever the number of replicas `replica/main.go` accepts.

**Impact:** every deployment of 1 or 2 replicas run with `--leaderMode 2` and the resident store
(`--benchmark 0`, the default) with keys of 6 bytes or more (1 replica) or 8 bytes or more (2
replicas, the default `--keyLen 8`): the replicas crash once `2N` epochs have passed (`2N *
epochSize` slots; 200 or 400 with the default `--epochSize 100`). With 3 or more replicas the summary
(`"Epoch1,2,3"`, at least 10 bytes) is executed as a read of the key `"poch1,2,"` (8-byte keys), whose
answer goes to sender `-1`, nobody: no crash, but the summary is still executed as a command (a
summary starting with `"0"` would be a write; `"Epoch..."` never does).

**Reproduction:** `TestEpochSummaryFewReplicas` in
[`issues/quepaxa-epoch-summary-few-replicas-panic/epoch_summary_test.go`](quepaxa-epoch-summary-few-replicas-panic/epoch_summary_test.go),
copied into `replica/` at dedis/quepaxa@bd16e25ad089bb2003ced27d67c2b126f4cf7f40 (2026-04-12), go1.27.3.
It runs QuePaxa as `integration-test/safety-test.sh` does, on one host: the module's `replica` and
`client` binaries, a configuration in `configuration/config-generate.py`'s format (free ports of
127.0.0.1), the replicas started with `--leaderMode 2 --epochSize 2 --pipelineLength 1` and otherwise
the defaults, a status client bootstrapping them (`--operationType 1`), then one request client. No
replica may exit.

```
$ go test ./replica/ -run TestEpochSummaryFewReplicas -v
=== RUN   TestEpochSummaryFewReplicas/replicas=1
    epoch_summary_test.go:111: 1 replicas: replica 1 exited (exit status 2):
        panic: runtime error: slice bounds out of range [:9] with length 6

        goroutine 259 [running]:
        raxos/replica/src.(*Benchmark).residentExecute(...)
        	replica/src/kvStore.go:107 +0x48f
        raxos/replica/src.(*Benchmark).Execute(...)
        	replica/src/kvStore.go:78 +0x1e
        raxos/replica/src.(*Proxy).applySMRLogic(...)
        	replica/src/proxysmrhandler.go:64
        raxos/replica/src.(*Proxy).executeClientBatches(...)
        	replica/src/proxysmrhandler.go:80 +0x271
=== RUN   TestEpochSummaryFewReplicas/replicas=2
    epoch_summary_test.go:111: 2 replicas: replica 1 exited (exit status 2):
        panic: runtime error: slice bounds out of range [:9] with length 8
=== RUN   TestEpochSummaryFewReplicas/replicas=3
    epoch_summary_test.go:113: 3 replicas: no replica exited
--- FAIL: TestEpochSummaryFewReplicas (59.91s)
    --- FAIL: TestEpochSummaryFewReplicas/replicas=1 (16.07s)
    --- FAIL: TestEpochSummaryFewReplicas/replicas=2 (16.11s)
    --- PASS: TestEpochSummaryFewReplicas/replicas=3 (26.03s)
```

**Cause:** in leader mode 2, `proposeToIndex` calls `proposePreviousEpochSummary` at the first slot of
every epoch once `epoch >= 2N`
([`proxyclienthandler.go#L152-L154`](https://github.com/dedis/quepaxa/blob/bd16e25ad089bb2003ced27d67c2b126f4cf7f40/replica/src/proxyclienthandler.go#L152-L154),
[`isBeginningOfEpoch`](https://github.com/dedis/quepaxa/blob/bd16e25ad089bb2003ced27d67c2b126f4cf7f40/replica/src/proxymabhandler.go#L192-L202)),
which proposes a batch of sender `-1` holding the one message `"Epoch" + calculateSequence(...)`
([`proxymabhandler.go#L206-L219`](https://github.com/dedis/quepaxa/blob/bd16e25ad089bb2003ced27d67c2b126f4cf7f40/replica/src/proxymabhandler.go#L206-L219)).
Once the slot is decided, `executeClientBatches`
([`proxysmrhandler.go#L70-L82`](https://github.com/dedis/quepaxa/blob/bd16e25ad089bb2003ced27d67c2b126f4cf7f40/replica/src/proxysmrhandler.go#L70-L82))
passes every decided batch, the summary included, to the store, whose `residentExecute` reads each
message as type, key and value with `key := cmd[1 : 1+b.keyLen]`
([`kvStore.go#L107`](https://github.com/dedis/quepaxa/blob/bd16e25ad089bb2003ced27d67c2b126f4cf7f40/replica/src/kvStore.go#L107)),
with no length check. The summary of `N` replicas has `5 + 2N - 1` bytes: 6 and 8 for `N` = 1 and 2,
below `1 + keyLen` = 9.

## Proof

no: the fork the proof verifies carries the fix (below; `examples/dsverify/quepaxa/replica/src/proxysmrhandler.go`,
2026-12-01), and the driver's `WellFormed` now takes 1 server or more (`MinServers`,
`examples/dsverify/quepaxa/examples/quepaxanet/deployment.go`); until then it required 3, where the
summary is a harmless read.

## Fix

`executeClientBatches` skips the batches of sender `-1` (the empty `"nil"` batch and the epoch
summaries), which are the proxy's own, not client commands: their responses already go nowhere
(`sendClientResponse` skips sender `-1`), and the leader-sequence logic reads the summary from the
decided ids, not from the store. Applied to the fork (`examples/dsverify/quepaxa`, dsverify-lab's
quepaxa-bump-1 fork `77b5258`): its `TestDeployment` passes with 1 to 7 servers (14 runs of random
configurations, and 7 with epochs of one slot), where every run of 1 or 2 servers failed before.

```go
		// a batch of sender -1 is the proxy's own (the empty "nil" batch, or an epoch summary in
		// leader mode 2, "Epoch1,2,..."), not a client command: it is not executed
		if batch.Sender == -1 {
			continue
		}
		batches = append(batches, batch)
```

## Notes

- With the fix, a deployment with `--epochSize 1` answers no client request after slot `2N - 1`
  (every slot is then an epoch's first, so only summaries are proposed), at every `N`; liveness only,
  `nonissues/quepaxa-single-replica-fetch-loop.md` (which also says why a single replica never fetches
  its own summary: its recorder stores it).
- With `--epochSize 1` upstream fails earlier, on another bug: epoch 0 is slot 0 alone, whose time is
  never recorded, so `calculateSequence` averages an empty list of epoch times and divides by zero
  (`proxymabhandler.go#L304`), whatever the number of replicas (the fork orders an unmeasured replica
  first instead). Not filed separately here.
- Found by the driver's non-vacuity test (`TestDeployment` of `quepaxanet`), which hit it in every run
  of 1 or 2 servers.
