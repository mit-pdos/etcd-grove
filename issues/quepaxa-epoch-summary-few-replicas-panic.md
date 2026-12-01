---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# quepaxa: with one or two replicas in leader mode 2, a replica panics executing its epoch summary as a key-value command

A QuePaxa deployment of one or two replicas in leader mode 2 (MAB leader selection) with the resident
key-value store crashes after a few client requests: at the first slot of each epoch from epoch `2N`
on, the proxy proposes the previous epochs' leader sequence (`"Epoch1"`, `"Epoch1,2"`) as a batch,
and once it is decided executes it like a client command. The store slices the command's key out of
it, `cmd[1:1+keyLen]`, and with the default 8-byte keys the summary is too short: `panic: runtime
error: slice bounds out of range [:9] with length 6` (one replica), `[:9] with length 8` (two).

**Expected:** a replica should not execute its own epoch summary as a client command (or should at
least not crash on a command shorter than a key), whatever the number of replicas `replica/main.go`
accepts.

**Impact:** every deployment of 1 or 2 replicas in leader mode 2 with the resident store
(benchmark mode 0) and keys of 6 bytes or more (1 replica) or 8 bytes or more (2 replicas): a few
requests in, a replica crashes. With 3 or more replicas the summary (`"Epoch1,2,3"`, at least 10
bytes) is long enough to be read as a get of the key `"poch1,2,"` (with 8-byte keys), whose answer
goes to sender `-1`, nobody: harmless, but the summary is still executed as a command (a summary
starting with `"0"` would be a put; `"Epoch..."` never does). The same code is in upstream
dedis/quepaxa (`master` `bd16e25a`, 2026-04-12: `proxymabhandler.go:214-219`, `kvStore.go`'s
`residentExecute`), checked by reading only.

**Reproduction:** `TestEpochSummaryFewReplicas` in
[`issues/quepaxa-epoch-summary-few-replicas-panic/epoch_summary_test.go`](quepaxa-epoch-summary-few-replicas-panic/epoch_summary_test.go),
copied into `examples/dsverify/quepaxa/examples/quepaxanet` at etcd-grove `7bdb45b441` (2026-12-01;
QuePaxa's packages there are dsverify-lab's quepaxa-bump-1 fork, fork commit `77b5258`, unchanged),
go1.27.3. Each replica is a process of its own, started as the driver starts it (`runReplica`:
`raxos.New` with `replica/main.go`'s flags, leader mode 2, benchmark mode 0, keys of 8 bytes; then
`NetworkInit`, `StartProposers`, `Run`), configured with epochs of 1 slot and a pipeline of 1; one
client sends puts and gets to every replica's proxy. No replica may end.

```
$ go test ./examples/quepaxanet/ -run TestEpochSummaryFewReplicas -v
=== RUN   TestEpochSummaryFewReplicas/replicas=1
    epoch_summary_test.go:73: 1 replicas: replica 1 ended after 2 operations (exit status 2):
        panic: runtime error: slice bounds out of range [:9] with length 6

        goroutine 265 [running]:
        raxos/replica/src.(*Benchmark).residentExecute(...)
        	replica/src/kvStore.go:107 +0x48f
        raxos/replica/src.(*Benchmark).Execute(...)
        	replica/src/kvStore.go:78 +0x1e
        raxos/replica/src.(*Proxy).applySMRLogic(...)
        	replica/src/proxysmrhandler.go:75
        raxos/replica/src.(*Proxy).executeClientBatches(...)
        	replica/src/proxysmrhandler.go:97 +0x2fb
=== RUN   TestEpochSummaryFewReplicas/replicas=2
    epoch_summary_test.go:73: 2 replicas: replica 2 ended after 4 operations (exit status 2):
        panic: runtime error: slice bounds out of range [:9] with length 8
=== RUN   TestEpochSummaryFewReplicas/replicas=3
    epoch_summary_test.go:84: 3 replicas: 5 of 20 operations answered, no replica ended
--- FAIL: TestEpochSummaryFewReplicas (37.77s)
    --- FAIL: TestEpochSummaryFewReplicas/replicas=1 (2.86s)
    --- FAIL: TestEpochSummaryFewReplicas/replicas=2 (2.69s)
    --- PASS: TestEpochSummaryFewReplicas/replicas=3 (32.22s)
```

**Cause:** in leader mode 2, `handleClientBatch` (`proxyclienthandler.go:152-154`) calls
`proposePreviousEpochSummary` at the first slot of every epoch once `epoch >= 2N`
(`isBeginningOfEpoch`, `proxymabhandler.go:211-221`), which proposes a `ClientBatch` of one message
`"Epoch" + calculateSequence(...)` (`proxymabhandler.go:225-238`). When the slot is decided,
`executeClientBatches` (`proxysmrhandler.go:81-99`) takes every decided batch, the summary included,
to `applySMRLogic` and the store, whose `residentExecute` (`kvStore.go:89-123`) reads every message as
`typ + key + value` with `key := cmd[1 : 1+b.keyLen]` (`kvStore.go:107`), with no length check. The
summary of `N` replicas has `5 + 2N - 1` bytes: 6 and 8 for `N` = 1 and 2, below `1 + keyLen` = 9.

## Proof

no: the driver's `WellFormed` requires at least 3 servers (`MinServers`,
`examples/dsverify/quepaxa/examples/quepaxanet/deployment.go`; `notes/quepaxa-plain-plan.md` §1, §7
Q9), so every run the statement covers has 3 or more replicas, where the summary is a harmless get.

## Fix

Not written. Either `executeClientBatches` skips the epoch summaries (batches of sender `-1`, whose
ids start with `"Epoch"`), which only the leader-sequence logic (`proxysmrhandler.go:66`) needs, or
`residentExecute` answers a command shorter than `1 + keyLen` without executing it. Either would let
the driver allow 1 and 2 servers. A second latent problem then appears with one replica:
`getRandomClient` (`proposer.go:136-141`) loops forever when the only replica is itself (reached only
by a fetch, which one replica never needs).

## Notes

Found by the driver's non-vacuity test (`TestDeployment` of `quepaxanet`), which hit it in every run
of 1 or 2 servers before `MinServers`.
