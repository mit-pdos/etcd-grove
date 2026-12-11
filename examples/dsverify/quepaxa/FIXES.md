# Changes to QuePaxa in this verified copy

This directory is QuePaxa (github.com/dedis/quepaxa at bd16e25, the SOSP '23 artifact) with the
changes below. We made them so that Grove's self-checking workload theorem could be proved about
it (https://arxiv.org/abs/2612.15270, Section 5). AI agents found these issues during the proof
and proposed the fixes. We reviewed them, but we have not fully validated that every one is a
real bug in practice. "Test can trigger" says whether some run of our workload test could
trigger the problem. That test runs clients against a real deployment of replicas in leader
mode 2 (the multi-armed bandit), with the network faults the theorem allows: broken connections,
failed `Accept`/`Listen`/`Dial`, and gRPC calls that fail or time out. The table leaves out
changes made only for verification (no behavior change, such as `new(sync.Mutex)` in place of
`&sync.Mutex{}`) and files this copy does not use (`replica/main.go`, `client/`, scripts). To see
the full change, run `diff -ru` against upstream bd16e25. All files are in `replica/src/`.

| ID | Problem in the released code | Fix | Test can trigger |
|---|---|---|---|
| Q1, Q3 | `handleProposeRequest` (`proposer.go`): when fewer than a majority of the parallel gRPC calls for a step succeed (a broken connection or an expired context), the proposer runs `panic("should this happen?")` and takes down the replica. Q3 is the same failure in server mode 1's step-4 branch. | Retry the step instead of panicking. | yes |
| Q2 | A replica that has not yet learned a slot's decision proposes the same client batch again, so one batch can be decided in two slots. Nothing deduplicates, so a write is executed and answered twice, and a later read can return an overwritten value (not linearizable). | `executeClientBatches` (`proxysmrhandler.go`) keeps a set of executed batch ids (`executedBatches`, `proxy.go`) and skips any id already executed. | yes |
| Q5 | `calculateSequence` (`proxymabhandler.go`) averages each replica's epoch times as `sum / count`. `count` is 0 for a replica with no measured epoch, which causes an integer divide-by-zero panic. With 1-slot epochs this happens at every replica's first summary. | A replica with no measurement gets an average of 0. | yes |
| Q6 | `getLeaderSequenceFromLastEpoch` (`proxymabhandler.go`) reads `replicatedLog` at the previous epoch's first slot. With pipelining, that slot can be past the end of the log (index out of range) or not yet decided (`panic`). `calculateSequence` can also index `epochTimes` past what it tracks. | When the summary is unknown, the replica orders itself last, so it never acts as the slot's leader and never proposes with priority `hi`. Falling back to round-robin instead would let two proposers use `hi`, which is unsafe on the fast path. The averaging loop stops at the first untracked epoch. | yes |
| Q7 | When a replica's epoch summary loses its slot, the proxy puts the summary back into `toBeProposed` as if it were a client batch. A later proposal looks it up in the client batch store and panics (`"batch not found for the id"`). | `putBackProposedBatches` (`proxysmrhandler.go`) does not put back an epoch's first slot in leader mode 2. | yes |
| Q9 | Epoch summaries (`"Epoch1"`, `"Epoch1,2"`) are executed as key-value commands. With 1 or 2 replicas the summary is shorter than `1+keyLen`, and `residentExecute` (`kvStore.go`) panics with "slice bounds out of range". With 3 or more replicas it runs as a harmless read of a garbage key. | `executeClientBatches` skips batches whose sender is -1 (the proxy's own batches). | yes, with 1-2 replicas (this copy's test) |
| R1 | `Recorder.NetworkInit` (`recorder.go`) panics if `net.Listen` fails or if gRPC `Serve` returns, for example on an `Accept` error that Go does not treat as temporary. | Loop: listen again (pausing after a failure) and serve again. | yes |
| R2 | The proxy's `waitForConnections` (`proxynetwork.go`) panics when `Accept` fails or when a client connection breaks before its 4-byte handshake arrives. `connectToClient` panics when writing its handshake fails. `net.Listen`'s error is ignored, so a failed listen leaves `Listener` nil and the next `Accept` crashes. | Retry `Listen`. On an `Accept` error, continue. Close and drop a connection whose handshake read fails. Redial when the handshake write fails. | yes |
| P1 | The accept routine writes the map `outgoingClientWriters` (on every client connect or reconnect) while the 200 sender goroutines read it. This is a data race, and a "concurrent map read and map write" fatal error if the two coincide. | Guard the map with `clientWritersMutex` (`proxy.go`). | yes |
| P2 | `internalSendMessage` (`proxynetwork.go`) writes an answer through `outgoingClientWriters[peer]` without checking it. If the proxy has not yet dialed the client back, the writer is nil and the write panics. | Drop the answer when the client has no writer yet. | yes |
| P3 | `connectToClient` publishes the new connection's writer before it writes the proxy's handshake. An answer sent in that window reaches the client ahead of the handshake, so the client reads the stream out of frame. | Write the handshake first, then publish the writer (under P1's mutex). | unclear |
| P4 | `internalSendMessage` writes an answer's code byte and only then encodes the message. If encoding fails (protobuf rejects a string that is not valid UTF-8), the lone code byte stays in the stream and desynchronizes every later answer on that connection. | Encode into a buffer first. Send nothing if encoding fails. | unclear |

12 fixes, of which 10 the test can trigger and 2 are unclear (P3, P4).

The paper's bug counts (Figure 10) come from an earlier audit of these fixes; this list describes this copy as it is now and differs slightly (Q9 was fixed after it).

## Seeing the full diff

```
git clone -q https://github.com/dedis/quepaxa upstream && git -C upstream checkout -q bd16e25
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/mit-pdos/etcd-grove
git -C etcd-grove sparse-checkout set examples/dsverify/quepaxa
diff -ru -x .git -x examples -x 'go.*' upstream etcd-grove/examples/dsverify/quepaxa
```

`examples/` is our test program; files only in `upstream` are ones this copy does not use, and new
`*_test.go` files are the fixes' tests.
