# Changes to go-vsr in this verified copy

This directory is go-vsr (github.com/tangledbytes/go-vsr at 62b1f88) with the changes below, made so that Grove's self-checking workload theorem could be proved about it (https://arxiv.org/abs/2612.15270, Section 5). AI agents found these issues during the proof and proposed the fixes. We reviewed them, but we have not fully validated that every one is a genuine bug in practice. "Test can trigger" says whether some run of our workload test could trigger the problem. That test runs clients against a real deployment of 1 to 255 replicas, with the network faults the theorem allows (lost, delayed and cut connections, refused dials). The full change is `diff -ru` against upstream 62b1f88. Most fixes have a Go test in `pkg/*/fix_test.go` or `pkg/replica/fix15_test.go`, named `TestFix<ID>...`, which fails on the released code. Changes that exist only for verification and do not change behavior are not listed. These include rewriting `ipv4port.FromHostPort` in plain Go, using `sort.Sort` in place of `sort.Slice`, the frame decoder hook in `events.go`, and reading a connection's remote address once. One more change is also left out because it was made only for the network model: `TCP.Send` no longer dials the source address of an accepted connection that has ended. It returns `ErrNoConn` instead.

| ID | Problem in the released code | Fix | Test can trigger |
|---|---|---|---|
| V1 | `onNewState` (`replica.go`) appends any `NewState` received during state transfer. A late answer to an earlier, retried `GetState` is appended to a longer log, so op k is no longer at position k and requests run twice or at the wrong op number. | Accept a `NewState` only if it is for the current view and its logs start where the local log ends. | yes |
| V2 | `onRequest` records the client's previous request number, and `onPrepare` records the client ID as the request number. A request that is resent while still in progress is executed twice. | Record the request in progress (`recordRequest`). | yes |
| V3 | `onPrepareOK` counts a `PrepareOK` from another view, or for an op the primary does not have. This can index past the end of the log (panic), or commit an op that no backup holds in this view. | Ignore a `PrepareOK` unless it is for the current view and for an op that is in the log. | unclear |
| V4 | `log.TruncateAfter(i)` keeps i-1 entries and panics for i = 0. Our test runs hit this panic during state transfer. | Keep `[:i]`. | yes |
| V5 | `finalizeViewChange` takes the commit number but executes nothing. The new primary's client table misses those requests, so a resent request is executed again. | Execute the committed ops that have not run yet and record their results. | yes |
| V6a | `initiateViewChange` records the current view as the last normal view even when the replica is already in a view change. A `DoViewChange` can then name a view that never started, and its log can win the selection. | Update the last normal view only when the replica was not already changing views. | yes |
| V6b/V10 | `finalizeViewChange` installs the largest pending view rather than the view whose quorum arrived. It also picks the log by scanning a map, so the result depends on iteration order. The new log can lose a committed op. In addition, a replica that is not the view's primary also processes `DoViewChange`s. | Install the quorum's view. Pick the log with the largest (last normal view, op number). Drop `DoViewChange`s not addressed to this replica as primary. | yes |
| V7 | `onStartViewChange` reaches `assert.Assert(false, ...)` (panic) when a replica in state transfer gets a late `StartViewChange` for its current view. | Ignore such messages unless the replica is in a view change. | yes |
| V8 | `checkCommitTimeout` sends commit heartbeats while the would-be primary is still in the view change. A backup that receives one starts a state transfer and truncates acknowledged ops. | Send commits only in normal status. | yes |
| V9 | Pending `PrepareOK`s are keyed by request number in `onInternalPrepareOK` but by op number in `onPrepareOK`. A reply can go to another client, carry the wrong request, or never be sent. | Key them by op number throughout. | yes |
| V11 | `onStartView` accepts a duplicate `StartView` for the current view in normal status. This rolls back ops that the replica already acknowledged. | Accept a `StartView` for the current view only while in a view change. | yes |
| V13 | The commit loops, `onStartView` and `finalizeViewChange` overwrite a client's table entry with an older request. A later duplicate is then not recognized, or a stored result is lost. | Route every client-table write through `recordRequest` or `recordResult`, which never lower the recorded request. | unclear |
| V14 | `initiateStateTransfer` truncates the log to the commit number, even though the transfer stays in the replica's own view. An op acknowledged in that view can be lost by a later view change, and a different op is then committed at its number. | Do not truncate. | yes |
| V15 | Pending `PrepareOK`s survive a view change. With 5 or more replicas, stale responses from an earlier view count toward a later op's quorum, so an op is committed with less than a majority. | Clear the pending `PrepareOK`s in `finalizeViewChange`. | yes (5+ replicas) |
| O1 | `client.potentialPrimary` computes `int(v) % n`, which is negative for views of 2^63 or more (index panic). | Compute in `uint64`. | no |
| O2 | `replica.primaryForView` has the same overflow. In addition, the view number wraps from 2^64-1 to 0, after which old messages count as current again. | Compute in `uint64` and stop at the maximum view. | no |
| K1 | `TCP.Run` (`tcp.go`) calls `conn.RemoteAddr()` before checking `Accept`'s error. A failed `Accept` therefore causes a nil dereference that kills the node. | Check the error first. | unclear |
| C1 | When the first send of a request fails (the primary cannot be dialed), `Request` returns without starting the request timer. The next `Run` then dereferences the nil timer (panic, seen in our test runs). | Start the timer before the first send. | yes |
| C2 | `client.onReply` matches a reply by request number only, so the client can take another client's reply as its result (a wrong read). | Also match the client ID. | yes |
| N1b | `TCP.Send` drops a connection only on `err == net.ErrClosed`, which a write error never equals. After a partial write, the next event goes on the same connection and the stream can no longer be parsed. | Close and drop the connection on any send error. The reader removes its key only if the map still holds its own connection. | unclear |
| J1 | `handleConn` creates a new `json.Decoder` for each event. The bytes it read ahead are lost, so events that arrive in one read are dropped or the connection is closed (seen without faults). | Use one decoder per connection (`Event.FromDecoder`). | yes |
| Less | `ipv4port.Less` compares only the first two bytes of different IPs (`Uint16` where `Uint32` was meant). This is not a strict weak order, so the sorted member list, and with it the replica IDs, depends on the input order. | Compare all four bytes, then the port (test in `ipv4port_test.go`). | no (every node gets the same list) |

V12 in our notes (a log cut below the commit number) has no change of its own. The V1, V11 and V14 fixes cover it.

22 fixes, of which 15 the test can trigger, 4 unclear.

The paper's bug counts (Figure 10) come from an earlier audit of these fixes; this list describes this copy as it is now and differs slightly (`Less` was fixed after it, and the test now covers 5+ replicas, which V15 needs).

## Seeing the full diff

```
git clone -q https://github.com/tangledbytes/go-vsr upstream && git -C upstream checkout -q 62b1f88
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/mit-pdos/etcd-grove
git -C etcd-grove sparse-checkout set examples/dsverify/vr
diff -ru -x .git -x examples -x 'go.*' upstream etcd-grove/examples/dsverify/vr
```

`examples/` is our test program; files only in `upstream` are ones this copy does not use, and new
`*_test.go` files are the fixes' tests.
