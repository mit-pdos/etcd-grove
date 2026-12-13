# Changes to Rabia in this verified copy

This directory is Rabia (github.com/haochenpan/rabia at bcc5545) with the changes below. We made them so that we could prove Grove's self-checking workload theorem about it (https://arxiv.org/abs/2612.15270, Section 5). AI agents found these issues during the proof and proposed the fixes. We reviewed the fixes, but we have not fully validated that every one is a genuine bug in practice. "Test can trigger" says whether some run of our workload test can trigger the problem. That test runs clients against a real deployment of 3 or 5 servers, with the network faults the theorem allows: connections that fail or break at any point. To see the full change, run `diff -ru` against upstream bcc5545. The diff also contains verification-only changes, which are not listed here. Most of them do not change behavior (for example, labeled loops rewritten without labels, `sort.Slice` replaced by `sort.Sort`, and dot imports qualified). Two of them do change behavior, and they are not fixes. First, the loggers write nothing and create no log files. Second, a scope guard in `executor.go` and `msgHandler.go` stops a server before slot number `LenLedger` (10000), because reusing a slot of the ledger ring is outside the proof's scope. Neither belongs in a production build.

| ID | Problem in the released code | Fix | Test can trigger |
|---|---|---|---|
| R1 | The proxy's `KVSExecutor` (`proxy.go`) reads a slot's `IsDone` and `Decision` while the consensus executor's `epilogue` writes them, with no synchronization. This data race shows up in almost every `go test -race` run. | Reads and writes of a slot's decision go through `Slot` methods that hold `Slot.Lock` (`ledger.go`), as the "Race Conditions Documented" note in `consensus.go` requires. | Yes |
| R1 (wake) | `KVSExecutor` busy-polls an undecided slot (`if !p.Ledger[slot].IsDone { continue }`), which keeps a core spinning. With R1's lock added, the spinning executor also starves the consensus routines of that lock. | `GetDecisionOrWake` (`internal/ledger`) returns a channel that `SetDecision` or `Reset` closes, and the proxy waits on it. | No (performance only) |
| R2 | The message handler (`binConMsgHandling`) reads `IsDone` and writes `HasRecvDec`, while the executor's `wait` reads `HasRecvDec` and `epilogue` writes `IsDone`. These are data races. | The same lock-holding `Slot` accessors are used (`msgHandler.go`, `executor.go`). | Yes |
| R3 | A slot's per-phase arrays (`MyBCMsgs`, `RecvBCMsgs`, `RecvBCMsgsT`) have `LenBlockArray` entries, but nothing bounds how many phases a slot runs. A slot that runs longer panics with index out of range in `ledger.go`. `epilogue`'s `NumOfRoundsDist` index has the same problem. | The arrays grow when a later phase is used, and the histogram index is capped (`ledger.go`, `executor.go`). | Yes: with 5 servers, f = 2 and `LenBlockArray` 2, 2 of 6 fault-free runs panicked in one measurement and 2 of 12 in another. The default of 10 needs a slot that runs 10 phases. |
| R4 | To answer a `ProposalRequest`, the message handler sorts the slot's `RecvProposals` in place (`RecvProposalsMajT`/`MajV`). Meanwhile, the executor may be reading or sorting the same slice. This is a data race. | Proposal and vote tallies are read, written and sorted while holding `Slot.Lock` (`ledger.go`). | Yes (a `ProposalRequest` is sent under network faults) |
| S1 | `TerminalLogger` (`server.go`) reads the executor's slot counters and the proxy's `Conns` every 4 s, with no synchronization. | Added `Consensus.StatLock` with `SlotStats`, and `ProxyTCP.NumConns`. | Yes |
| P1 | The proxy's accept routine writes the client table (`Conns`, `SendChan`, `Readers`, `Writers` in `tcp.go`) while `KVSExecutor` reads it to reply. The executor can see `Conns[cid]` set while `SendChan[cid]` is still nil, and then block forever. | Added `ProxyTCP.ConnsLock`, with readers `ClientSendChan` and `NumConns`. | No (needs a client that reconnects, which Rabia's client never does) |
| N1 | `NetTCP` (`tcp.go`) panics if `Accept` fails, if a peer's handshake cannot be read or written, and on any write or flush error in `SendHandler` (via `WriteFlush`, `message.go`). A reset peer connection kills the server. | `WriteFlush` returns the error and the send routine ends. A failed `Accept` or handshake is retried or dropped, as a failed `Dial` already is. | Yes |
| N2 | `GetReaderWriter` (`tcp.go`) panics if any socket option (`SetWriteBuffer`, `SetKeepAlive`, ...) fails. | Socket option errors are ignored. They fail only on a broken connection, whose reads and writes then fail and are already handled. | Unclear |
| N3 | `BufRead` (`message.go`) panics when a frame is cut short because the connection broke in the middle of it. `BufWrite` panics on a short write after an earlier write failed. | Both return the error, which callers already treat as a closed connection. | Yes |
| N4 | `ProxyTCP.connect` (`tcp.go`) panics if a client's handshake cannot be read. | The connection is dropped, and the proxy waits for the next one. | Yes |
| N5 | `ProxyTcpInit` and `NetTCPInit` (`tcp.go`) panic if `net.Listen` fails. | Retry after the same pause as a failed `Dial`. | Unclear |
| N6 | `BufRead` slices `data[:n]` with a length taken from the stream. A frame longer than the 409600-byte read buffer, such as a large put value, panics the proxy (or the client). | The function returns an error, just as it does for a cut-short frame. | No (our generator's values are small. The theorem's input premise does admit values up to about 1 MiB, and with those the released proxy panics.) |
| N7 | This is not a released-code bug. It follows from the N1/C1 retry: a peer whose handshake write failed but still arrived dials again, and `accepting` then counts it twice. | A repeated handshake replaces the old connection and is counted once. The proxy's per-connection routines take their table entries when they start (`tcp.go`). | n/a |
| N8 | `BufWrite` writes `uint32(len(data))`. A payload of 2^32 bytes or more gets a wrapped length, so the reader parses its tail as further frames. | Payloads longer than `0xffffffff` bytes are rejected, and nothing is written. | No (4 GiB values) |
| N9 | A slot that is still undecided at phase 2^32-1 wraps to phase 0 and overwrites its phase-0 state (`phaseNRound2AfterWait`). | At that phase, the executor stops working on the slot instead of wrapping. | No (2^32 phases) |
| C1 | `ClientTCP` (`tcp.go`) panics if its handshake write fails, and its `SendHandler` panics on any write error ("broken pipe" once the server is gone). | The client dials again if the handshake write fails, and the send routine ends on a write error. | Yes |

The R1 (wake) change matters for performance. In our measurements, the fixed version's throughput was 1.03 to 20.4 times upstream's across 11 benchmark configurations.

15 fixes (R1 (wake) and N7 complete the R1 and N1/C1 fixes and are not counted separately), of which the test can trigger 9 and 2 are unclear.

The paper's bug counts (Figure 10) come from an earlier audit of these fixes; this list describes this copy as it is now and differs slightly (R3 was later shown reachable by the test).

## Seeing the full diff

```
git clone -q https://github.com/haochenpan/rabia upstream && git -C upstream checkout -q bcc5545
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/mit-pdos/etcd-grove
git -C etcd-grove sparse-checkout set examples/dsverify/rabia
diff -ru -x .git -x examples -x 'go.*' upstream etcd-grove/examples/dsverify/rabia
```

`examples/` is our test program; files only in `upstream` are ones this copy does not use, and new
`*_test.go` files are the fixes' tests.
