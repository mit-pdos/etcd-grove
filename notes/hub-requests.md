# Chord: requests to the hub (interface changes and fork changes the provers need)

Each request: who asks, the statement or code it touches, the caller that needs it, the proposal.
The main session decides and logs accepted interface changes in `notes/chord-plain-plan.md` §7.

## H1 (go-chord prover, 2026-12-12): `RWMutex` read locks have no reader tokens

**Touches:** the fork's code (`examples/dsverify/chord/transport.go`, `net.go`), or else the frozen
statement and specs.

**The problem.** `LocalTransport.lock` and `TCPTransport.lock` are `sync.RWMutex`es. Their `RLock`
callers are unboundedly many threads: every stabilization timer's goroutine (`time.AfterFunc`), one
handler goroutine per inbound connection (`handleConn` dispatches through `TCPTransport.get` and its
`tcpListReq` branch), and the main thread (`Ring.Lookup`, `Join`'s fast stabilization, `Ring.Leave`,
all through `LocalTransport.get`). Perennial's `RLock` takes a reader token (`sync.ownRWMutex`), of
which a lock has `2^30 - 1` (Go's `rwmutexMaxReaders`: past it real Go's reader count breaks, and
`Unlock` can `fatal`). Thread tokens pay for reader tokens (`threadPool`) only under
`threadBound GF ≤ 2^30`, with a `threadTok` held by every reader. None of these is available:
`chord_robust` has no thread bound (every `threads`), `time.AfterFunc.spec` gives the timer's
goroutine no thread token, and `Node.spec`, `Join.spec`, `Ring.Lookup.spec`, `Ring.Leave.spec` take
no `threadTok`. So no proof of the frozen specs over the current code can justify an `RLock`.

**Callers that need it:** every vnode method that calls its ring's transport (`checkNewSuccessor`,
`notifySuccessor`, `fixFingerTable` through `FindSuccessors`, `checkPredecessor`, `FindSuccessors`,
`leave`), hence `Ring.Lookup.wp_proof`, `Join.wp_proof`, `Ring.Leave.wp_proof`; and `handleConn`
(the server side of every RPC, hence the stabilization timers' and `InitTCPTransport`'s listener).

**Meanwhile:** the proofs take a reader token from one marked `sorry`
(`Chord/Proof/github_com/armon/go_chord/Api.lean`, `rwReaderTok_H1`), nowhere else.

**Proposal (recommended), a fork change:** `LocalTransport.lock` and `TCPTransport.lock` become
`sync.Mutex` (each `RLock`/`RUnlock` becomes `Lock`/`Unlock`; nothing is held across an RPC or a
nested lock, so no deadlock is added). Behaviour-preserving but for contention; no frozen statement
changes; the slot bodies switch from `isRWMutexGuard` to `isMutex` (sealed, so nothing outside
go-chord changes) and `rwReaderTok_H1` goes.

**Alternative:** `chord_robust` takes `threads ≤ 2^30`; `Node.spec`, `Join.spec`, `Ring.Lookup.spec`,
`Ring.Leave.spec` take and give back `threadTok`; and a Perennial change gives `time.AfterFunc`'s
goroutine a thread token (`wp_fork_tok_body`). Three frozen-statement changes and a Perennial change.
