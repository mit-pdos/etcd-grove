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

**Decision (the user, 2026-12-12): the alternative, thread bounds** (the code unchanged; plan §7's
change log). `rwReaderTok_H1` goes once the transports' locks are thread pools.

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

## H2 (go-chord prover, 2026-12-12): the `ok` vnodes are not bounded

**Touches:** the frozen specs (`InitTCPTransport.spec`, or `chordNet`'s body).

**The problem.** The client side of every RPC encodes the vnodes it names (`putVnode`: the id's and
the host's bytes) with `marshal`'s writers, whose Perennial specs take the buffer written so far
below `2^62` bytes. A vnode pointer (`vnodePtr ok p`) bounds its id and host only by their slices
(`< 2^63`), and nothing in the frozen statement bounds the `ok` vnodes. The deployment's are small:
`isDeplVnode d v` gives `v.id = chordId ...` (SHA-1, 20 bytes) and a valid address (`addrOk`, at most
21 bytes).

**Callers that need it:** `TCPTransport.FindSuccessors` (and every RPC client: `Ping`, `Notify`,
`GetPredecessor`, `ClearPredecessor`, `SkipSuccessor`), through `isTCPOut`'s `⌜okSmall ok⌝`.

**Decision (the user, 2026-12-12): `chordNet ok`'s body carries `⌜okSmall ok⌝`** (plan §7's change
log); `okSmall_H2` removed, `InitTCPTransport` takes it from `chordNet_small`.

**Meanwhile (until the decision):** `okSmall ok` (`∀ v, ok v → v.id.length ≤ 2^20 ∧ v.host.length ≤ 2^20`, Api.lean) is
taken from one marked `sorry` (`okSmall_H2`), in `InitTCPTransport`'s proof only.

**Proposal:** `InitTCPTransport.spec` (and so `chordnet`'s `Node.spec` proof, which has the
deployment) takes `⌜okSmall ok⌝`; or `chordNet ok`'s body carries it. Provable from
`isDeplVnode` (`chordId`'s length, and a length bound of `addrOk` strings or the 2^20 slack).

## H3 (go-chord prover, 2026-12-12): `chordnet/Link.lean`'s section needs the clock extension

**Decision (main session, 2026-12-12): applied** at the merge of `chord-p3-gochord` (a link's variables,
no statement): both `Link` sections take the clock instances, `wp_TCPTransport_call` is the proved `_clock`
link.

**Touches:** `Chord/Proof/github_com/armon/go_chord/examples/chordnet/Link.lean` (the hub's link; one
`variable` line, no statement).

**The problem.** go-chord's transport reads the clock (`returnConn`'s and `getConn`'s `time.Now()`,
`call`'s `time.After`, the ring's `time.AfterFunc`), whose Perennial specs are over the clock extension
(`[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]`). So `EtcdGrove.chord.wp_Join` (and the
others, once their transports are linked) take these instances, and `wp_Node`'s section has none.
`TopLevelRobustness`, `BootLinked` and `ProgsLinked` already have them.

**Callers that need it:** `EtcdGrove.chord.wp_TCPTransport_returnConn` (proved, linked standalone
meanwhile), then `call` and everything above it.

**Proposal:** add `variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]` to `chordnet/Link.lean`'s
`section link` (as in `ProgsLinked.lean`'s `wp_nodeProg`).

## Decisions of 2026-12-12 (main session)

- **H4: approved by the user** as `okFew` in `chordNet` (plan §7 change log), not a count passed to `Register`.
- **H5 (`TCPListener.AcceptTCP` untranslated): approved by the main session** (this repository's
  translation config, `Net/Code/net.toml`; no frozen statement, no Go code): translate it, spec and prove
  it beside `Listener.Accept`.
- **`math/rand.Float64` (`randStabilize`): on hold, the user's decision.** Its Go source uses `goto`, so
  Goose cannot translate it: the options are a trusted model in Perennial or a fork change of
  `randStabilize` to integer randomness (`min + Int63n(max-min)`, `min` when `max == min`). Until then
  `randStabilize` is a marked `sorry` on `chord_robust`'s path.
## H4 (go-chord prover, 2026-12-12): the TCP transport's registered vnodes are not counted

**Touches:** `tcpLockP` (Api.lean, the TCP transport's dispatch lock resource), and so whoever
registers into it (`TCPTransport.Register`).

**The problem.** `handleConn`'s `tcpListReq` answers with every locally registered vnode:
`putError(putVnodes(nil, trimSlice(res)), nil)`. `putVnodes` (over `marshal`'s writers) takes the
encoding written so far below `2^62` bytes, so the proof needs the number of entries of `local`
bounded (each entry encodes to at most `24 + 2^21` bytes under `okSmall`: about `2^41` entries
would do). `tcpLockP` holds the map with one `rpcEntry` per key and no bound on its size.

**Callers that need it:** `TCPTransport.handleConn`'s `tcpListReq` case (the only `sorry` left in
it), and so `TCPTransport.listen`.

**Proposal:** `tcpLockP` carries `⌜mv.size ≤ 2^32⌝` (or any bound below `2^41`), and
`TCPTransport.Register` takes the count of vnodes it has registered (the ring registers
`NumVnodes` of them, a constant of the configuration; `cfgOk` could bound it).

## H5 (go-chord prover, 2026-12-12): `net.TCPListener.AcceptTCP` is not translated (a call is stuck)

**Touches:** the shared part `Net/` (its Goose configuration `Net/Code/net.toml`, regenerated by
`etc/goose.py`), not a frozen statement; but every project over `Net/`'s `net` rebuilds.

**The problem.** go-chord's `TCPTransport.listen` (`net.go:367`) accepts with `t.sock.AcceptTCP()`.
`Net/Code/net.toml` translates `TCPListener.Accept` (over the extension's `accept`) but not
`AcceptTCP`: the method is in the method set with no body, so the call is stuck, and no spec of
`listen` can be proved. Since `InitTCPTransport` forks `listen` on every node, `chord_robust` cannot be
proved over the current translation at all (the `sorry` `TCPTransport.listen.wp_proof` hides a
stuck call, not just a missing proof).

**Proposal:** add `"TCPListener.AcceptTCP"` to `net.toml`'s translated list (its Go body in
`tcpsock.go` is `Accept`'s with the `*TCPConn` result: `c, err := l.accept()`), regenerate, and give
it `Listener__Accept`'s spec for a `*TCPConn` (`Net/Spec/net/`). Then `listen` is provable here:
accept, `setupConn`, `inbound` insert under the write lock, `go t.handleConn(conn)` (proved) with a
fresh thread token (`wp_fork_tok_body`).

**Also stuck, a Perennial change:** `math/rand.Float64` (`randStabilize`, every vnode's
stabilization timer) is not translated either (`notes/perennial-changes.md`, 2026-12-12).

**Decision (2026-12-12, the coordinator: this repository's translation configuration, not a frozen
statement and not Go code): approved; applied.** `"TCPListener.AcceptTCP"` added to
`Net/Code/net.toml` (and its copy `KvRaft/Code/net.toml`, `etc/copy-part.py`); `etc/goose.py --project
net` regenerated `Net/Code/net.lean` and `KvRaft/Code/net.lean`, each only `TCPListener.AcceptTCP.impl`
and its `MethodUnfold` field (`ptr_AcceptTCP_unfold`) added. Spec `net.TCPListener.AcceptTCP.spec`
(`Net/Spec/net/TCPListener__AcceptTCP.lean`, `Listener.Accept.spec` with the `*TCPConn` result) and its
proof (`Net/Proof/net/TCPListener__AcceptTCP.lean`); `TCPTransport.listen` proved over it.
`Float64`: on hold by the user's decision (no Perennial or fork change proposed).
