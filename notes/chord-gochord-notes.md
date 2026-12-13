# go-chord's proofs: the prover's notes (phase 3, branch `chord-p3-gochord`)

Gate: `chord-interface-frozen` (`57e14f29f15`). Plan: `notes/chord-plain-plan.md` §7. What is here:
the lifecycle tables of the objects that change hands (`.claude/skills/dsverify/LIFECYCLE.md`), the
slot bodies they give (`Chord/Proof/github_com/armon/go_chord/Api.lean`), the internal statement
changes, the unfolds of other packages' definitions, the library gaps, the open hub requests.

## 1. Lifecycle tables

Fields written only before publication are persistent facts (`↦□`); the rest is in a lock's
invariant. Every predicate named here is defined in `Api.lean` (section "The slots' bodies").

### 1.1 `*Vnode` (a vnode's id and host)

| row | parts | who holds it |
|---|---|---|
| owned | `p ↦ v`, `v.Id ↦* id` | the thread that allocated it (decoder `getVnode`; `localVnode.init`) |
| published | `vnodePtr ok p` (persistent: `p ↦□ v`, `v.Id ↦*□ id`, `ok ⟨id, host⟩`) | anyone, forever |

Transitions: `decoder.getVnode` allocates `&Vnode{id, host}` from a request or a reply and persists
it at once; `ok` comes from `reqOk` (server) or `repFor` (dialer). A local vnode's embedded `Vnode`
(`&lv.Vnode` = `lv.[localVnode, "Vnode"]`) is written by `genId` and `init` (`vn.Host = ...`) and
persisted before `Register` (its `ok` is `ownVnodes ok host`, through `chordId`). Never written
after; stale pointers are harmless.

### 1.2 `*localVnode` `lv`

| row | parts | holder |
|---|---|---|
| zero | `lv ↦ zero` | `Ring.init`'s thread |
| set | `ring`, `Vnode` written; `successors` (8 nils), `finger` (160 nils) made | `localVnode.init`'s thread |
| registered, not started | `vnLocal ok r lv γ`: `vnodePtr ok &lv.Vnode`, `lv.ring ↦□ r`, `isMutex lv.mu (vnLockInv ok lv γ)`; the creator keeps `ghostVar γ ½ false` (every successor still nil) | persistent part: the two transports' maps, the ring; the half: `Create`'s/`Join`'s thread |
| started | the creator wrote the first successors (`setLocalSuccessors`, `Join`'s loop) and set `γ` to `true`, under `mu`; it keeps the half (no one else needs it) | as above |
| scheduled | a stabilization timer's closure holds `isVnodeCore ok lv` (persistent) | timer goroutine |
| stopped | `stabilize` found `ring.shutdown` set, sent on it, did not reschedule; still registered and served | handlers only |
| abandoned | a failed `Join`'s vnodes: registered (both maps), some successors or none, no timer, never deregistered; the next `Join` registers new vnodes under the same keys, which replaces the TCP transport's entries | handlers only |

The lock `mu` guards `successors`, `finger`, `last_finger`, `predecessor`, `stabilized`, `timer`
(and the slice headers of the first two, never reassigned after `init` but read only under `mu`).
Its invariant (`vnLockInv ok lv γ`): `successors` 8 entries, each nil or `vnodePtr ok`, in the shape
`succShape` (the first nil, or non-nils then nils); `finger` 160 entries, each nil or `vnodePtr ok`;
`0 ≤ last_finger < 160`; `predecessor` nil or `vnodePtr ok`; `ghostVar γ ½ started` with
`started = false → every successor nil`. The ghost flag is what lets the creator's first write keep
the shape: before it, no thread can make a successor non-nil (every writer but the creator needs a
non-nil first successor), but the lock invariant alone does not say so (a `[nil, x, …]` state is
reachable later: `SkipSuccessor` empties the list while `notifySuccessor` is between its RPC and its
write), and the creator writes only a prefix (`Join`: `min(len(succs), 8)` entries; `Create`: 7).

Transitions (all under `mu` but the first three): `Ring.init` allocates; `vn.ring = r`;
`localVnode.init` (genId, Host, makes, then allocates the lock invariant and persists the read-only
fields, then `Register`: publication); `setLocalSuccessors` / `Join`'s loop (start); `schedule`
(timer); `stabilize` (timer := nil; shutdown check, outside `mu`); `checkNewSuccessor`
(`firstSuccessor`, `dropFirstSuccessor`, the conditional insert); `notifySuccessor` (writes 1..m);
`fixFingerTable` (reads `last_finger`, writes `finger[last..]`, `last_finger`); `checkPredecessor`
(conditional clear); RPCs `GetPredecessor`, `Notify` (conditional `predecessor` update, copy out),
`FindSuccessors` (copies out), `ClearPredecessor`, `SkipSuccessor` (shift with `known`); `leave`
(reads). Each RPC result handed out is a copy, its entries `vnodePtr ok` or nil.

### 1.3 `*Ring` `r`

| row | parts | holder |
|---|---|---|
| zero | `r ↦ zero` | `Create`/`Join` |
| shared | `isRingShared ok r` (persistent): `config ↦□ cfg`, `cfg ↦□ cv` (`cfgOk`, `hashBits` 160), `transport ↦□` the `*LocalTransport` `lt` (`isLocalTr ok r lt t`), `isMutex r.mu (ringMuInv r)` | from `Ring.init`'s first `Register` on: every vnode's methods (timers, handlers, `Lookup`) |
| initialized | `r.vnodes ↦ vsl`, `vsl ↦* lvs` still owned (`sort.Sort` swaps them after the vnodes are published) | `Create`/`Join` |
| ring | `isRing ok r` (persistent): shared, `vnodes ↦□`, `vsl ↦*□ lvs`, 8 `vnLocal ok r`, the transport's `remote` `isTCP ok` | the caller of `Create`/`Join` (chordnet), every `Lookup`/`Leave` |

`ring.mu` guards `shutdown` (`ringMuInv`: nil, or a channel `isChanBag` of booleans with no
content). `stopVnodes` (`Leave`) makes the channel and receives `NumVnodes` times; each vnode's
stabilization chain sends once and stops. A second `Leave` makes a new channel no one sends on and
blocks for good (partial correctness allows it). `delegateCh` is never read (no delegate, `cfgOk`).
`config.hashBits` is written by `Create`/`Join` before `init` (160: SHA-1's `Size` times 8).

### 1.4 `*LocalTransport` `lt` (one per ring)

| row | parts | holder |
|---|---|---|
| owned | `lt ↦ {remote := trans, local := m}`, `m ↦$ ∅` | `InitLocalTransport` |
| published | `isLocalTr ok r lt t`: `remote ↦□ tcpTransportVal t` with `isTCPOut ok t`, `local ↦□ m`, `isRWMutexGuard lt.lock (ltLockP ok r lt m)` | `isRingShared ok r` |

`ltLockP ok r lt m q` (fractional): `lt.host ↦{q}`, `m ↦${q} mv`, every entry `rpcEntry`: a
read-only `*localRPC{&lv.Vnode, lv}` with `vnLocal ok r lv γ` (a vnode of the same ring: no
recursion, the ring's own predicate is the caller's). `Register` adds under the write lock;
`Deregister` is never called; `get`/`ListVnodes` read under the read lock.

### 1.5 `*TCPTransport` `t`

| row | parts | holder |
|---|---|---|
| owned | `t ↦ {sock, timeout, maxIdle, local, inbound, pool}` | `InitTCPTransport` |
| published | `isTCP ok t` = `isTCPOut ok t ∗ isTCPIn ok t` (persistent) | the listener goroutine, the reaper, each `LocalTransport` of a ring over it, chordnet |

`isTCPOut ok t`: the read-only fields, `inv (∃ x, t.shutdown ↦ x)` (atomic, never set by chordnet:
`Shutdown` is not called), `isMutex t.poolLock (poolInv ok t)`, `chordNet ok`.
`isTCPIn ok t`: `local ↦□ lm`, `inbound ↦□ im`, `isRWMutexGuard t.lock (tcpLockP ok lm im)`:
`lm`'s entries `tcpEntry` (a read-only `*localRPC{&lv.Vnode, lv}` with `isVnodeCore ok lv`), `im`
any set of connections. `Register` (through `LocalTransport.Register`) adds or replaces under the
write lock; `listen` adds to `inbound`, `handleConn`'s defer deletes.

### 1.6 `*tcpOutConn` `o` (a pooled connection)

| row | parts | holder |
|---|---|---|
| dialed | `o ↦ {host, sock, used}`, `connAt sock cn false host`, `sendTok cn false (reqProto ok) []`, `recvTok cn false (repProto ok) []` | `getConn`'s caller |
| at a boundary (`pooledConn ok host o`) | as dialed, with `frames qs` written and `frames rs` read, `|qs| = |rs|`, every `q` `reqOk` and bounded, every `r` bounded | the pool (`poolInv`) or a borrower |
| in flight | wrote `q` (`frames (qs ++ [q])`), reading its reply | `call`'s goroutine (outlives a timed-out `call`) |
| returned | read reply `r` with `repFor ok q r` (`repProto`'s pairing: `sentLb` of the acceptor's requests against our `sendTok`, `frames_prefix_inv`, `encReq_inj`) | the pool again (`returnConn`) |
| dead | closed (write or read error, `getConn`'s probe error, `reapOnce`); its tokens dropped | nobody |

`poolInv ok t`: `t.pool ↦ pm`, `pm ↦$ mv`, for each host a slice `sl ↦* cs` with its capacity
(`ownSliceCap`: `getConn` pops with `list[:len-1]`, `returnConn` appends), each `o` of `cs`
`pooledConn ok host o`. A stale pointer to `o` stays in the popped capacity cell; nobody reads it.
`call`'s channels `respChan`/`errChan` (buffered, 1): the goroutine sends exactly once on one of them;
`call` receives from one, or times out and drops both.

## 2. Hub requests and gaps found (also in `notes/hub-requests.md`)

- **H1, `RWMutex` read locks.** `LocalTransport.lock` and `TCPTransport.lock` are `sync.RWMutex`es whose
  `RLock` callers are unboundedly many threads (stabilization timers, one handler goroutine per inbound
  connection, the main thread's `Lookup`/`Join`/`Leave`). Perennial's `RLock` takes a reader token, of
  which a lock has `2^30 - 1` (Go's `rwmutexMaxReaders`: past it real Go's counters break); thread
  tokens pay for them only under `threadBound GF ≤ 2^30`, and neither the statement (no thread bound)
  nor `time.AfterFunc`'s spec (no thread token for the timer's goroutine) nor the frozen specs (no
  `threadTok`) supply them. The proofs take the reader token from one marked `sorry`
  (`Api.lean`, `rwReaderTok_H1`). Proposed: the fork's `LocalTransport.lock` and
  `TCPTransport.lock` become `sync.Mutex` (`RLock`/`RUnlock` become `Lock`/`Unlock`), which needs no
  token, keeps every frozen statement, and changes only contention.

## 3. Library gaps (met so far)

- `crypto/sha1`: `sha1.New`, the digest's `Size` and its `Sum` method have no spec in Perennial
  (which proves `Write`, `checkSum`, the package's `Sum`). Specs here, `Chord/Spec/crypto/sha1/`
  (to move to Perennial): `New` (proved, over `Reset`), `digest.Size` (proved), `digest.Sum`
  (stated; its proof is a `sorry`: `checkSum` on the copy, `boring.Unreachable`, the array sliced
  and appended). `Create`/`Join` use `New`/`Size`, `Lookup` `New`/`Write`/`Sum`.
- `errors.New`: Perennial's `wp_New` gives no `fmt.argOk`; `Chord/Spec/errors/NewOk.lean` (proved over
  Perennial's code) states `errors.New` with `fmt.argOk (.ok err)` (the decoder's `getError`).
- The clock: `time.Now` (`getConn`, `returnConn`), `time.After` (`call`) are specs over the clock
  extension; `chordnet/Link.lean`'s section has no clock instances, so the transport's linked results
  reach the cross-package ones through a marked `sorry` (`wp_TCPTransport_call`, H3).
- `encoding/binary.Write` of a `uint16` into a `hash.Hash` (`genId`): no spec.
- `net.TCPListener.AcceptTCP`: no spec in `Net/Spec/net/` (the listener goroutine). Closed 2026-12-12
  (H5 applied: translated, specified and proved in `Net/`).
- `getConn`'s `out.sock.Read(nil)` probe: `Conn.Read.specLc` covers it (`n = 0`, no byte read; its
  credit strips the receive token's later).

## 4. Internal statement changes, unfolds

- The wire's parsing laws (`Wire.lean`, section "Parsing"): `frames_prefix_inv`, its reader's form
  `frames_snoc_prefix_inv` (whole frames then one more frame), `encReq_inj` (with `encReq_app_inj`),
  `encRep_inj`. The plan's `encRep_inj` "on bounded messages" is false across reply kinds
  (`.none (some "")` and `.bool true none` have the same body; `.vnode none e` and `.bool false e`
  too): it is stated for replies of one kind (`Rep.kind`), and the dialer never needs more (it
  reads the reply at its request's kind, and `repProto`'s pairing goes through `encReq_inj` and the
  bodies, not through the replies' injectivity).
- `isTCP`/`isRing` gained the instance arguments `go_gctx`, `sem` (their bodies use the sync
  predicates); their explicit parameters and persistence instances are unchanged, and every frozen
  file builds unchanged. `tcpTransportVal` moved above the slots (text unchanged).
- `vnLocalG ok r lv γ` (2026-12-12): `vnLocal` with its ghost flag explicit (`vnLocal := ∃ γ,
  vnLocalG`), so that `Ring.init`'s spec can hand the creator the other half of each flag.
- `Defs.lean` (the internal vocabulary): `errOk e` (an error `fmt` can format under `%s`:
  `fmt.argOk`; `errOk_argsOk_s` gives `Errorf("... %s", err)`'s `argsOk`), `vnPrefix ok ps`
  (non-nils, each `ok`, then nils: `localVnode.FindSuccessors`'s answer; `nilsuffix_dropLast` and
  `nilsuffix_last_nonnull` are `Lookup`'s trim loop), `succFill news j` and its laws (`Join`'s
  copy of the remote successors), `vnodePtrs_nonnull`, `succFill_opt`.

## 5. The internal specs and where the proofs are (2026-12-12)

Proved (no `sorry` of their own): `DefaultConfig`, `Create`, `Join`, `Ring.Lookup`, `Ring.Leave`;
`sha1.New`, `digest.Size`. Each over its callees' specs (hypotheses of `wp_proof`, linked in
`Link.lean`, hand-written: `etc/gen-link.py` has no chord mode).

Stated, proof `sorry` (one spec file each under `Chord/Spec/github_com/armon/go_chord/`):
`Ring.init` (gives the shared part, the config read-only, the vnodes with the creator's flag
halves), `Ring.setLocalSuccessors`, `Ring.schedule`, `Ring.nearestVnode`, `Ring.stopVnodes`,
`Ring.stopDelegate`, `localVnode.FindSuccessors` (answer: `vnPrefix`), `localVnode.stabilize`,
`localVnode.leave`, `mergeErrors`, `TCPTransport.ListVnodes`, `TCPTransport.FindSuccessors`,
`nearestVnodeToKey`; `digest.Sum`. Left whole: `InitTCPTransport` (top function, not started:
needs `net.Listen.spec_addrOk` with `listen_au`, the `*TCPListener` assertion, `init_Mutex` for
`poolLock`, `init_RWMutex` for `lock` (whose `tcpLockP` must be shown `Fractional`: the maps'
agreement), an invariant for `shutdown`, and specs for the goroutines `listen` and `reapOld`).

Design points the proofs fixed:
- `Join` copies the remote successors under the vnode's lock while the flag is `false` (so the
  successors are all nil: `eq_replicate_null`), then sets the flag (`ghostVar_update_halves`); the
  successors are then `succFill news (len news)`, in `succShape` (`succFill_shape`).
- `Lookup`'s answer: `FindSuccessors` returns non-nils then nils; the trim keeps the non-nils.

## 6. The transport (2026-12-12, second session)

Proved, each over its callees' specs: the codec (`putInt`, `putBytes`, `putString`, `putVnode` over
`marshal`'s writes; `newDecoder` and the decoder's `getInt`, `getBytes`, `getString`, `getBool`,
`getVnode`, `getVnodes`, `getError`, `done`), the frames (`readFull`, `readFrame`, `writeFrame`, after
`lib/remote`'s, over net's `Read`/`Write`), the pool (`getConn`, `returnConn`, `setupConn`), `call`,
`callVnodes`, the RPC clients `FindSuccessors` and `ListVnodes`, and `InitTCPTransport` (over `listen`
and `reapOld`, still `sorry`). `NetErr.lean` (defs): the errors the transport returns are `errOk`
(`errDecode`, `io.EOF`, net's `*OpError`s, a failed dial's, `fmt.Errorf`'s); `close_true`,
`sockopt_true`, `dial_chord` (the net updates, outcomes dropped).

Design points:
- `pooledConn ok host o`: the connection's tokens at a request boundary, as many replies read as
  requests written (`qs`, `rs`, each fitting a frame). `call`'s goroutine owns it: `writeFrame` (its
  premise `□ (⌜len ≤ frameMax⌝ -∗ P cn (W0 ++ frame bd))`: `reqProto` holds of `qs ++ [rq]`, the
  bound from `writeFrame`'s own check), `readFrame` (`recvTokL`; a credit makes it `recvTok`),
  `reply_pairs` (the frame read answers `rq`), `returnConn` with `qs ++ [rq]`, `rs ++ [r]`. On an error
  the goroutine closes the connection and drops its tokens.
- `call`'s two channels are Perennial futures (one promise each: the reply's contract is
  `∃ r, sl ↦* encRep r ∗ ⌜repFor ok rq r ∧ ...⌝`, the error's `⌜e ≠ nil⌝ ∗ errOk e`); the `select`'s
  clauses share the three credits (a conjunction). The goroutine outlives a timeout harmlessly.
- `writeFrame` refuses a body over `maxFrame` itself (`errDecode`), so `call`'s callers need no bound
  on the request (the premise `(encReq rq).length ≤ frameMax` was dropped from `call`/`callVnodes`).
- H2: the encoders need the `ok` vnodes small (`okSmall`, in `isTCPOut`), a marked `sorry`
  (`okSmall_H2`) until the frozen statement carries it.

Also proved (2026-12-12, later): `mergeErrors` (`errOk_argsOk_ss`: two `%s`), `nearestVnodeToKey` and
`Ring.nearestVnode` (over `bytes.Compare`), `Ring.stopDelegate` (no delegate), `Ring.stopVnodes`
(`shutChOk` is `isChanBag γ sd (fun _ => True)`'s body: `shutChOk_bag`), `Ring.setLocalSuccessors`
(over a new spec `min`, the package's own `min(a, b int)`: the flag halves agree on `false`, so the
successors are nil; the 7 others are written in ring order, `(idx+i+1) % 8` decided over `Fin 8 × Fin 7`;
the flag turns `true`), `Ring.schedule` (over a new spec `localVnode.schedule`).

Left on the goal path (2026-12-12, build of `chordnet.TopLevelRobustness` and `go_chord.Link`: 12):
- `digest.Sum` (library: `crypto/sha1`'s digest `Sum`, `Chord/Proof/crypto/sha1/digest__Sum.lean`);
- `rwReaderTok_H1` (H1), `okSmall_H2` (H2), `wp_TCPTransport_call` in `Link.lean` (H3: proved as
  `wp_TCPTransport_call_clock`, waiting for clock instances in `chordnet/Link.lean`);
- `Ring.init`: needs `InitLocalTransport`, `localVnode.init` (`genId`: `encoding/binary.Write` into a
  `hash.Hash`, no spec; `digest.Sum`; the transport's `Register`) and `sort.Sort(r)` over the ring's
  `Len`/`Less`/`Swap`;
- `localVnode.schedule` and `localVnode.stabilize`: mutually recursive through the timer
  (`schedule` arms `time.AfterFunc(..., vn.stabilize)`, `stabilize` ends with `defer vn.schedule()`):
  prove both in one linking lemma by Löb induction (the timer's callback runs under a later), with
  `stabilize`'s rounds (`checkNewSuccessor`, `notifySuccessor`, `fixFingerTable`,
  `checkPredecessor`) over the transport's RPC clients;
- `localVnode.FindSuccessors`, `localVnode.leave`;
- `TCPTransport.listen` (accept, `setupConn`, the inbound map under `lock`, `handleConn`: the
  server's dispatch and `repProto`'s writer side) and `reapOld` (`reapOnce`: a range over the pool map
  that rewrites its entries, `time.Since`, `time.Sleep`);
- `chordnet`'s `Node.lean` (not go-chord's).

## 7. Round 2 (2026-12-12, third session): H1 repaired, the server side, the vnode RPCs, `Ring.init`

- **H1 applied** (`rwPool`): `LocalTransport.lock` and `TCPTransport.lock` carry a reader thread pool
  (`threadPool.isThreadPool n γ (ownRWMutex …)`, `Perennial.Proof.sync.RWMutexThreads`): a reader
  borrows a slot with its own `threadTok` and gives it back at `RUnlock`; writers go through
  `wp_Lock_guard_of`. `rwReaderTok_H1` is gone. Every spec whose body takes a read lock takes and
  returns `threadTok`. `time.AfterFunc`'s callback gets its token from a local spec
  (`Chord/Spec/time/AfterFuncTok.lean`, `specTok`, proved over Perennial's `when`/`newTimer`).
- **Löb designs.** `stabilize`/`schedule`: `scheduleI` (iprop form) and `stabilize.specL : ⊢ ▷ I -∗
  triple`; `Link.lean` closes it (`scheduleI_holds`). `FindSuccessors`: `FindSuccessorsI` and
  `specS`, `wp_proof (h : specS) : spec`; its error disjunct says `sl = slice.nil` (both error
  returns are `return nil, …`: `handleConn` trims the slice either way).
- **`errOk` redefined** (`Defs.lean`): nil, or a value with an `Error()` method (`fmt.stringMethodSpec`)
  and no `Format`: what `putError`/`handleConn` call. `errOk_argOk` gives `fmt.argOk`;
  `errors.NewOk`'s post is that form (`errOk_of_newOk`).
- **The server's pairing** (`ServerDefs.lean`): `server_read` (the frame read is `encReq q` of an
  `reqOk` request, and the peer's `sentLb` covers `qs ++ [q]`), `server_reply` (`repProto` of
  `rs ++ [r]` when `repFor ok q r`), `encReq_tag_args`, the pointer lists as vnode lists
  (`optPtrs_is`, `ptrs_is`), the encoding bounds (`encVnode_small`, `encVnodes_small`: at most
  `24 + 2^21` bytes a vnode under `okSmall`), `take_prefix` (`trimSlice` of a `vnPrefix` list).
- **`handleConn` proved** but its `tcpListReq` case (H4: no count of the registered vnodes, which
  `putVnodes`' `2^62` premise needs). The loop invariant: the two tokens at `qs`/`rs` with
  `Forall₂ repFor`; each case returns its reply (or `returnVal` for a nil `Notify` target) through a
  `wp_wand` around the switch; failures run the deferred cleanup (`defer_tac`: `inbound`'s delete
  under the write lock, `Close`).
- **Also proved:** `reapOld`/`reapOnce`; the server helpers (`putBool`, `putError`, `putVnodes`,
  `trimSlice`, `notFound`, `TCPTransport.get`/`lookup`); the TCP clients `Ping`, `GetPredecessor`,
  `Notify`, `callNone`, `ClearPredecessor`, `SkipSuccessor`; `LocalTransport.get` and its dispatch;
  `localVnode.GetPredecessor`/`Notify`/`ClearPredecessor`/`SkipSuccessor` (`SuccLemmas.lean`),
  `Ring.invokeDelegate`; `Ring.init` with `InitLocalTransport`, `localVnode.init`, the `Register`s,
  `Vnode.String` (premise: id below `2^62` bytes, `fmt`'s `%x`), `Ring.Len`/`Less`/`Swap`.
- **Spec changes (internal):** `notFound`, `TCPTransport.get`/`lookup` take `okSmall`;
  `localVnode.FindSuccessors` answers at most 8; `Vnode.String`'s length premise.

Library gaps added: `net.TCPListener.AcceptTCP` (no model in `Net/Code/net.lean`: in the method set
only), so `TCPTransport.listen` stays a `sorry`; `encoding/binary.Write` (`genId`); `math/rand.Float64`
(`randStabilize`); `log.Printf`'s `argsOk` (a local `log.PrintfOk`); `errors.New`'s method spec
(`NewOk`). Go bugs found: none.

**A defect of our own invariant, fixed (2026-12-12): `vnLockInv`'s `started` flag was not monotone.**
`notifySuccessor` reads a non-nil `succ` in one critical section (`firstSuccessor`) and writes
non-nil successors in a later one; between them the old invariant (`ghostVar γ half started`) let
the creator's half set `started` back to `false`. Go never resets the flag (no Go bug). Now the
flag is Perennial's `dghostVar`: the invariant holds `dghostVar γ (if started then .discard else
.own half) started`, the creator `dghostVar γ (.own half) false`; `Join`/`setLocalSuccessors`
update both halves to `true` and persist the invariant's (`dghostVar_persist`). `firstSuccessor`
(spec now over `vnLocalG ok r lv γ`) returns, for a non-nil successor, the witness
`dghostVar γ .discard true` (`flag_witness`, `SuccShift.lean`), which `notifySuccessor` agrees
against its second section's flag. `notifySuccessor_started_false` is gone.

**The full path's build (2026-12-12, after H4): 2 `sorry` declarations** under
`chordnet.TopLevelRobustness` (it builds, rc=0; `#print axioms chord_robust`: `propext`, `sorryAx`,
`Classical.choice`, `Quot.sound`), both go-chord leaves whose calls are stuck under the current
translation, not merely unproved:
- `TCPTransport.listen`: `net.TCPListener.AcceptTCP` is not translated in `Net/` (hub request H5);
- `randStabilize`: `math/rand.Float64` is not translated in Perennial (`notes/perennial-changes.md`).
Closed since round 2's count: `handleConn`'s `tcpListReq` (H4 applied: `tcpLockP`'s keys are `vnKey`s
of `ok` vnodes, `okFew` bounds them), `genId` (`encoding/binary.Write`'s fast path for a `uint16`
into the SHA-1 digest, local specs in `Chord/Spec/encoding/binary/`; `chordId_eq_sha1_be16`).

**The full path's build (2026-12-12, after H5): 1 `sorry` declaration** under
`chordnet.TopLevelRobustness` (it builds; `go_chord.Link` builds; `#print axioms chord_robust`:
`propext`, `sorryAx`, `Classical.choice`, `Quot.sound`): `randStabilize` (`math/rand.Float64` not
translated; on hold by the user's decision, no Perennial or fork change proposed). Closed:
`TCPTransport.listen` (H5: `AcceptTCP` translated in `Net/`, `net.TCPListener.AcceptTCP.spec` and its
proof; the loop keeps `netLis l a true`, each accepted connection's `connEnd` comes from `accept_au`
over `chordAddr ok a`, `inbound` is written under the write lock, and `handleConn` runs on a fresh
thread token, `wp_fork_tok`). A note for proofs: `wp_for H` runs `iNamed H`, which unfolds a sealed
ghost predicate such as `netLis` past refolding; `wp_for` (the whole context) keeps it.

**The full path's build (2026-12-12, after Q5): no `sorry`.** `randStabilize` rewritten in the fork
over `rand.Int63n` (plan §5, Q5) and proved over Perennial's `math.rand.Int63n.spec`; `#print axioms
chord_robust`: `propext`, `Classical.choice`, `Quot.sound`.
