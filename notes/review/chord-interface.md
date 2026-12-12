# Review: chord phase 2 interface (commit bd2cf6b3445)

Reviewer: a fresh agent, read-only (no build). Criteria: `.claude/skills/dsverify/{PRINCIPLES,SPEC-FIRST(Review),HUBS,NET}.md`,
`.claude/skills/spec/PRINCIPLES.md`. Scope: `notes/chord-plain-plan.md` §§1-6. I read §7 only after writing
the findings; the comparison is at the end.

Targets: `Wire.lean`, `Api.lean` (reqProto, repProto, chordAddr, chordNet, vnodePtr, cfgOk, the sealed
isTCP/isRing), the six go-chord specs, the hub (`DeployDefs`, `Start`, `ProgsLinked`, `TopLevelRobustness`,
`Spec/.../chordnet/Node.lean`). Go: `examples/dsverify/chord/*.go`, `examples/chordnet/chordnet.go`.

## Findings

### 1. requirement: `repProto` does not bound the requests it pairs with, so a dialer cannot show that the reply it reads answers the request it sent

`Api.lean:82-87`. `repProto ok cn bs` gives `∃ R qs rs, sentLb cn false R ∗ ⌜frames (qs.map encReq) <+: R ∧ … ∧
Forall₂ (repFor ok) (qs.take rs.length) rs ∧ ∀ r ∈ rs, (encRep r).length ≤ frameMax⌝`. The replies `rs` have a
length bound; the requests `qs` do not.

The dialer (`TCPTransport.call` and its decoders, `net.go:162-301`) has `sendTok cn false (reqProto ok) W`, with
`W = frames (myqs.map encReq)`, every body at most `frameMax`. From the reply's `□ repProto` and
`sendTok_sentLb_prefix` it gets `frames (qs.map encReq) <+: frames (myqs.map encReq)`. To conclude `qs[k] = myqs[k]`
(so that the reply it reads, of index `k = |myqs| - 1`, answers its own request) it has to parse frames. A frame's
header is `u64Le (W64 len)`, which wraps: a `q` whose encoding is `2^64 + |m|` bytes long has the same header as an
`m` of `|m|` bytes. A `.list h` request with `|h| ≈ 2^64` can make the two streams agree byte for byte. `W` is a
ghost list with no length bound (connections are reused through the pool without limit). So the parse is not
unique in the logic, and the pairing lemma (`frames` prefix-injective, then `encReq` injective) cannot be proved as
stated. The same wrap affects `encReq`'s injectivity (`lp`'s headers) without a bound.

The writer already knows the bound: the server parsed `qs` with `readFrame` (`codec.go:197-199` rejects
`n > maxFrame`), out of a stream that meets `reqProto`, which carries `(encReq q).length ≤ frameMax`.

Caller affected: go-chord's own dialer proof (every RPC: `Ping`, `GetPredecessor`, `Notify`, `FindSuccessors`,
`ListVnodes`, `ClearPredecessor`, `SkipSuccessor`), and through it every `vnodePtr ok` in `Lookup`'s post.

Repair: add `∀ q ∈ qs, (encReq q).length ≤ frameMax` to `repProto`'s pure conjunct. Export, next to `frames` in
`Wire.lean`, the laws both sides need (`frames_prefix_inv`: for bodies all at most `frameMax`,
`frames A <+: frames B → A <+: B`, and with a trailing whole frame; `encReq_inj` and `encRep`'s decoding, under the
bound), so neither side unfolds the encoders. This changes the interface, against §7's "none changes the
interface".

### 2. requirement: the sealed slots `isTCP`/`isRing` are placeholders, and their intended bodies, read against the code, need decisions now

`Api.lean:30-49` (the intended bodies, in prose), `:153`, `:161` (bodies `chordNet ok`). PRINCIPLES, Invariants:
"Written in the interface, in full … A name with a `sorry` body is not a draft", and for an object shared across
threads, "its package writes it in full, with its lifecycle table, before a proof relies on it". The slot is sealed,
so the frozen text survives a change of body. But the review cannot check "strong enough for its hardest step"
against prose, and the prose has the following gaps:

- **Recursion.** As described, `isTCP` holds `local` entries that are `isLocalVnode ok`. A local vnode's methods
  call `vn.ring.transport` (`vnode.go:120, 188, 346`), a `LocalTransport` over the same `TCPTransport`, which needs
  `isTCP`. The `LocalTransport`'s own `local` map (`transport.go:21, 108-119`) dispatches `FindSuccessors` to
  sibling vnodes, which need their ring again. Written literally, the body is a recursive predicate. Repair: split
  `isTCP` into an outbound part (`poolLock`/`pool` and `chordNet`, which is all a vnode's methods need) and a
  dispatch part (`lock`/`local`/`inbound`, which only the listener and handlers need). Make a vnode's lock
  invariant name its ring's read-only fields (`vn.ring ↦□ r`, config, transport) and not the method specs. Prove
  the methods' mutual recursion through `LocalTransport` by Löb induction, not by putting specs into the predicate.
- **Registered vnodes that belong to no running ring.** `Join` registers all 8 vnodes (`ring.init`, `ring.go:252-257`,
  `vnode.go:28`) and can then fail (`chord.go:153-159`), leaving them in the TCP transport's `local` with partial
  successors and no stabilization timer. `Leave` never deregisters (`chord.go:184-197`). chordnet retries `Join`
  in a loop (`chordnet.go:166-175`), so this happens repeatedly. The dispatch invariant must hold such vnodes, so
  `isLocalVnode` must not assume a complete or stabilizing ring (nothing in it about `timer` or `shutdown`).
- **`last_finger < 160` is needed.** `fixFingerTable` indexes `vn.finger[last]` with `last` read from `last_finger`
  (`vnode.go:242-257`). The prose lists `last_finger` without its bound.
- **The `(8, sorted)` conjunct has no reason.** Nothing in safety depends on `r.vnodes` being sorted
  (`nearestVnode`, `ring.go:280-288`, works on any order), and proving it needs `sort.Sort`'s spec. Drop it
  ("No constant or conjunct whose reason you do not know").
- **The `successors` shape is right and needed.** "When the first is not nil, no nil before a non-nil" holds
  through `Join` (`chord.go:162-168`), `checkNewSuccessor`'s insert (`vnode.go:160-165`), `dropFirstSuccessor`
  (`:101-108`), `notifySuccessor` (`:200-208`, which writes positions 1 to k with no gap, even when a concurrent
  `SkipSuccessor` has shifted the list) and `SkipSuccessor` (`:424-430`). A nil first successor is absorbing: no
  path sets `successors[0]` from nil after `Join`. This shape is what makes `FindSuccessors`' `succs[:n]` and
  `remain` (`vnode.go:331-362`), after `trimSlice`/`Lookup`'s trim, free of nil, which `repFor`'s `findSuc` case
  and `Lookup`'s post need.
- **`ring.mu`/`shutdown`.** Say who owns the `shutdown` channel's ends: `stopVnodes` creates it and receives
  (`ring.go:301-309`); each vnode's `stabilize` sends once (`vnode.go:59-62`). Also say that `Leave` on a persistent
  `isRing` can be called twice (it then blocks forever, which a partial-correctness WP allows).

Repair: write the bodies now, at least the vnode lock invariant and the TCP pool invariant (which is the core of
`repProto`'s use), with a `LIFECYCLE.md` table (fields, who writes them, under which lock). Keep the slots sealed.

### 3. preference: the hub unfolds go-chord's definitions; add a start law and seal the wire

`Start.lean:42` (`unfold chordNet`) and `:46` (`unfold chordAddr`). chordnet's start opens go-chord's definitions
and names `reqProto`/`repProto` directly (`Start.lean:38-39`). PRINCIPLES: "A client does not unfold … Each unfold
is a missing law". HUBS: a hub names a subsystem through slots.

Repair: in `Api.lean`, add
`chordNet_start (hosts) (hok : ∀ v, ok v → v.host ∈ hosts) : regCtx -∗ [∗list] a ∈ hosts, addrUnset a ={⊤}=∗ chordNet ok`.
`chord_start` then becomes one application, and `reqProto`/`repProto`/`chordAddr`'s bodies become go-chord's
alone. They are used only by go-chord's dialer and server; chordnet never reads the wire. Seal them, or at least
keep them out of every statement outside go-chord, so finding 1's repair and any later wire change touch no hub.

### 4. preference: pure premises as Lean arguments instead of `⌜…⌝` in the precondition

`Create.lean`, `Join.lean`: `GodebugFips140Off → cfgOk cv → ownVnodes ok cv.Hostname' → {{ … }}`. `Ring__Lookup.lean`
and `Node.lean` take `GodebugFips140Off` the same way. PRINCIPLES, Shape: "Pure premises go in the precondition".
chordnet gets `cfgOk` out of `DefaultConfig`'s postcondition, inside Iris, and has to pull it out to the meta
level before it can apply `Create`/`Join`. The FIPS setting is a global fact of the statement, so as a Lean
hypothesis it is defensible. Repair: move `cfgOk cv` and `ownVnodes ok cv.Hostname'` into the precondition as
`⌜…⌝`. Keep `GodebugFips140Off` as a Lean premise, consistent with the statement.

### 5. preference: redundant conjuncts in `repProto`

`Api.lean:85-86`:
- `rs.length ≤ qs.length` follows from `List.Forall₂ (repFor ok) (qs.take rs.length) rs`: `Forall₂` forces equal
  lengths, and `(qs.take rs.length).length = rs.length` only when `rs.length ≤ qs.length`.
- `∃ R, sentLb cn false R ∗ ⌜frames (qs.map encReq) <+: R⌝` is `sentLb cn false (frames (qs.map encReq))`, by
  `sentLb_le`.

Repair: `repProto ok cn bs := ∃ qs rs, sentLb cn false (frames (qs.map encReq)) ∗ ⌜bs = frames (rs.map encRep) ∧
Forall₂ (repFor ok) (qs.take rs.length) rs ∧ (bounds of finding 1)⌝`.

### 6. preference: the machine's share is `chordNet` inline, not a start bundle

`Node.lean` pre, `ProgsLinked.lean` (`nodeShare`), `TopLevelRobustness.lean` (the generation's precondition).
HUBS, "The deployment's start boundary": a sealed bundle per machine kind, produced by the start and consumed by
`main`. Today the share is one persistent fact, so the cost is small. But if go-chord's start ever needs more
(a per-address ghost name, say), `Node.spec`, `nodeShare`, `chord_robust_at`'s `Hsh` and the crash step all change.
Repair (optional): `chord_dist.nodeStartRes d`, sealed, with the one law the Node proof uses (`⊢ chordNet (isDeplVnode d)`
under `d.WF`).

### 7. preference (scope, recorded): `Create`/`Join` fix the transport to the TCP one

`Create.lean`, `Join.lean` pass `tcpTransportVal t`. Go's `Create`/`Join` accept any `Transport`
(`chord.go:117, 130`). That is fine as a scope restriction, since chordnet only uses TCP, but the specs' headers
should say it is one (implementation independence).

## Uncertain (proof risks I could not check without building, not interface findings)

- `TCPTransport.listen` calls `TCPListener.AcceptTCP` (`net.go:367`). `Net/Spec/net/` has `Listener.Accept` but no
  `AcceptTCP` spec. `InitTCPTransport`'s proof needs one, added to `Net/` (one spec per function).
- `getConn`'s liveness probe `out.sock.Read(nil)` (`net.go:116`): in Go, a zero-length read returns `(0, nil)`
  without a syscall (internal/poll's `FD.Read`), so the probe never sees a dead peer. The model's `ReadOutcome`
  for a zero-length buffer must admit `(0, nil)` (and may also admit errors). If it does not, the net model is
  narrower than Go here. This does not affect the interface (a dead pooled connection only makes the call fail).
- A vnode whose only successor sends `SkipSuccessor` keeps a nil first successor for good (`vnode.go:424-430`; no
  path sets it again). This is liveness only: its lookups always error, and `LookupOk` checks only answers without
  an error. It is close to `issues/go-chord-joining-node-panic.md`'s "a vnode left without successors"; the author
  may want to note it in that file or a `nonissues/` entry.

## Checked and found sound

- **reqProto, writable by every dialer.** Each request names only `ok` vnodes or none:
  - `Ping`/`GetPredecessor`/`FindSuccessors` targets come from successors, fingers or predecessor (the lock
    invariant), from `GetPredecessor` replies (`optOk`), or from `ListVnodes` replies (`someOk`, `chord.go:150`).
  - `Notify`/`ClearPredecessor`/`SkipSuccessor`'s `self` is the node's own vnode (`ownVnodes`).
  - `.list` names no vnode.

  One frame is one `Write` (`codec.go:210-218`). An oversized body is refused before any byte is written, so the
  `frameMax` conjunct is free. After a failed write or read the connection is closed and never written again
  (`net.go:175-186`), so `W0` is always whole frames.
- **repProto, writable by every handler.** Each reply has its request's kind, including the error replies
  (`notFound`: `putVnodes(nil, nil)`, `putBool(false)`, `putError(nil, …)`, `net.go:439-549`). The vnodes are `ok`:
  - `list`: entries of `local`, all own vnodes;
  - `getPred`: the predecessor;
  - `notify`: the copied successors, nil allowed;
  - `findSuc`: no nil (the successors' shape, finding 2) and at most `n` (`vnode.go:321` refuses `n < 1` or
    `n > 8`; forwarded answers satisfy `repFor` with the same `n`; every error path returns nil).

  The server answers one request per loop iteration, or returns: on a decode error (unreachable under `reqProto`
  but harmless), a nil `Notify` target, or a failed write. Each of those leaves what it wrote a prefix of whole
  replies. It holds `sentLb cn false` of the requests it read (`recvTok_sentLb`). The `repFor` docstring's claim
  about counts is true.
- **The pool's request boundary.** A pooled connection is owned by one `call` goroutine from `getConn` until
  `returnConn`. It is returned only after one whole reply to one whole request (`net.go:173-191`). A timed-out
  call's goroutine keeps the connection and its tokens and returns it at a boundary, or closes it.
  `respChan`/`errChan` have capacity 1, so it never blocks. `reapOnce` closes only connections in the pool, under
  `poolLock`. `Shutdown` is never called.
- **Lookup's post is true and sufficient for `LookupOk`.** `n > 8` or `n < 1` is an error (`chord.go:209`,
  `vnode.go:321`); every answer path gives at most `n` non-nil `ok` vnodes (finding 2's shape plus `repFor`); the
  trailing-nil trim and the empty check (`chord.go:228-233`) give `1 ≤ len`. The slices are fresh copies or
  decoded, so `↦*□` holds, and vnode structs are read-only once registered or decoded. `isDeplVnode` matches
  `IsVnode` (`chordnet.go:113-125`; hosts are distinct). `chordId` matches `genId` (`vnode.go:40-49`:
  `binary.BigEndian` `uint16`) and `VnodeId` (`chordnet.go:91-96`). `LookupOk`'s length bounds follow from
  `1 ≤ |ps| ≤ sint.nat n` with `n ∈ [1, 8]`.
- **chordnet can establish every precondition:**
  - `chordAddr ok d.Nodes[i]` and `chordAddr ok d.Nodes[j]` from `chordNet_addr` and `ownVnodes_depl` (index 0);
  - `ownVnodes ok d.Nodes[i]` from `ownVnodes_depl`;
  - `cfgOk` from `DefaultConfig` (`chordnet.Config` only stores `StabilizeMin`/`Max`);
  - a fresh `c ↦ cv` per `Create`/`Join` attempt (`chordnet.go:163, 169`), so `Join`'s error post rightly returns
    nothing;
  - `isTCP` persistent for repeated `Join` after `Leave`.
- **`cfgOk`'s conjuncts are all needed.** `NumVnodes` 8 matches `ownVnodes`' `idx < 8`. `NumSuccessors` 8: at 0,
  `successors[0]` and `max_succ-1` panic. `HashFunc` SHA-1 gives the ids. `Delegate` nil: `invokeDelegate` and
  `stopDelegate` run user code otherwise.
- **No unneeded premise.** The FIPS premise appears exactly on `Create`, `Join` and `Lookup`, which hash;
  `DefaultConfig` only names `sha1.New`, and `Leave` and the handlers do not hash.
- **No spec needs a thread token.** Goroutines and timers are free forks (`wp_fork`, Perennial
  `GooseLang/Lifting.lean:2031`).
- **The disjunctions are not vacuous.** `InitTCPTransport`'s and `Join`'s error sides really happen (listen
  failure; dial, timeout or "no vnodes"); `Create`'s post rightly has no error side (`chord.go:126`).
- **Crash and restart.** Every share is pure or persistent (`chordNet`), so a restarted machine needs nothing new.
  `ok` is keyed by `(id, host)`, not by incarnation, so old vnodes held by other nodes stay `ok`. Rejoining with the
  same ids overwrites the TCP `local` entries (`net.go:305-309`) and makes a fresh `LocalTransport`. Restarted node
  0's new ring is irrelevant to safety. Connection numbers are fresh, so the `sentLb` pairing cannot cross
  incarnations.
- **The hub's proofs** (`chord_start`, `wp_nodeProg`, `chord_robust_at`/`chord_robust`): the non-WF case sets no
  addresses and the share is vacuous; machine `i`'s program matches `machines`.
- **Map keys** (`fmt.Sprintf("%x")`) never bear on safety: any local vnode that answers answers with `ok` vnodes.

## Ranking by need of revision

1. `repProto` (`Api.lean:82`), finding 1, then 5: add the request bound and the `frames`/`encReq` laws; simplify.
2. `isTCP`/`isRing` (`Api.lean:153, 161`), finding 2: write the bodies, split the TCP slot, add the `last_finger`
   bound, drop "sorted".
3. `Start.lean`/`Api.lean`, finding 3: a `chordNet_start` law; seal the wire.
4. `Create`/`Join` specs, findings 4 and 7.
5. `Node.spec`, `ProgsLinked`, `TopLevelRobustness`, finding 6 (optional).
6. `Wire.lean` (apart from finding 1's laws), `DefaultConfig`, `InitTCPTransport`, `Ring.Lookup`, `Ring.Leave`,
   `vnodePtr`, `chordNet`, `cfgOk`, `DeployDefs`: sound as they stand.

## Against §7 (read after the findings)

§7's account matches the code on everything in "Checked and found sound". Two claims do not hold:
- "none changes the interface" (the phase 3 risks): finding 1 changes `repProto`. It is the `repProto` pairing risk
  §7 lists first, but the gap is in the statement, not only in the proof.
- "Their intended bodies are in `Api.lean`'s header": they are prose, with the recursion, the failed-`Join`
  vnodes, the missing `last_finger` bound and the unneeded "sorted" of finding 2.

## Repairs (the main session, 2026-12-12)

The reviewer was a fresh `spec-reviewer` agent, given the criteria, the scope (plan §1-6), the
interface files, the Go code and its caller; not the author's account (§7) until its findings were
written. Its findings and what was done:

- **1 (requirement): applied.** `repProto` bounds the requests it pairs replies with
  (`∀ q ∈ qs, (encReq q).length ≤ frameMax`), and with preference 5 its pairing is
  `sentLb cn false (frames (qs.map encReq))` (no separate `R`), and `rs.length ≤ qs.length` is gone
  (it follows from `Forall₂` on `qs.take rs.length`). The parsing lemmas (`frames_prefix_inv`,
  `encReq_inj`) are the go-chord prover's, in `Wire.lean`.
- **2 (requirement): applied in part, the rest assigned.** The intended bodies in `Api.lean`'s
  header now say: `isTCP` in two parts (outbound, dispatch) for the Löb induction through
  `LocalTransport`; `isLocalVnode` assumes no complete or stabilizing ring (a failed `Join`'s
  leftover vnodes, `Leave` deregistering nothing); `last_finger < 160`; "sorted" dropped; the
  `shutdown` channel's ends. The bodies themselves are not written here: `isTCP`, `isRing` and
  `isLocalVnode` are go-chord's internal slots (only go-chord's functions open them; chordnet and
  the top level pass them through), so by `SPEC-FIRST.md` the go-chord prover writes them, in full,
  first (`LIFECYCLE.md`), before any proof relies on them. The placeholder is debt marked as such.
- **3 (preference): applied.** `chordNet_start` (a law of `Api.lean`) sets the protocols and gives
  `chordNet`; `Start.lean` no longer unfolds `chordNet` or `chordAddr`. `reqProto`/`repProto` stay
  public (go-chord's own proofs use them; sealing would gain nothing outside go-chord now).
- **4 (preference): not applied.** `cfgOk` and `ownVnodes` are pure premises, as Lean arguments like the
  `fips140` premise; the two forms are equivalent, and the specs keep one style.
- **5 (preference): applied** (with 1).
- **6 (preference): not applied.** One persistent fact is the share; a sealed bundle would wrap one
  name.
- **7 (preference): applied.** `Create`'s and `Join`'s headers say the TCP transport is a scope
  restriction of the spec.
- **Proof risks**, added to the plan's §7: `TCPListener.AcceptTCP` has no spec in `Net/Spec/net/`;
  `getConn`'s `Read(nil)` probe returns `(0, nil)` in real Go without a syscall (the model must
  allow it, or the probe's spec says so). The successor-less vnode after `SkipSuccessor` is liveness
  only; not recorded as a finding.

Checked after the repairs: `lake build` of `chordnet.TopLevelRobustness` (`chord_robust`: Lean's three
axioms and `sorryAx`, the same seven `sorry`s).

## Check of the repairs

Reviewer: a fresh agent, read-only (no build), on the diff `bcaa30f7f7e..145a4efed6c -- Chord`, the two
requirement findings only. Lines are at `145a4efed6c`.

### 1. `repProto` (finding 1): ok

- **True of the server.** `handleConn` (`net.go:416-561`) reads one whole frame (`readFrame`, `codec.go:192-206`:
  exactly the header, then exactly `n ≤ maxFrame` bytes, no buffering). It decodes the body, rejecting trailing
  bytes (`d.done()`). It writes one reply frame, or returns without one: on a decode error, an unknown type, a nil
  `Notify` target (`:489-491`), or a failed `writeFrame`. `writeFrame` refuses a body over `maxFrame` before
  writing any byte (`codec.go:211-213`), and the handler then returns (`:558-561`). So nothing is written after a
  missing reply, and the replies stay aligned with the requests. When it writes reply `k`, it has read exactly
  `frames b₀..b_k`, so `recvTok_sentLb` (`Proto.lean:970`) gives `sentLb cn false (frames b₀..b_k)`. The
  bodies come out of a stream that meets `reqProto` up to extension (`recvTok`'s `protoPrefix`), whose requests
  are bounded, and the `b_i` are bounded by `readFrame`'s check. Frame parsing (below) then gives
  `b_i = encReq q_i` with `q_i` bounded and `reqOk`, and `decode ∘ encReq = id` gives the `q_i` the handler acted
  on. Taking `qs = q₀..q_k` (no partial request: the server never replies before a whole frame is read) and
  `rs` its replies so far, `Forall₂ (repFor ok) (qs.take |rs|) rs` holds with `|rs| = |qs|`. Every error reply
  fits `repFor` (`Wire.lean:148-156`: `.bool _ e`, `.vnode none e`, `.vnodes [] e`, `.none e`). Nothing in it is
  too strong for the server.
- **Sufficient for the dialer.** The dialer holds `sendTok cn false (reqProto ok) (frames (myqs.map encReq))`,
  with every body at most `frameMax`. `□ repProto` gives `sentLb cn false (frames (qs.map encReq))`, and
  `sendTok_sentLb_prefix` (`Proto.lean:978`) gives `frames (qs.map encReq) <+: frames (myqs.map encReq)`.
  - **Frame parsing.** For bodies all below `2^64`, `frames A <+: frames B → A <+: B`. By induction: the first
    8 bytes agree, so `W64 |a| = W64 |b|`, so `|a| = |b|` because both are at most `2^20` (`Wire.lean:120`);
    then the bodies agree. This needs the bound on both sides, and the new conjunct (`Api.lean:95`) is exactly
    the missing side.
  - **Prefix of `myqs`.** Encoding is injective on bounded requests: the type word, then `encVnode`/`lp` are
    prefix-free while their lengths are below `2^64`. So `qs <+: myqs`.
  - **The reply answers its request.** The dialer has read `frames (rs'.map encRep)`, with
    `|rs'| = |myqs| = k+1` and bodies at most `maxFrame` (its `readFrame`). By the same parse against `repProto`'s
    `frames (rs.map encRep)` (bounded, `:95`), `rs'` is a prefix of `rs`. `Forall₂` forces
    `k+1 ≤ |rs| ≤ |qs| ≤ |myqs|`, so `qs = myqs`, and `repFor ok myqs[k] rs[k]` holds.
  - Finding 5's simplifications are sound (`sentLb_le`, `Proto.lean:987`; `Forall₂` length).
- **Note, not a finding.** The Repairs section says the parsing lemmas "are the go-chord prover's, in
  `Wire.lean`". `Wire.lean` has no theorem at `145a4efed6c`. They are go-chord-internal, which is fine. But
  they appear nowhere in the plan's phase-3 risks (`notes/chord-plain-plan.md:194-208`, item 1 names "the
  pairing" only). Name `frames_prefix_inv`, the encoders' injectivity and `decode ∘ encode` there.

### 2. The slots: deferral ok, description not ok (three gaps, one false clause)

**The deferral is consistent with the skill.**
- `isTCP`/`isRing` are opened only by go-chord, and chordnet and the top level pass them through, sealed
  (`Api.lean:179, 187`, `@[no_expose]`).
- PRINCIPLES, Invariants: "for the invariant of an object shared across threads … its package writes it in
  full, with its lifecycle table … before a proof relies on it". "Sealed when a hub carries it … so the body can
  change after a freeze".
- SPEC-FIRST, Prove: the prover "designs the lifecycle first … and writes that object's invariant in full".
- The frozen part is the persistence laws (`Api.lean:182, 190`), and the intended bodies keep them: read-only
  fields plus lock invariants.
- The cross-package invariant proper, the wire, is written in full.
- What is missing is the record. The plan's phase-3 risks (`chord-plain-plan.md:194-201`) should list the
  `LIFECYCLE.md` tables as go-chord's first task: `TCPTransport` (pool, inbound), `tcpOutConn`, `LocalTransport`,
  `Ring`, `localVnode`.

**The description is not yet enough to write the bodies from, and one clause is false:**

- **(a) false: "a nil first entry stays nil"** (`Api.lean:49`). A vnode is registered in `vn.init`
  (`vnode.go:28`, inside `ring.init`), with all successors nil (`vnode.go:24`). After that, `setLocalSuccessors`
  (`ring.go:96-101`) and `Join` (`chord.go:162-166`) set `successors[0]` from nil, under `mu`. So the lock
  invariant, which must hold from registration on, cannot carry it. Nothing needs it: the shape alone gives
  `FindSuccessors`' no-nil answers. The plan has the right text ("no nil before a non-nil once the first is
  set", `chord-plain-plan.md:168-169`). Repair: drop the clause, or say "after its ring's `Create`/`Join` has
  assigned it" and keep it out of the invariant.
- **(b) `isLocalVnode` lacks what a vnode's methods read through its ring.** The methods run on handler
  goroutines (`net.go:476, 496, 514, 531, 547`) and timers. Those threads hold only the TCP dispatch's
  `isLocalVnode`, not `isRing`. The methods read:
  - `vn.ring` (`chord.go:82`);
  - the ring's `config`, including `Delegate`/`hashBits` (`vnode.go:42, 194, 241`, `ring.go:107`);
  - its `transport` (`vnode.go:113, 188, 346`);
  - its `mu`/`shutdown` (`stabilize`, `vnode.go:59`, via `shutdownCh`).

  The header puts `ring.mu` guarding `shutdown` in `isRing` only (`Api.lean:45`). Repair: `isLocalVnode lv`
  holds `lv.ring ↦□ r`, `r`'s `config`/`transport`/`delegateCh` read-only (all set before the first `Register`,
  `ring.go:11-14`), and `r.mu`'s invariant. It holds not `r.vnodes`, which `sort.Sort` still permutes after
  registration (`ring.go:17-25`).
- **(c) The `LocalTransport` has no invariant in the description, and the split, read literally, is still
  recursive.**
  - `LocalTransport` is shared across threads: its `lock` guards `host` and `local` (`transport.go:17-22, 147-156`),
    and `get` hands out `obj` (`:36-46`) whose methods are then called.
  - `isRing` gives its transport as "a `LocalTransport` over a `TCPTransport` `isTCP ok`" (`Api.lean:44`), the
    whole of it. If `isLocalVnode` must hold its ring's transport (b), then dispatch → `isLocalVnode` →
    `LocalTransport` → `isTCP` (dispatch) → … is the same cycle as before.
  - The code allows a non-recursive layering. `TCPTransport`'s outbound methods never read `local`
    (`net.go:237-303`). A `LocalTransport` is per ring (`ring.go:13`), and only its own ring's vnodes register in
    it (`vnode.go:28`).
  - Repair, in the header:
    - `vnodeCore r lv`: own `Vnode` read-only and `ok`, `lv.ring ↦□ r`, the `mu` invariant.
    - `ringShared r`: config, transport and `delegateCh` read-only; `r.mu` guarding `shutdown`; the
      `LocalTransport`'s `lock` guarding `host` and `local`, every entry `vnodePtr ok` with `obj` a
      `vnodeCore r`; its `remote` the TCP **outbound** part only.
    - `isLocalVnode lv := ∃ r, vnodeCore r lv ∗ ringShared r`.
    - `isTCP`'s dispatch part holds `isLocalVnode` of its entries, and `isRing r` is `ringShared r`, `isTCP`
      whole, and `r.vnodes ↦*□` (after `init`) of 8 `vnodeCore r`.
    - Löb induction is then needed only for the methods' specs (vnode → `LocalTransport` → sibling vnode), not
      for the definitions.
- **(d) minor.**
  - `TCPTransport.shutdown` is an atomic `int32` (`net.go:31`, stored by `Shutdown` `:314`, loaded `:103, 146,
    420`), not a read-only field as "its fields read-only" (`Api.lean:39`) says. Say: an atomic, any value.
  - A pooled entry also owns its `tcpOutConn`'s fields (`used` is written by the call goroutine before
    `returnConn` takes `poolLock`, `net.go:141`).
  - The pool's "at a request boundary" should say the written and read streams are whole frames of bounded
    requests and replies (`frames (myqs.map encReq)`, `frames (rs.map encRep)`, `|rs| = |myqs|`), which point 1's
    argument needs.

  The rest is true of the code:
  - `last_finger < 160` (`vnode.go:242-257`; `finger` has `hashBits` = 160 entries, `vnode.go:25`);
  - the failed-`Join` leftovers and `Leave` deregistering nothing (`chord.go:153-159, 184-197`);
  - `shutdown`'s ends (`ring.go:66-74`, `vnode.go:59-62`);
  - dropping "sorted".

**`chordNet_start`: ok.** The statement (`Api.lean:130-133`) is `addrs_set_proto` (`Proto.lean:890`) with
`chordAddr`'s protocols and the premise `∀ v, ok v → v.host ∈ addrs`. That premise is all `chordNet`'s
`∀ v, ⌜ok v⌝ -∗ chordAddr ok v.host` needs. Duplicates in `addrs` are excluded by `addrUnset`'s exclusivity, so
no premise is missing. `chord_start` applies it with `hv.1`, which is right: `isDeplVnode d v` starts with
`v.host ∈ d.nodes`, `DeployDefs.lean:36`. Cosmetic:
- `chord_start`'s `hd : d.WF` is now visibly unused.
- `Start.lean:5` still names `reqProto`/`repProto` in its header.
- `Create.lean:7` and `Join.lean:7` lost a period before "The transport is" (`Join.lean`'s line is also
  over-long).

### Ranking
1. The slots' description (`Api.lean:31-54`): (a) false clause, (b), (c); fix before the freeze, as the text the
   go-chord prover writes the bodies from. Record the lifecycle tables as go-chord's first phase-3 task.
2. Point 1's lemma names in the plan's risks (record only).
3. Cosmetics of `Start.lean`, `Create.lean`, `Join.lean`.

## Repairs of the check (the main session, 2026-12-12)

- (a) applied: "a nil first entry stays nil" removed; "once the first is not nil, no nil before a
  non-nil" kept.
- (b), (c) applied: the slots' description is layered (`isTCPOut`, `isVnodeCore`, `isRingShared`,
  `isTCP`, `isRing`): a vnode core holds `vn.ring`'s shared part, read on timer and handler threads;
  the ring's `LocalTransport` has its invariant (`lock` guarding `host` and `local`, entries cores of
  the same ring, `remote` the TCP outbound part only); no slot is recursive.
- (d) applied: `TCPTransport.shutdown` atomic; a pooled entry owns its `tcpOutConn`; "at a request
  boundary" says both directions are whole frames of bounded messages.
- The parsing lemmas and the lifecycle tables are recorded as the go-chord prover's first task (plan §7).
- Cosmetic: `chord_start` lost its unused `d.WF` premise, its header names `chordNet_start`; the
  `Create`/`Join` headers' sentences fixed.
