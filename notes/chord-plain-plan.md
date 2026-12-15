# chord: a new case study (2026-12-11)

Branch `chord-case-study` (worktree `/shared/etcd-grove-chord`), off `origin/lean` `6d8dab1e6d`. The
user asked for armon/go-chord (cloned in `/shared/go-chord`) as another case study, and chose the
property on 2026-12-11: **lookup safety**. It follows the plain-part form of vr, paxos and craq (`Vr/`,
`notes/vr-plain-plan.md`; `Paxos/`, `notes/paxos-plain-plan.md`): a part `Chord/`, goose project
`chord`, the statement `chord_robust`, trust base `etc/tcb-collections/chord.txt`.

## State (2026-12-15): `chord_robust` proved again, on Lean's three axioms only, with the stronger `LookupOk` (order from the key, no repeats: O1, §7, and the fork's ordered successor list, §3); earlier: phase 3 done 2026-12-12, interface frozen with changes H1, H2, H4 (change log, §7); H5 (`AcceptTCP` translated in `Net/`)

No Lean yet. Done on the branch:

- `examples/dsverify/chord/`: go-chord at `725de0d` (2017-01-03, MIT; commit "unmodified"), then four
  fixes, each with its regression test in the package (`fix_*_test.go`) and its finding in `issues/`
  (§3), and our `go.mod` (go-chord predates modules).
- `examples/dsverify/chord/examples/chordnet/`: the self-checking workload (§1) and its tests.

## 1. The workload and what it checks

A deployment `d` is a list of 1 to 1000 node addresses, all valid (`scw.AddrOk`) and distinct, passed
to every machine as a Go value. Every machine runs `chordnet.Node(d, i)`, which returns at once on a
malformed `d` or a bad `i`. Otherwise it:

1. starts a TCP transport at `d.Nodes[i]`;
2. gets a ring: node 0 creates one; every other node joins through a random other node, retrying until
   a join succeeds;
3. runs rounds forever. Each round makes a `Lookup` for 1 to 8 successors of a random key and checks the
   answer with `LookupOk`, panicking if the check fails. Now and then (one round in 200) the round
   instead leaves the ring and joins again.

The configuration is go-chord's default (8 vnodes, 8 successors, SHA-1), with a shorter stabilization
interval; time is not in the theorem.

**`LookupOk`** (when `Lookup` returns no error): the answer has 1 to `n` vnodes, none nil, and each is
a vnode of the deployment: its host is a node's address, and its id is go-chord's id (SHA-1 of the
host, then the index as two big-endian bytes) of one of that host's 8 vnodes. So the theorem says:
under every fault the net extension allows, no Chord node panics, races or gets stuck, and every lookup
answer names real vnodes of the deployment, at most as many as asked for.

**Since 2026-12-15 (O1, §7)** `LookupOk` also checks that the answer's ids increase strictly clockwise
from the key's SHA-1 hash (chordnet's `Before`), so no vnode appears twice. It holds because the fork keeps
each successor list an ordered set, as MIT Chord's location table (`issues/go-chord-lookup-repeats-vnodes`).

**Not checked, on purpose:**
- That the vnodes are the key's true successors. Under faults and churn the ring need not be correct
  (Zave 2017), and nothing makes it correct in bounded time.
- (Until 2026-12-15) That the list is in ring order without repeats. That is false of go-chord under churn: in
  `TestStress` with churn, 254 of 875 answers were out of order or repeated a vnode
  (`nonissues/go-chord-lookup-repeats-vnodes.md`). The user's choice of 2026-12-11 named order as part
  of the check; on this evidence it was dropped (Q4, §5).

Measured (`TestStress`, 5 nodes in one process over loopback, `-race`), after the fixes:
- 20 s without churn: 9474 lookups, all answered, all in order, no race;
- 20 s with churn: 1355 lookups, 1322 answered, all passing `LookupOk`, 493 out of order, no race.

Before the fixes, every run crashed in under a second.

**Phase 1, the fork's rewrites** (Q1, Q2): `codec.go` replaces gob (`marshal`-encoded frames, as
`Paxos/`'s fork; total decoding, tested on every prefix and on random bytes), and `powerOffset` and
`distance` are byte arithmetic (`fix_bigint_test.go`: the same results as upstream's `math/big`
versions on 500,000 random inputs). `TestStress` after them, 20 s, `-race`: without churn 9412
lookups, all answered and passing; with churn 1023 lookups, 926 answered, all passing `LookupOk`,
26 out of order, no race. go-chord's own tests pass without `-race`; with it, `TestLeave` and
`TestTCPLeave` fail as they did before (a race in the test file's `MultiLocalTrans`, and timing).

## 2. The statement (approved by the user 2026-12-12; frozen, tag `chord-statement-frozen`)

`Chord/Spec/github_com/armon/go_chord/examples/chordnet/TopLevelRobustness.lean` (the file to audit; its
definitions in `Chord/Proof/.../chordnet/TopLevelDefs.lean`):

```lean
def chord_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [chordnet_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
    (d : chord_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads bound : Nat),
    crypto.fips140.GodebugFips140Off →
    Robustness.Robust (chord_dist.machines d σ) [] g threads bound
```

- Every node machine is in `crashing`, none in `stable` (Q3). A restarted machine reruns `Node(d, i)` as
  a fresh process: the same vnode ids, while the others may still hold its old vnodes; a restarted
  node 0 creates a new ring (a fresh process cannot know it restarted). Safety does not depend on it.
- No step or thread bound (every `bound`, every `threads`), unlike vr's and paxos's `remoteStepBound`,
  which is remote's clock; chordnet does not use remote. If a proof needs a step bound (a counter that
  could wrap), the statement would take one, with the user's agreement.
- One premise, Perennial's `GodebugFips140Off` (QuePaxa takes it too): go-chord's ids are SHA-1, and
  under `GODEBUG=fips140=only` `crypto/sha1` panics, really and in the model.

## 3. Findings and the fork's fixes

| finding | blocks | fix (fork commit) |
|---|---|---|
| `issues/go-chord-join-starting-node-panic`: joining through a node that is still starting crashes it (`trimSlice` reads index -1) | yes | `trimSlice` stops at 0 |
| `issues/go-chord-tcp-ping-misdispatched`: a Ping on a reused connection runs as the previous request; it reads a live vnode as dead, or crashes the server. gob omits the zero `ReqType`, and the header is decoded into a reused value; upstream #9 patched one symptom | yes | a fresh header per request |
| `issues/go-chord-joining-node-panic`: a lookup reaching a joining vnode dereferences its nil successor; also stabilization's `panic("Node has no successor!")`, and `Lookup`'s `[-1]` on an empty answer | yes | errors instead |
| `issues/go-chord-vnode-state-data-race`: vnode state read and written by timers, RPC handlers and `Lookup`'s caller with no lock (upstream #13, closed unfixed); `Lookup` returns the live successor slice | yes | a mutex per vnode, never held across an RPC; copies out; conditional updates after RPCs |
| `issues/go-chord-lookup-repeats-vnodes`: out-of-order and repeated vnodes when calls fail, no churn needed | yes | the successor list an ordered set, as MIT Chord's location table (O1, §7) |
| `issues/go-chord-rejoin-no-successor`: a vnode that rejoins under the same id can be told its successor is itself, and is stuck (liveness) | no | `Join` falls back to the existing host's vnodes |
| `nonissues/go-chord-loopy-ring`: after faults, a ring winding twice that stabilization does not repair (liveness) | no | none |
| `nonissues/go-chord-all-successors-dead`: a vnode whose known successors all died keeps the last forever (liveness) | no | none |
| `nonissues/go-chord-gob-error-replies-dropped`: every error reply fails to encode (gob, the `error` interface) and closes the connection | no | none yet (Q1) |

The fork's own tests pass (`go test -vet=off .`). One of them, `TestVnodeCheckNewSuccAlivePanic`,
expected the removed panic and now expects an error. `TestTCPLeave`'s 20 ms timeouts flake under
`-race`, as they do without the fixes.

## 4. What the translation needs

go-chord imports `bytes`, `crypto/sha1`, `encoding/binary`, `errors`, `fmt`, `hash`, `log`,
`math/rand`, `net`, `sort`, `sync`, `sync/atomic`, `time` and (the fork's codec) Perennial's `marshal`.
Upstream's `encoding/gob` (names only in Perennial) and `math/big` (names only) are gone from the fork
(Q1, Q2). Goose translates the package and the workload with nothing left out (phase 1). For the
proofs, to check against Perennial's models:

- **`crypto/sha1`** and **`encoding/binary`**: translated with bodies; `sha1` panics under
  `GODEBUG=fips140=only` (the statement's premise).
- **`time.AfterFunc`** (stabilization) and **`time.After`** (the transport's call timeouts, with a
  goroutine per call that outlives a timed-out call).
- **`rand.Float64`** (the stabilization interval): untranslatable; the fork uses `rand.Int63n` (Q5).
- **`fmt.Sprintf("%x", id)`** (the vnode map keys) and `fmt.Errorf`; `log.Printf` (a trusted model).
- **`sort.Sort`** over the ring's vnodes (`Ring` implements `sort.Interface`).

## 5. Decisions (the user, 2026-12-11: "go with your recommendations on all four")

- **Q1, the wire format: an explicit binary codec.** The fork replaces gob in `TCPTransport` with a
  hand-written codec for the eight message types (same requests, replies and connection pooling);
  error replies travel as strings, which also fixes the dropped-error non-issue. No gob axiom.
- **Q2, `math/big`: 20-byte arithmetic.** The fork computes `powerOffset` and `distance` on byte
  arrays (add with carry, subtract with borrow, compare), with a differential Go test against
  `math/big`.
- **Q3, crashes: node machines crash and restart** (`Robust`'s `crashing` list); a restarted node
  rejoins with the same ids.
- **Q4, the check: order and distinctness dropped.** `LookupOk` checks only length, no nil, and that
  each vnode is a deployment vnode (§1); go-chord's protocol is left as it is.
- **Q5, `rand.Float64`: integer randomness** (the user, 2026-12-12: "go ahead with the Int63n
  rewrite"; before it, on hold). Perennial's `math/rand.Float64` uses `goto`, which Goose does not
  translate, so `randStabilize`'s call was stuck. The fork computes the delay as
  `StabilizeMin + Int63n(StabilizeMax - StabilizeMin)`, and returns `StabilizeMin` when that length is
  not positive (`Int63n` panics on it; the check on the difference also catches its overflow). For
  `min < max` both versions return a delay in `[min, max)` (the new one uniform in nanoseconds); for
  `max == min` both return `min`; only `max < min`, which no configuration uses, differs (upstream: a
  value between them). Upstream's `TestRandStabilize` passes. `randStabilize.wp_proof` is over
  Perennial's proved `math.rand.Int63n.spec`; its spec is unchanged.

## 6. Phases

0. **Go** (done): fork fixes, workload, findings.
1. **Fork rewrites for Q1/Q2, then the translation** (done; statement frozen 2026-12-12): `codec.go` and the byte
   arithmetic; `etc/goose.py` project `chord` (root `Chord`, packages `.` and `./examples/chordnet`,
   over `Net/`'s `net` and scw; it translates with nothing left out and builds); the `Chord` lean_lib;
   the statement files for review and freeze, before any proof; `etc/tcb-collections/chord.txt`.
2. **Specs**: first `etc/gen-init.py`'s `PLAIN_PARTS` entry and `etc/gen-driver-boottable.py`'s
   `DRIVERS` entry, which need the packages' `IsPkgInit` instances (`Base.lean`, with go-chord's fact:
   its `errDecode`, an `errors.New` package variable); then the vnode's lock invariant (its successors, fingers and predecessor are all vnodes of the
   deployment), the transport's message specs, and `Lookup`'s spec: every vnode it returns is a
   deployment vnode. That is a ghost fact carried by every message.
3. **Proofs**, riskiest first: the transport's codec and connection pool, then stabilization.

## 7. The phase 2 interface (frozen 2026-12-12, approved by the user: tag `chord-interface-frozen`)

After the freeze, a change to any statement below is logged here (old → new, why, tag F/R/W/E/D/A/C) and
needs the user's approval. Internal statements (go-chord's slot bodies, internal specs) are not frozen.

### Change log

- **2026-12-15, O1 (tag C: a code change, the fork's fix of `issues/go-chord-lookup-repeats-vnodes`),
  approved by the user ("go ahead with the check and the proofs")**: the workload's check `LookupOk`
  also asks for the answer's ids strictly increasing clockwise from the key's SHA-1 hash (chordnet's
  `Before`; so no vnode twice): `chord_robust.spec`'s text is unchanged, its program checks more.
  `Ring.Lookup.spec`'s post gains `ptrsSorted (crypto.sha1.sha1 kb) ps`; `repFor`'s
  `findSuc _ n k` reply gains `ringSorted k` of its ids (`Wire.lean`, over `RingOrder.lean`). The
  fork keeps each vnode's successor list an ordered set, as MIT Chord's location table (`succList`,
  internal); `between` and `betweenRightIncl` get functional specs.
- **2026-12-12, H4 (tag F), approved by the user** (over a change to go-chord's list handler):
  `chordNet ok` also carries `⌜okFew ok⌝` (at most `2^32` `ok` vnodes, as a list containing them), so
  the TCP transport's map of registered vnodes is bounded and a `tcpListReq` reply fits `putVnodes`'s
  `2^62`. New law `chordNet_few`; `chordNet_start` takes `okFew ok`; `chord_start` proves it
  (`deplVnode_few`: a node's 8 vnodes, at most 1000 nodes). `chord_robust` unchanged.
- **2026-12-12, H2 (tag F: a frozen statement was too weak for its proof), approved by the user**:
  `chordNet ok` := `(□ ∀ v, ⌜ok v⌝ -∗ chordAddr ok v.host)` → `… ∗ ⌜okSmall ok⌝` (the `ok` vnodes'
  ids and hosts at most 2^20 bytes: the RPC clients' encoders need the buffer below 2^62).
  `chordNet_start` takes `okSmall ok`; new law `chordNet_small`; `chord_start` takes `d.WF` again and
  proves it (`deplVnode_small`: SHA-1 ids are 20 bytes, `addrOk_length` 21). The user chose this over
  a premise of `InitTCPTransport.spec`.
- **2026-12-12, H1 (tag F), approved by the user** (over a fork change `RWMutex`→`Mutex`):
  `LocalTransport.lock` and `TCPTransport.lock` stay `sync.RWMutex`es; their reader tokens are paid
  for by thread tokens (`RWMutexThreads`, `threadPool`). `chord_robust.spec` takes
  `threads ≤ 2 ^ 30` (the crash bridge gives `threadBound GF = threads`); `Node.spec` takes
  `threadBound GF ≤ 2 ^ 30` and `threadTok` (the boot gives the main thread one); `InitTCPTransport`
  takes `threadBound GF ≤ 2 ^ 30`; `Create`, `Join` take it and `threadTok`, returned; `Ring.Lookup`,
  `Ring.Leave` take `threadTok` and return it. Goroutines (`listen`, its handlers, `call`'s reader,
  the timers) get theirs by `wp_fork_tok_body`; `time.AfterFunc`'s callback through a local spec
  (`AfterFunc` with the callback given a `threadTok`) proved from Perennial's `when`/`newTimer` specs,
  as Perennial's `AfterFunc` proof but with `wp_fork_tok_body`: proposed to Perennial
  (`notes/perennial-changes.md`).


Two packages, so two provers: go-chord (`Chord/{Spec,Proof}/github_com/armon/go_chord/`) and the
workload `chordnet` (`.../examples/chordnet/`). The interface is what both, and the top level, name.

**The idea.** Lookup safety needs one fact: every vnode a node ever holds or hands out is a deployment
vnode. Everything in it is pure, so it travels on the wire, not in ghost state: the deployment's start
gives every node address two protocols, and nothing else. A node that crashes and restarts finds them as
they were, so its share is persistent and the crash bridge is easy.

**The vocabulary** (`Chord/Proof/github_com/armon/go_chord/Wire.lean`, pure; `Api.lean`):
- `VnodeV` (id bytes, host); `chordId host idx` (SHA-1, Perennial's `crypto.sha1.sha1`, of the host and
  `idx` as two big-endian bytes); `ownVnodes ok host`.
- `Req`/`Rep` and their encodings `encReq`/`encRep` (`codec.go`'s byte for byte), `frame`, `frames`.
- `reqOk ok q` (every vnode named is `ok` or nil); `repFor ok q r` (a reply of `q`'s kind; vnodes `ok`;
  no nil in a `tcpListReq`'s or `tcpFindSucReq`'s list; a `tcpFindSucReq`'s at most its count).
- **The cross-package invariant**, `reqProto ok` (a dialer writes frames of `reqOk` requests) and
  `repProto ok` (an acceptor writes frames of replies, the `j`-th answering the `j`-th request of the
  connection, which the dialer wrote: `sentLb cn false`; the requests fit a frame, so their frames
  parse uniquely, review finding 1). A dialer sends one request at a time on a
  connection (`call`: a pooled connection is used by one call until its reply is read; on any error it is
  closed), so it reads an answer of the kind it asked for.
- `chordAddr ok a`, `chordNet ok` (every `ok` vnode's host speaks the wire), `vnodePtr ok p` (a read-only
  non-nil `*Vnode` of an `ok` vnode), `cfgOk cv`.
- Sealed slots, go-chord's: `isTCP ok t`, `isRing ok r` (persistent). Their intended bodies are in
  `Api.lean`'s header (the vnode's lock invariant: successors, fingers, predecessor nil or `vnodePtr ok`;
  successors with no nil before a non-nil once the first is set). Until the go-chord prover writes them
  they are placeholders (`chordNet ok`), which no proof may rely on.

**The cross-package specs** (`Chord/Spec/github_com/armon/go_chord/`, one file each): `DefaultConfig`,
`InitTCPTransport` (from `chordNet ok` and `chordAddr ok listen`: `isTCP ok t` or an error), `Create` and
`Join` (from the config, `isTCP ok t`, `ownVnodes ok host`, and for `Join` `chordAddr ok existing`:
`isRing ok r`, or for `Join` an error), `Ring.Lookup` (**the property**: no error gives 1 to `n` vnodes,
each `vnodePtr ok`), `Ring.Leave`. SHA-1's premise (`GodebugFips140Off`) on the three that hash.

**The hub** (`.../examples/chordnet/`): `DeployDefs.lean` (`Deployment.WF`, `isDeplVnode d`, the `ok` of
the deployment; `deployRepr`); `Node.spec` (`Chord/Spec/.../chordnet/Node.lean`: from `chordnet`'s
`isPkgInit`, the deployment's Go value and `□ (⌜d.WF⌝ -∗ chordNet (isDeplVnode d))`, it returns `#()` or
runs forever; one spec for the well-formed and the malformed deployment); `Start.lean` (`chord_start`,
**proved**: the protocols set, `chordNet (isDeplVnode d)`); `DeploymentLit.lean` (**proved**);
`BootLinked`, `ProgsLinked` (`wp_nodeProg`, **proved** over `Node.spec`); `TopLevelRobustness.lean`
(**proved** over `Link.lean`: the crash bridge `robust_of_dist_crash_adequacyT` over `netExts`, every
machine crashing, each generation's precondition its empty package state and the persistent share).

`chord_robust`'s `#print axioms`: Lean's three and `sorryAx`, from seven `sorry`s: go-chord's six
cross-package proofs and `Node.wp_proof`.

**Review** (`notes/review/chord-interface.md`): one fresh reviewer; two requirement findings (`repProto`'s
request bound, applied; the slots' intended bodies, sharpened and assigned to the go-chord prover),
five preferences (three applied).

**The go-chord prover's first task** (before any proof relies on the slots): the lifecycle tables of
the shared objects (`LIFECYCLE.md`: a vnode, a ring, a pooled connection, the transports' maps) and the
slots' bodies in full, layered as `Api.lean`'s header says (`isTCPOut`, `isVnodeCore`, `isRingShared`,
`isTCP`, `isRing`; no slot recursive), with the wire's parsing lemmas in `Wire.lean`: a prefix of
frames of bounded bodies is frames of a prefix of the bodies (`frames_prefix_inv`), and `encReq`,
`encRep` are injective on bounded messages (`encReq_inj`, `encRep_inj`): `repProto`'s pairing rests on
them.

**Risks for phase 3, in order** (what the provers will meet):
1. The transport (`net.go`, `codec.go`): the pool's invariant (a pooled connection at a request boundary,
   its tokens), `call`'s goroutine outliving a timeout (it keeps the connection until the reply), the
   decoder's totality and `decode ∘ encode`, and `repProto`'s pairing (`sentLb` against the dialer's own
   writes).
2. The vnode's lock invariant through stabilization (`checkNewSuccessor`, `notifySuccessor`,
   `fixFingerTable`) and the RPCs (`SkipSuccessor`'s shift), with the successors' shape.
3. Library specs Perennial lacks (proved here, or proposed to Perennial, `notes/perennial-changes.md` when
   met): `sha1.New` and the digest's `Sum`/`Size` (Perennial proves `Write`, `checkSum`, `Sum`); `binary.Write`
   of a `uint16` into a `hash.Hash` (`genId`); `sort.Sort` over the `Ring`; `time.AfterFunc`, `time.After`;
   `fmt.Sprintf("%x")` (only its result's existence matters: the maps' keys never bear on safety);
   `TCPListener.AcceptTCP` (no spec in `Net/Spec/net/`); `getConn`'s `Read(nil)` probe, which in real Go
   returns `(0, nil)` without a syscall.
   **Pending decision (agent's, for the user's veto):** if `binary.Write` has no tractable spec, the fork
   writes the two bytes itself (`hash.Write([]byte{byte(idx >> 8), byte(idx)})`), a behaviour-preserving
   rewrite like Q2's, with a differential test.
