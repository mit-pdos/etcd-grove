# chord: a new case study (2026-12-11)

Branch `chord-case-study` (worktree `/shared/etcd-grove-chord`), off `origin/lean` `6d8dab1e6d`. The
user asked for armon/go-chord (cloned in `/shared/go-chord`) as another case study, and chose the
property on 2026-12-11: **lookup safety**. It follows the plain-part form of vr, paxos and craq (`Vr/`,
`notes/vr-plain-plan.md`; `Paxos/`, `notes/paxos-plain-plan.md`): a part `Chord/`, goose project
`chord`, the statement `chord_robust`, trust base `etc/tcb-collections/chord.txt`.

## State: phase 1 done; `chord_robust.spec` approved by the user and frozen 2026-12-12 (tag `chord-statement-frozen`); phase 2 next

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

**Not checked, on purpose:**
- That the vnodes are the key's true successors. Under faults and churn the ring need not be correct
  (Zave 2017), and nothing makes it correct in bounded time.
- That the list is in ring order without repeats. That is false of go-chord under churn: in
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
| `nonissues/go-chord-lookup-repeats-vnodes`: out-of-order and repeated vnodes under churn | no | none (not checked) |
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
- **`rand.Float64`** (the stabilization interval).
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
