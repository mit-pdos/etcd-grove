# paxos as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `paxos-plain-h5/2026-12-01` (helper h5 of #76's lead), off `paxos-plain/2026-12-01` `a3ba002767`.
Template: vr (`notes/vr-plain-plan.md`, landed: `Vr/`, `examples/dsverify/vr/examples/vsrnet/`); read beside
`notes/rabia-plain-plan.md` and `notes/swiftpaxos-plain-plan.md` (this round's other plans).

## State (2026-12-01): phase 1 done (this plan and the Go driver change); phase 2 (the Lean) not started

Phase 1 changes only our driver, `examples/dsverify/paxos/examples/paxosnet/` (§2); the fork's `paxos`
package (`acceptor.go`, `proposer.go`, `leaner.go`, `netcluster.go`, `tcpnet.go`, ...) is unchanged. No Lean
file is touched, so the branch is **not landable** until phase 2: `etc/goose.py --check` (the translation
of `paxosnet` and of the deleted `cmd/`) and `etc/dsv/kitgen.py --check` (the ten deleted `cmd/*/main.go`,
which kitgen still generates from `etc/dsv/paxos.py`'s `KITGEN`) fail until phase 2 regenerates the
translation and retires the kit, as on vr's and rabia's branches after their phase 1.

Decided before this plan (#76's lead, 2026-12-01; not reopened here): names `paxos_robust`, `paxos_dist`,
goose project `paxos`, collection `paxos.txt`, part `Paxos/` (vr's choices); no corollary at the old
deployment; no `go.BasicIntoValInj` binder; every server machine runs the system; common homes for what
is shared (`Bounds`, math/rand lemmas, ...: being moved on swiftpaxos's branch); no statement premise of
any kind. paxos has **no axiom** today (`etc/tcb-collections/dsv-paxos.txt`: Lean's three), so the
conversion has no trust question of its own.

**The main difference from vr and rabia**: today's paxos proof is for **one fixed shape** (3 acceptors,
2 learners, 4 clients), down to its quorum lemma (`Inv.lean:302`, "two distinct acceptors of three") and
its proposer's and learner's `majority() = 2`. The code supports any shape up to 1000 of each kind. So
phase 2 is mostly the generalization of the protocol proof to any number of acceptors, learners and
clients (§5), which dsverify-lab's later run `paxos-bump-1` already did in part (general quorum
intersection, `nA ≤ 5`); see Q1 for a smaller alternative.

## 1. The deployment's bounds (from the Go)

What the fork and the driver support, and so what `WellFormed` checks
(`examples/dsverify/paxos/examples/paxosnet/deployment.go`):

| check | why | where |
|---|---|---|
| 1 to `MaxAcceptors` = 1000 acceptors | **the code's**: the agents' ids must be distinct (`netcluster.go:13-15`, "Bounds as paxos-m0's NewCluster: nA, nL, nC <= 1000 ... and 1 <= nA"): acceptors are agents `1..nA` (`agentAddrs`, `:41-55`; `acceptorIds`), proposers `1001+c` (`netProposerId`, `:36`), so `nA ≤ 1000`. At least one: a proposer waits for a majority (`len/2 + 1`, `proposer.go:120`) of its acceptors' promises, which with none it never gets (its prepares go to agent 0, which no node hosts: no panic, no progress); the code's documented `1 <= nA` | `deployment.go:30-31`, `:72` |
| 0 to `MaxLearners` = 1000 learners | **the code's**: learners are agents `2001+j` (`netLearnerId`, `:37`), boxes `3001+c` (`netBoxId`, `:38`), so `nL ≤ 1000`. **No lower bound** (the code has none: `RunServer`'s acceptors send their accepts to an empty learner list, `acceptor.go`): with no learner no proposal learns its outcome, so every operation is unknown and porcupine accepts trivially; allowed as the most permissive choice (Q2) | `deployment.go:32-33`, `:72` |
| 1 to `MaxClients` = 1000 clients | **the code's** upper bound: proposers `1001+c` stay below the learners' `2001` (and a proposer's id below `1<<16`, which its proposal numbers `lastSeq<<16 \| id` need, `proposer.go:135`). At least one: vr's and rabia's choice (`remote.Check` of no client checks nothing; the code itself would run with none) | `deployment.go:34-35`, `:72` |
| every address `AddrOk` (the net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range) | paxos parses no address (`net.Listen`/`net.DialTimeout` take the strings, `tcpnet.go:70`, `:202`); the check is the network model's (`DistDeploy`'s `∀ a ∈ addrs, addrOk a` today): it tells configured addresses from the ephemeral sources of accepted connections | vsrnet's `AddrOk` and `decimal` (themselves hraftnet's), copied byte for byte (`deployment.go:89-131`) |
| every address distinct from the others | one listener per address: each acceptor's and learner's node (`RunServer` → `tcpNode.serve`), each client's paxos node (`NewNetCluster` → `serve`, hosting its proposer and box) and its `remote.ServeClient`; agents map to their node's address (`agentAddrs`), so two nodes at one address would receive each other's messages | `deployment.go:75-81` |

No order check (vr's `InOrder`): paxos sorts nothing; an agent's id is its index in the layout
(`PaxosAddrs(d)`: acceptors, learners, clients' paxos addresses, as `agentAddrs` reads them). No
configuration protocol: paxos takes its sizes from the deployment directly (`RunServer`'s and
`NewNetCluster`'s `nA, nL, nC`), so the orchestrator sends nothing before checking (unlike vr and rabia,
and unlike dsverify-lab's later `paxos-bump-1`, whose orchestrator drew a random configuration).

Per client: `Ops` = 1 operation (`Orch` draws `1 + rand.Intn(Ops)`, as today): a client proposes once
(`NetCluster.Propose` refuses a second proposal of a client, since its proposer's proposal numbers would
repeat). Values: `Gen(c)` is now `"v<c+1>"` (`c+1` in decimal), distinct between clients for every `c`
(it was `"v1".."v4"`, with every client from 3 on proposing `"v4"`: two clients proposing one value hide a
disagreement between them from porcupine). The first four are unchanged.

## 2. The Go change (done)

`examples/dsverify/paxos/examples/paxosnet/` (our driver; the fork's `paxos` package unchanged):

- `deployment.go` (new): `ClientAddrs{Paxos, Serve}`, `Deployment{Acceptors, Learners, Clients}` (the
  acceptors and learners are plain address lists: one address each), `MaxAcceptors`, `MaxLearners`,
  `MaxClients` (1000 each), `Deployment.Addrs()` (`PaxosAddrs(d)`, then the clients' serve addresses),
  `PaxosAddrs(d)` (paxos's node layout), `WellFormed`, `AddrOk` and `decimal` (vsrnet's, copied so that
  their proofs are reused), `ExampleDeployment()` (the old fixed addresses, `127.0.0.1:7401..7409` and
  `7411..7414`).
- `paxosnet.go` (was `kit.go`): a package header in vsrnet's style (the machines, the workload, exactly
  what porcupine accepts); four entry points, each first `WellFormed(d)` and an index check, returning at
  once if either fails: `Orch(d)`, `Client(d, c)` (its node, then `runClient`), `Acceptor(d, i)`
  (`paxos.RunServer(PaxosAddrs(d), 1+i, nA, nL, nC)`), `Learner(d, j)` (`RunServer(..., nA+1+j, ...)`);
  `serveAddrs(d)`; `digit`/`digits` (vsrnet's) and `Gen`'s values as above. Gone: `NC`, `NAcceptors`,
  `NLearners`, `PaxosAddrs()`, `ClientAddrs()`, `Server(id)` (and its idle branch for ids beyond the
  servers). `Model`, `Codec`, `step` and the client's operation (stagger, `Propose`) are unchanged.
  Two server entry points rather than one `Server(d, i)` over acceptors then learners: the statement
  names each machine's role, and each gets its own spec (today's `RunServer.spec` branches on
  `me ≤ 3`); a single `Server` is a one-line change if preferred (Q4).
- `cmd/` (the ten per-machine mains, kitgen's) deleted: the programs are the entry points applied to
  the deployment's Go value, as vr's, rabia's and hraft's.
- `paxosnet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of every size within the
  bounds, the corners `(1,0,1)`, `(1000,0,1)`, `(1,1000,1)`, `(1,0,1000)`, `(1000,1000,1000)`,
  `ExampleDeployment` and its paxos layout; each kind of malformed one refused: sizes out of the bounds,
  repeated addresses within and across roles, ephemeral port, no port, host name, leading zero, port 0,
  empty, octet 256, class E), `TestGen` (values distinct over 1000 clients, the first four the old ones),
  `TestBadDeployment` (every program returns at once on a malformed deployment, an empty one, or an index
  that is no machine's), `TestDeployment` (non-vacuity: `PAXOSNET_RUNS` runs, default 8, `PAXOSNET_PAR` at
  once, default 4; run `i` a random well-formed deployment of `1 + i % 7` acceptors, `i % 4` learners
  and 1-6 clients on loopback addresses (127.0.0.0/8, no namespace needed), in a child process of its own
  (the servers never stop and hold their ports), running the real `Acceptor(d, i)`/`Learner(d, j)`/
  `Client(d, c)`, then `Orch`'s steps with `remote.Run` in place of `remote.Check`: porcupine must accept
  every history, every run with a learner must answer some proposal (no machine stuck at its start), and
  over the runs deployments of 1 acceptor, of more than 2 and of no learner must run), and the old
  `TestControlDisagree` (the negative control), `TestModel`.

Results (go1.27.3, `GOTOOLCHAIN` as `etc/goose.py` pins): `go build ./...`, `go vet ./...`, `gofmt` clean;
`go test ./...` passes (13 s). `PAXOSNET_RUNS=48 PAXOSNET_PAR=6`: 48 runs, 36 s, porcupine `Ok` in every one;
165 proposals, 117 answered (the 12 runs with no learner answer none, by design; every run with a learner
answered some), `nA = 1` in 7 runs, `nA = 2` in 7, `nA > 2` in 34 (up to 7), `nL` = 0, 1, 2, 3 in 12 runs
each, 1-6 clients.

`etc/goose.py --check --project dsv-paxos`, with `etc/dsv/paxos.py`'s package list reduced to
`[".", "./examples/paxosnet"]` (a local edit, not committed): translates without error; it reports the
expected 22 differing files (`Code` and `GeneratedProof` of `paxosnet`, and the 20 of the removed commands).
The regenerated translation is not in the tree (phase 2).

## 3. The statement (draft)

Name: `paxos_robust` (the strongest theorem, the plain name; `paxos_remote_robust` retires with the
user's approval of the new one). Its form is vr's: every deployment, no premise, the machines from
`paxos_dist.machines d σ`, the thread bound universally quantified (`threads`: the proof needs no cap, as
today's statement, "with any number of threads": no net/rpc, no net/http, no `RWMutex` reader pools), no
`go.BasicIntoValInj` binder, one `Assumptions` class (`paxosnet`'s, in place of the ten commands'). The
definitions are in the statement file (vr's: no `TopLevelDefs.lean`); no `TopLevelWitness.lean` (#76
rule 6).

`Paxos/Spec/github_com/xiang90/paxos/examples/paxosnet/TopLevelRobustness.lean`, draft:

```lean
/- Lean-first (no Rocq counterpart).

**paxos: a write-once register decided by xiang90/paxos over Go's net** (dsverify-lab's fork of
xiang90/paxos and our driver, `examples/dsverify/paxos`), **over every deployment** `d`
(`paxos_dist.Deployment`, Go's `paxosnet.Deployment`: each acceptor machine's and each learner machine's
address, each client machine's paxos and serve addresses), passed to every machine's program as a Go
value (`deploymentLit d`, below). Every program first checks `d` (Go's `paxosnet.WellFormed`: 1 to 1000
acceptors, 0 to 1000 learners, 1 to 1000 clients, every address valid and distinct from the others) and
returns at once if the check fails, so the statement takes no premise on `d`: on a malformed deployment
every machine stops after its check. The bounds are the code's: paxos names its agents by integer ids,
acceptors `1..nA`, proposers `1001 + c`, learners `2001 + j`, client boxes `3001 + c`, which must be
distinct. The machines (`paxos_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `paxosnet.Orch(d)`): `remote.Check` of the clients' proposals, one each,
  against the write-once register with pending proposals (porcupine over `paxosnet.go`'s `Model()`, run
  to completion; below);
* client `c`'s machine (`σ (1 + c)`, `paxosnet.Client(d, c)`): its node of the paxos deployment (its
  proposer `1001 + c` and its box `3001 + c`, listening at its paxos address), made once, then
  `remote.ServeClient` at its serve address, an operation waiting a random time, then proposing its input
  over that node and waiting, for a bounded time, for a learner's report to its box;
* acceptor `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `paxosnet.Acceptor(d, i)`): paxos
  acceptor `i + 1` at its address, forever;
* learner `j`'s machine (`σ (1 + m + a + j)`, `a` the number of acceptors, `paxosnet.Learner(d, j)`):
  paxos learner `2001 + j` at its address, reporting what it learns to every client's box, forever.

**What porcupine is asked to accept.** Client `c` proposes once, the value `"v<c+1>"`; so two clients never
propose the same value. A proposal answered with a value is one whose client's box received a learner's
report of that value after the call; a proposal that gets no report within its wait, or whose call
fails, is unknown. The model (`Model()`) accepts a history only if its operations can be put in one
order, consistent with real time (an operation that returned before another was called comes first), in
which the first proposal to take effect decides the register's value, every answered proposal returns
the decided value, and every proposal of unknown outcome takes effect once, at some point after its call,
or never. So two answered proposals returning different values, or a proposal returning a value nobody
proposed, or one proposed only after it returned, are rejected. An unknown proposal constrains nothing
but by possibly deciding the value.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless porcupine
accepts the history, this says porcupine accepts every history, under every fault the net extension
allows (connections cut at any read or write, any delay, a dial refused); paxos's and the driver's own
panics (a proposer or learner receiving a message of an unexpected type, `log.Panicf`; an index out of
range) are excluded too.

**The bounds.** Deployment: the code's (above). Steps: the proof's; remote's clock hands out one receipt
per step and its counters must not wrap (`remoteStepBound`, `Net/Proof/.../examples/lib/remote/
Bounds.lean`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above). `Robust` itself requires every
machine to be a fresh Go process and the machines and the network to start in their extensions' initial
states (no listener, no connection). The class is the translation's package assumption
(`paxosnet.Assumptions`); the extension is the net extension (`netExts`), closed world (only the
deployment's machines use the network). Trusted besides: the Goose translation of the fork and the driver
(`Paxos/Code/github_com/xiang90/`), of `remote` (`Net/`), of lintest and porcupine, and Perennial's
`marshal`; the axioms the proof rests on are listed in `etc/tcb-collections/paxos.txt` (none).

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`paxos_dist.Deployment`, Go's `paxosnet.Deployment` field by field), the
deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the
statement (`paxos_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Paxos.GeneratedProof.github_com.xiang90.paxos.examples.paxosnet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace paxos_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `paxosnet.ClientAddrs`: a client machine's paxos node address (its proposer's and its box's,
where the learners report) and its serve address (the orchestrator's calls). -/
structure ClientAddrs where
  paxos : GoString
  serve : GoString

/-- Go's `paxosnet.Deployment`: the acceptor machines (`acceptors[i]` runs acceptor `i + 1`), the learner
machines (`learners[j]` runs learner `2001 + j`) and the client machines (`clients[c]` is client `c`'s:
proposer `1001 + c`, box `3001 + c`). Which deployments the programs run is Go's `paxosnet.WellFormed`: 1
to 1000 acceptors, 0 to 1000 learners, 1 to 1000 clients, every address valid (`Net.addrOk`) and
distinct from the others; on any other deployment every machine's program returns at once. -/
structure Deployment where
  acceptors : List GoString
  learners : List GoString
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.xiang90.paxos.examples in
/-- **The deployment as a Go value**: the composite literal
`paxosnet.Deployment{Acceptors: []string{…}, Learners: []string{…},
Clients: []paxosnet.ClientAddrs{{Paxos: …, Serve: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let strE (a : GoString) := KeyedElement none (ElementExpression go.string (Val #a))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression paxosnet.ClientAddrs.ty
    (lit paxosnet.ClientAddrs.ty [fld go!"Paxos" go.string (Val #c.paxos),
      fld go!"Serve" go.string (Val #c.serve)]))
  lit paxosnet.Deployment.ty
    [fld go!"Acceptors" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.acceptors.map strE)),
     fld go!"Learners" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.learners.map strE)),
     fld go!"Clients" (go.GoType.SliceType paxosnet.ClientAddrs.ty)
       (lit (go.GoType.SliceType paxosnet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open github_com.xiang90.paxos.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `paxosnet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `paxosnet.Orch(d)` (`WellFormed(d)`, then `remote.Check` of the clients'
  proposals);
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `paxosnet.Client(d, c)` (`WellFormed(d)`
  and `c < len(d.Clients)`, then its paxos node and `remote.ServeClient` at its serve address);
* acceptor `i`'s machine (`σ (1 + d.clients.length + i)`, `i < d.acceptors.length`):
  `paxosnet.Acceptor(d, i)` (`WellFormed(d)` and `i < len(d.Acceptors)`, then paxos acceptor `i + 1`);
* learner `j`'s machine (`σ (1 + d.clients.length + d.acceptors.length + j)`, `j < d.learners.length`):
  `paxosnet.Learner(d, j)` (`WellFormed(d)` and `j < len(d.Learners)`, then paxos learner `2001 + j`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (paxosnet.initialize' #() ;; (@! paxosnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (paxosnet.initialize' #() ;; (@! paxosnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (List.range d.acceptors.length).map (fun (i : Nat) =>
      (paxosnet.initialize' #() ;; (@! paxosnet.Acceptor) (deploymentLit d) #(W64 i),
        σ (1 + d.clients.length + i))) ++
     (List.range d.learners.length).map (fun (j : Nat) =>
      (paxosnet.initialize' #() ;; (@! paxosnet.Learner) (deploymentLit d) #(W64 j),
        σ (1 + d.clients.length + d.acceptors.length + j))))

end programs

end paxos_dist

/-! ## The statement -/

namespace github_com.xiang90.paxos.examples.paxosnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def paxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [paxosnet_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]
    (d : paxos_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (paxos_dist.machines d σ) g threads remoteStepBound

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
```

(The machine order is today's: orchestrator, clients, then the servers, acceptors before learners, as
`server1..3` before `server4..5`. The Go package `github.com/xiang90/paxos/examples/paxosnet` is
translated at the root `Paxos`, namespace `github_com.xiang90.paxos.examples.paxosnet` as today.)

## 4. What each kit concept becomes, file by file

paxos was kitgen's first retrofit, so its kit file carries every kind of generated text; nothing of it
stays generated by kitgen. What was kitgen-generated, and what replaces each:

| today | generated by | becomes |
|---|---|---|
| `examples/paxosnet/cmd/{orch,client0..3,server1..5}/main.go` (Go) | kitgen | deleted; nothing replaces them (the programs are the entry points applied to `deploymentLit d`, §3) |
| `Dsverify/Spec/.../paxosnet/TopLevelRobustness.lean` | kitgen | `Paxos/Spec/.../paxosnet/TopLevelRobustness.lean`, **hand-written** (§3) |
| `Proof/.../paxosnet/TopLevelDefs.lean` (`boot`, `system`, `paxosKitAddrs`) | kitgen | gone: the deployment's structures, `deploymentLit`, `machines` in the statement file |
| `Proof/.../paxosnet/Addrs.lean` (`paxos.addrs`, `clientAddrs`: the nine and four literal addresses) | kitgen (`addrs_module`) | gone: the addresses become `d`'s, through a class (§5, item 1) |
| `Proof/.../paxosnet/Mains.lean` (ten `wp_main`s) | kitgen | gone: one **hand-written** `ProgsLinked.lean` (vr's: `paxosnet`'s first-run boot, the deployment's literal, `wp_orchProg`/`wp_clientProg`/`wp_acceptorProg`/`wp_learnerProg` and their `_bad` variants) |
| `Proof/.../paxosnet/TopLevelRobustness.lean` (the proof, with `wp_boot` and `kit_start`'s lines) | kitgen | **hand-written** in vr's shape (§5) |
| codecs | (none) | paxos has no generated codec: `Codec()` is hand-written Go (an input as its bytes, an output as one byte and the value's), proved in `KitProof.lean`; no jsongen input, nothing in `etc/gates.sh`'s `jsoninputs` |
| boot table | (none) | paxos has no `BootTable.lean` today (kitgen's `boot='plain'`: `wp_boot` from each command's `PkgTable` `getIs`, no owned resources returned). Phase 2: either keep that plain boot, hand-written in `ProgsLinked.lean` over `paxosnet`'s `PkgTable.lean` (gen-init's), or add a `DRIVERS` entry to `etc/gen-driver-boottable.py` (an ordinary generator) as vr does (Q5) |
| `etc/dsv/paxos.py` `GOOSE` | — | an ordinary `Project(name="paxos", root="Paxos", local="examples/dsverify/paxos", ...)` in `etc/goose.py`, packages `[".", "./examples/paxosnet"]` (no `cmd/`), `lean_roots` with `github.com/xiang90/paxos=Paxos` (the rest as today), `owned=["github_com/xiang90"]` (relative to the root `Paxos`; the main tree's `github_com/xiang90/probing` is etcd's, at the empty root, unaffected) |
| `etc/dsv/paxos.py` `PKGS`/`PROGRAMS` | — | a `Part(name='paxos', root='Paxos', pkgs=[PAXOS, f'{PAXOS}.examples.paxosnet'], programs={f'{PAXOS}.examples.paxosnet': 'Proof/github_com/xiang90/paxos/examples/paxosnet/PkgTable.lean'}, where=...)` in `etc/gen-init.py`'s `PLAIN_PARTS` (no `main`, `hyp_inits`, `special`: paxos's kit has none) |
| `etc/dsv/paxos.py` `KITGEN` | — | gone (`challenge_allow`, `prompt`, `proof_roots`: §6) |
| `Proof/.../paxosnet/cmd/<node>/{Base,Init,PkgTable}.lean` (30, gen-init's), `{Code,GeneratedProof}/.../paxosnet/cmd/*` (20, goose's) | gen-init, goose | gone with the regeneration; `Paxos/Proof/.../paxosnet/PkgTable.lean` generated instead |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`)) | hand-written | gone (no premise; #76 rule 6) |
| `Kit.lean` (the register as remote's store `woR`, the model's sets, the driver's specs), `KitProof.lean` (`Codec`, `Gen`, `Orch`, `Client`, `Server` proofs) | hand-written | renamed by content: `Register.lean` (`woR`, `woB`, `woS0`/`woS`, `BStr`), `Specs.lean` (the entry points' and `Model`/`Codec`/`Gen` specs), `DriverProof.lean` (their proofs); new `Deployment.lean`, `WellFormed.lean`, `AddrOk.lean`, `decimal.lean`, `Deployment__Addrs.lean`, `PaxosAddrs.lean`, `DeploymentLit.lean` (vr's names, adapted) |
| `Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/xiang90/` | goose, gen-init, hand-written | `Paxos/{Code,GeneratedProof,Proof,Spec}/github_com/xiang90/` (`git mv`, modules `Paxos.*`) |
| Lean names: `paxosKitAddrs`, `clientAddrs`, `addrs`, `agentMap`, `accIds`, `lrnIds`, `propIds`, `boxIds` (literal lists), "the paxos kit" in docstrings | — | `d.addrs`/`Deployment.addrs`, the class's fields and functions of `nA`, `nL`, `nC` (§5), "paxos"/"the driver" |
| `notes/dsv-paxos.md` | — | stays as history; its header points here; `etc/dsv/README.md` and `notes/dsv-kitgen.md` drop paxos from the kit lists (they cite it as the first kit) |
| `etc/tcb-collections/dsv-paxos.txt` | — | `etc/tcb-collections/paxos.txt`, roots `^Paxos/Proof/`; no axiom, no `sorry` |

**What paxos shares with the rest of `Dsverify/`, and where each piece must go so that `Paxos/` holds
no copy** (imports from `grep` over its 70 Lean files and `etc/importers.py`, 2026-12-01):

| piece | paxos uses | other users | home |
|---|---|---|---|
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`) | the statement | craq, swiftpaxos, epaxos, gryff, quepaxa, rabia | `Net/Proof/.../examples/lib/remote/Bounds.lean` (exists, vr's; same names): re-point |
| `Dsverify/Proof/math/rand/IntnPos.lean` (`wp_Intn_pos`) | `Orch`'s `1 + rand.Intn(Ops)` (`KitProof.lean`) | the other kits | the main tree's `Proof/math/rand/IntnPos.lean` (exists, vr's): re-point; paxos uses nothing else of `Dsverify/Proof/math/rand/` |
| `AddrOk`/`decimal` (Go, copied) and their proofs | `WellFormed` | vr (`AddrOk.lean` 317, `decimal.lean` 145 lines), rabia, swiftpaxos, hraft, etcd/dist | a copy per example today (rabia-plain-plan Q6: a shared Go package `examples/lib/deploy` with one proof in `Net/` is a separate item); paxos's would be another copy of vr's proofs until then |
| `digit`/`digits` (Go, copied from vsrnet) and their proofs | `Gen`, `ExampleDeployment` | vr (`KitProofDefs.lean`: `wp_digit`, `wp_digits`, injectivity), rabia | as `AddrOk` (same shared package, same item) |
| `NetProof.bag_nonblocking_recv_au` (paxos's transport) | `tcpNetwork.recv`/`poll` | hraft's `Dsverify/Proof/github_com/hashicorp/raft/ChanLemmas.lean` holds a **textual copy** (its docstring says so), not an import | a lemma about Perennial's `Chan.Idioms.Bag`: belongs in Perennial (`notes/perennial-changes.md`), a later item; nothing to move in this conversion (paxos keeps its own until then; hraft's conversion decides its copy) |
| remote, lintest, porcupine, `net`, `DistBridge` (`robust_of_distProtoRB`), `counter.Shared`, `Proof/runtime/PkgInitExt`, `Proof/net/Init` | | | already common homes (`Net/`, the main tree): unchanged |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` | not used by paxos (marshal's initializer is Perennial's linked one) | | nothing to do |

No lemma is imported from another example's proof tree, and no other example imports paxos's (the only
importers outside its tree are `etc/kitlibs-check-test`'s `KitLibsCheckTest/paxos/{KitLibs,Statement}.lean`,
§6). So paxos's conversion needs **no shared step of its own** beyond the re-points to `Bounds` and
`IntnPos` that every conversion makes.

## 5. The Lean proof work (phase 2) and its size

The per-machine protocol proofs keep their logic where they do not depend on the shape: the transport
(`Net.lean`, `NetProof.lean` 1239 lines, over `amap` already), the wire (`Wire.lean`, `MsgMethods.lean`),
the acceptor (`AcceptorProof.lean`), the porcupine model (`ModelSet.lean`, `ModelProof.lean`), `Codec`.
What changes:

1. **The shape: any number of acceptors (the bulk).** Today the invariant is stated for three acceptors:
   `accIds = [1, 2, 3]` (`Inv.lean:53`), `choosable`/`chosen` as "two distinct acceptors" (`:95-101`,
   `:432`), `quorum` by a 3^4-way case split (`:302-314`), `isPaxos`'s `st_dom` over `accIds`; the
   proposer's and learner's `majority()` proved to return `2` (`ProposerProof.lean:403-411`,
   `LearnerProof.lean:186-196`, `sdiv 3 2 + 1 = 2` by `decide`), `prepare`/`propose` building slices of
   length 2 (`:654-694`, `:764-780`), `majorityReached`'s count over `keys.length = 3` (`:435-450`), the
   initial acceptor map as a literal three-entry map (`:84`, `:300`), the learner's `chosen` count
   against 2. Generalized: `accIds nA = (List.range nA).map (fun i => W64 (i+1))`, majorities as quorum
   lists (`isQuorum nA Q := Q.Nodup ∧ Q ⊆ accIds nA ∧ nA / 2 + 1 ≤ Q.length`), quorum intersection by
   counting (`|Q1| + |Q2| > nA`), `majority() = nA / 2 + 1` from `sdiv` for `nA ≤ 1000` (by `word`). This
   is what dsverify-lab's `paxos-bump-1` did (`examples/paxos/proof/Paxos/Proof/Ghost.lean:67`,
   `Ghost/Pure.lean:44` `quorum_inter_pf`, general; but `Core/Ids.lean` bounds `nA ≤ 5` and decides
   facts by computation there, which `nA ≤ 1000` rules out): its pure lemmas port, its lemmas by
   computation need general proofs.
2. **Learners and clients: any number.** `lrnIds = [2001, 2002]`, `propIds`/`boxIds` (four each,
   `Inv.lean:55-59`), `msgOK`'s routing by `m.to' ∈ lrnIds` (`:483`), `clientTok`/`clusterLock`'s
   `used.length = 4` (`Deploy.lean`), `uint.nat c < 4` (`Deploy.lean`, `DeployProof.lean` 8, `Kit.lean`),
   `w64_le3`/`w64_lt2`/`w64_lt4` and `box_ids`/`prop_ids` (`DeployProof.lean:30-58`, case splits),
   `accM`/`lrnM`/`cliM` and `wp_agentAddrs`'s three loops at `3, 2, 4` (`:189-242`), `RunServer.spec`'s
   `1 ≤ me ≤ 5` and `if me ≤ 3`. Become functions of `nA`, `nL`, `nC` with `≤ 1000` (the ids' ranges stay
   disjoint, so `msgOK`'s routing is by range).
3. **The addresses become the deployment's.** `paxos.addrs` (nine literals) and `clientAddrs` (four) are
   named in `Deploy.lean` (13), `DeployProof.lean` (39; `agentMap` 25, a literal 13-entry map,
   `MapIn`/`agentMap_in`, `allProtos_addr`), `KitProof.lean` (`wp_PaxosAddrs`, `wp_ClientAddrs`),
   `Kit.lean`, `Mains.lean`, the top-level proof (12, `bigSepL_cons` per client, `getD 0..3`). Proposed
   (vr's `VsrWire.Cfg`): a class `PaxosWire.Cfg` (the three address lists or `d` itself, `addrs.Nodup`,
   `∀ a ∈ addrs, Net.addrOk a`, the sizes' bounds), `agentMap` a function of it, `allProtos` over its
   paxos addresses; the start instantiates it from a well-formed `d`.

New or rewritten proofs:

| piece | today | phase 2 | estimate |
|---|---|---|---|
| `Inv.lean` (1168): ids, `choosable`/`chosen`, `quorum`, `paxos_alloc` | three acceptors, two learners, four clients | `nA`, `nL`, `nC` parameters (in the class or `Names`); quorum lists; allocation over `range nA`/`range nC` | 400-700 changed |
| `ProposerProof.lean` (1149), `LearnerProof.lean` (509) | `majority() = 2`, slices of 2, counts against 3 | `nA / 2 + 1`, loop invariants over `nA` | 400-700 changed |
| `DeployProof.lean` (862), `Deploy.lean`, `Agents.lean` | literal `agentMap`, `< 4`, `≤ 3`, `= 2` case splits | `agentAddrs`'s loops at `nA, nL, nC`, maps by index, the class | 400-600 changed |
| driver: `WellFormed`, `AddrOk`, `decimal`, `Deployment.Addrs`, `PaxosAddrs`, `serveAddrs`, `digits`, `deploymentLit` | `Addrs.lean`, `wp_PaxosAddrs`/`wp_ClientAddrs` | vr's `WellFormed.lean` (397, less `InOrder`), `AddrOk.lean` (317), `decimal.lean` (145), `Deployment__Addrs.lean` (263), `DeploymentLit.lean` (103) and digits adapted; `PaxosAddrs`/`serveAddrs` small loops | 900-1200 (mostly adapted copies) |
| `KitProof.lean` (448): `Orch`, `Client`, `Server`, `Gen` | constants, `c < 4`, idle servers, four literal values | over `d` (`WellFormed` first, an index check), `Acceptor`/`Learner`, `Gen`'s `digits` | 300-500 changed |
| start, `TopLevelRobustness.lean` (309), `Mains.lean` (321), `ProgsLinked`/`BootLinked` | ten literal cases, `robust_of_distProtoRB paxosKitAddrs`, `bigSepL_cons` × 4 clients, × 3 acceptor states | vr's: `by_cases hD : d.WF`, the bridge at `d.addrs` (well formed) or at no address (malformed: `wp_*Prog_bad`), four machine kinds, shares over `d`'s lists | 600-900 |
| the moves (`Dsverify/` → `Paxos/`, `Bounds`, `IntnPos`) | | `git mv`, import rewrites | mechanical, ~70 files |

Total: about 3.5-5k lines new or changed, of which 2-3k new proof: larger than vr's or rabia's because of
item 1 (their protocol proofs were already general in the cluster size; paxos's is not). Deleted: about
1.5k lines (`Mains`, `TopLevelDefs`, `Addrs`, `TopLevelWitness`, the 30 generated `cmd` files and the 20
translated ones). Order: item 1 first (the riskiest, and independent of the driver: it can start on the
current tree, with `accIds nA` at `nA = 3`), then items 2-3, the driver's `WellFormed`, the start and the
top level.

**What `DistDeploy paxosKitAddrs` gave, and where it comes from now** (vr's answer): its four fields
(`addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state, each machine's initial
local state): the last two from `Robust`'s premises (`extsInitGlobal g`, `∀ m, extsInitLocal m.2 g`), the
first two from a well-formed `d`.

## 6. Kitgen, the gates and the other kits

The other kits stay untouched. What reads `etc/dsv/paxos.py` or paxos's Lean:

- `etc/goose.py`'s `dsv_kits()` and `etc/gen-init.py`'s kit parts: with `paxos.py` gone, paxos is not
  loaded; its `Project` and `PLAIN_PARTS` entry take its place.
- `etc/dsv/kitgen.py --check` (in `etc/gates.sh`): iterates the files with `KITGEN`; paxos is no longer
  among them. Its generated files (the statement, `TopLevelDefs`, `Addrs`, `Mains`, the proof, the ten
  `cmd/*/main.go`) are deleted or replaced in the same commit. **On this branch (phase 1) the check
  fails** on the ten deleted mains, as `goose --check` does.
- **`etc/kitlibs-check-test/`** (the tests of the challenge export's `KitLibs` check): its fixture
  `lean/KitLibsCheckTest/paxos/{KitLibs,Statement,KitLibsLinked}.lean` and `paxos.conf` are paxos's
  reference challenge statement (`etc/kitlibs-check.py --variant` of today's statement) and import
  `Dsverify.Proof.github_com.xiang90.paxos.examples.paxosnet.TopLevelDefs`, which goes. The lean_lib
  `KitLibsCheckTest` is not a default target, so the build does not break, but `etc/kitlibs-check.py`'s
  test would. Re-point to another kit while one exists, freeze a standalone copy, or retire with the kit
  export: the same question as rabia's fixtures (rabia-plain-plan Q7); decide once for both (Q6).
- **A paxos challenge export** (`kitgen --export-challenge`): vr-plain-plan's §6 options apply unchanged
  ((a) none, (b) a kit file with only the export's keys, (c) the export taking a plain example, (d)
  export from a commit before the change); kitgen's `kit_files()` must also learn the plain parts'
  roots, so that another kit's export does not ship `Paxos/` (vr-plain-plan §6, "about 15 lines").
  zeldovich-coordinator decides.
- `etc/gates.sh`: `gen-init --check`, `tier-check`, `exit-check` (reads the programs of a statement file
  holding an `initialize'`: the new one names `paxosnet.Orch`/`Client`/`Acceptor`/`Learner`, whose code
  has no exit; `RunServer` loops forever), `goose --check` read paxos through the ordinary entries. No
  jsongen input. `etc/gen-driver-boottable.py --check` only if Q5 chooses a `DRIVERS` entry.
- `etc/dsv/challenge-prompt.txt:13` and kitgen's docstrings (`:822`, `:1275`) use paxos's module path as
  an example of a path computation: harmless, may stay.

## 7. Risks and open questions

**Q1. The shape's generality (for the lead).** The code supports 1-1000 acceptors, 0-1000 learners,
1-1000 clients, and the Go `WellFormed` accepts exactly that (#76 rule 1: as permissive as possible, the
code's bounds). Today's proof is for 3/2/4. Options:
- **(a) general** (this plan, §5 item 1-2): the proof generalized to the code's bounds. The most
  permissive theorem; the largest phase 2 (2-3k new proof, the quorum generalization the riskiest part).
- **(b) the proof's bound on acceptors only**: `WellFormed` also requires `len(d.Acceptors) = 3` (a
  proof's bound, stated as such in the header), learners and clients general. Saves item 1 (the quorum
  and majority generalization) but keeps a narrow theorem; contrary to rule 1 unless the lead accepts it
  as a staged step (a), later.
- **(c) a staged (a)**: land (b) first, then generalize the acceptors as a follow-up that only relaxes
  `WellFormed` (the statement text unchanged but the bound's sentence).
Recommendation: (a), with item 1 started first on the current tree (it does not depend on the driver).

**Q2. No learner.** `WellFormed` allows 0 learners (the code does; every proposal is then unknown and the
check trivially passes). Keep (permissive), or require at least one (a deployment that can never answer
is useless, though harmless)? The proof costs nothing either way.

**Q3. At least one client** (vr's and rabia's choice; the code would run with none, and `remote.Check` of
no clients accepts). Keep?

**Q4. Two server entry points** (`Acceptor(d, i)`, `Learner(d, j)`) or one (`Server(d, k)`, `k <
nA + nL`, calling `RunServer(…, 1+k, …)` as today's `Server(id)` did)? Two read better in the statement
and give two specs without `RunServer.spec`'s `if me ≤ nA` branch; one keeps three machine kinds as vr.

**Q5. The boot**: keep paxos's plain boot (`wp_boot` from `paxosnet`'s gen-init `PkgTable`, no owned
resources), hand-written in `ProgsLinked.lean`, or a `DRIVERS` entry in `etc/gen-driver-boottable.py` for
uniformity with vr?

**Q6. `etc/kitlibs-check-test`'s paxos fixture** (§6): re-point, freeze, or retire; decide with rabia's
(its Q7).

**Q7. Copies of `AddrOk`/`decimal`/`digits`** (rabia-plain-plan Q6): paxos adds another copy of each (Go
and proof) until a shared package exists. Accept for this conversion?

Risks:
- Item 1 of §5: the quorum generalization touches the invariant every protocol proof reads (`isPaxos`,
  `choosable`, `chosen`, `msgOK`); the lab's general version is a guide, but it bounds `nA ≤ 5` where its
  lemmas compute. Facts decided by `decide` on the literal ids (`Inv.lean` 9 `decide`s, `ProposerProof`
  16, `DeployProof` 14, `LearnerProof` 3) surface late: list them first (`etc/importers.py --uses accIds`,
  `--uses lrnIds`, `--uses agentMap`).
- `majority()`'s `sdiv (W64 nA) (W64 2) + 1` for `nA ≤ 1000`: a `word` fact, but every slice-length and
  loop-bound argument in `prepare`/`propose` changes from the constant 2 to it.
- `Propose`'s client index `c < nC` reads `cl.used[c]` from a slice of length `nC` (`netcluster.go:174`,
  `:185`): today `used.length = 4`; with `nC` up to 1000 the lock invariant's slice and `clientTok`'s
  ownership must be per-`c` over `range nC`.
- The branch is not landable until phase 2 regenerates the translation (`goose --check`) and retires the
  kit (`kitgen --check`); phase 1 lands nothing.

No bug in the system was found in this phase: the fork's code runs every shape the test drew (1-7
acceptors, 0-3 learners, 1-6 clients) with porcupine accepting every history. (Notes from reading, not
issues: a learner that received an `Accept` from an agent outside its acceptor list would add it to its
map and raise its majority (`leaner.go:44-50`, `:52`); a proposer or learner panics on a message of an
unexpected type (`proposer.go`, `leaner.go`, `log.Panicf`). Both are unreachable in the closed world the
theorem assumes, where only the deployment's agents send, each only its own kinds of messages; the proof
excludes them through `msgOK`.)

## 8. Phase 2

### Step A: the part move (done 2026-12-01, helper h28 of i76)

Branch `paxos-plain-a/2026-12-01` (off `paxos-plain/2026-12-01` `60dd70a103`). Decided (#76): names
`paxos_robust`/`paxos_dist`, project `paxos`, collection `paxos.txt`, part `Paxos/`; `Gen(c) = "v<c+1>"`;
kitlibs-check's paxos fixture frozen (Q6, as rabia's Q7); Lean's three axioms only; the protocol proof
generalized to any number of acceptors, learners and clients (Q1 (a), pending Upamanyu's confirmation).
Models: rabia's and swiftpaxos's step A (their plans' §8).

- **Moved** to the part `Paxos/` (`git mv`, modules `Paxos.*`): the fork's and the driver's translation
  and proofs (`{Code,GeneratedProof,Proof}/github_com/xiang90/`). Nothing else of `Dsverify/` moves:
  paxos shares nothing with the other kits (§4).
- **Plumbing**: `etc/goose.py` project `paxos` (`etc/dsv/paxos.py`'s `GOOSE` without the ten `cmd`
  packages; the kit file removed); the translation regenerated (`paxosnet` over the deployment value);
  gen-init's `PLAIN_PARTS` entry `paxos` (`PAXOS_PKG`; no `main`, `special`, `hyp_inits`); generated
  `Paxos/Proof/.../paxosnet/PkgTable.lean`; `etc/gen-driver-boottable.py`'s `paxos` (Q5: a `DRIVERS`
  entry, as rabia's: owned packages none but `paxosnet`), generated `BootTable.lean`; lakefile lib
  `Paxos` (a default target); `etc/tcb-collections/paxos.txt` (was `dsv-paxos.txt`, roots
  `^Paxos/Proof/github_com/xiang90/paxos/`, no axiom); kitgen's export leaves `Paxos/` out by
  `plain_parts()` (no change needed); CLAUDE.md layout bullet; `etc/dsv/README.md`;
  `notes/dsv-paxos.md`'s header.
- **kitlibs-check's fixture frozen** (Q6): the old kit's `TopLevelDefs`, `Addrs` and the ten `cmd`
  translations copied to `etc/kitlibs-check-test/lean/KitLibsCheckTest/paxoskit/` (marked frozen; the
  five `server<k>` commands name `paxosnet.Server`, gone from the driver, by its Go name string); the
  fixture `KitLibsCheckTest/paxos/{KitLibs,Statement}.lean` imports them. `KitLibsCheckTest.paxos.Statement`
  builds; `KitLibsLinked` does not (its `intros` has one binder too many for the statement's premise:
  not caused by this step, not repaired here).
- **Deleted**: the kit's statement `paxos_remote_robust` and its proof, `TopLevelDefs`, `Mains`,
  `TopLevelWitness`, the ten commands' `cmd/<n>/{Base,Init,PkgTable}.lean` (30) and translations (20).
  **Kept**: `Addrs.lean` (the literal addresses, now hand-written: `Deploy.lean` imports it until §5
  item 3).
- **Split**: `Kit.lean` into `Register.lean` (`BStr`, `woB`, `woR`, `woS0`/`woS`, the values) and
  `Specs.lean` (`Model.spec`, `Codec.spec`, `Gen.spec`); `ModelSet` imports `Register`, `ModelProof`
  `Specs` too.
- **Set aside** (`old/paxos-driver/`, its README says why): `KitSpecs` (the old `Kit.lean`, whose
  `Orch()`/`Client(c)`/`Server(id)` specs no longer elaborate), `KitProof`, `Linked`.
- Checks: `etc/goose.py --check --project paxos`, `etc/gen-init.py --check` (307 files),
  `etc/gen-driver-boottable.py --check`, `etc/dsv/kitgen.py --check` (7 kits), `etc/tier-check.py --check`
  ok. VM: `lake build Paxos` green (the protocol's `Link`, `ModelProof`), `lake build Dsverify` green.

### B2: the protocol over any number of acceptors, learners and clients (done 2026-12-01, helper h28)

Same branch, after step A. Q1 (a), as the lead and coordinator-E recommend (Upamanyu's confirmation
pending: if he chooses (b), `WellFormed` gains `len(d.Acceptors) = 3` and nothing here needs undoing).
`lake build Paxos` green (3145 jobs), no `sorry`, no axiom; `etc/tier-check.py --check` ok.

- **The shape is a class**, `PaxosNs` (`Paxos/Proof/github_com/xiang90/paxos/Ids.lean`: `nA`, `nL`, `nC`,
  `1 ≤ nA ≤ 1000`, `nL ≤ 1000`, `1 ≤ nC ≤ 1000`, the code's bounds and the driver's `1 ≤ nC`), for the
  reason swiftpaxos's `SwCounts` and rabia's `RabiaNs` are classes: `PaxosOK`, `msgOK`, `paxosInv` and
  every predicate built on them mention the ids. Every module importing `Inv` has `variable
  [Perennial.github_com.xiang90.paxos.PaxosNs]` after its `@[expose] public section`. The deployment's
  proof provides the instance (`nA := d.acceptors.length`, ...) from a well-formed `d`.
- **The ids** (`Ids.lean`): `idRange b n` (`W64 (b + i)`, `i < n`), `accIds = idRange 1 nA`, `propIds =
  idRange 1001 nC`, `lrnIds = idRange 2001 nL`, `boxIds = idRange 3001 nC`, `cliIds = idRange 0 nC`;
  membership as ranges of `uint.nat` (`mem_accIds`, ...), so the disjointness lemmas (`prop_not_acc`,
  `lrn_not_acc`, `box_not_*`, ...) are `omega`; nodup, `take`/`succ` lemmas for the loops that build
  them. **Quorums**: `isQuorum Q := Q.Nodup ∧ Q ⊆ accIds ∧ maj ≤ Q.length`, `maj = nA / 2 + 1`;
  `quorum_inter` by counting (`|Q1 ++ Q2| ≤ nA < 2 maj`), the lab's `quorum_inter_pf` without its
  `nA ≤ 5`; `sdiv_maj`: Go's `len/2 + 1` of the `nA`-entry maps is `maj` (`word`).
- **`Inv.lean`**: `choosable`/`chosen` over a quorum (were "two distinct acceptors"); `quorum` (the 3^4
  case split) gone, `issue_safe` from a quorum of promises; `chosenW Γ v := ∃ m Q, ⌜isQuorum Q⌝ ∗
  [∗list] a ∈ Q, accW Γ a m v`; `inv_issue` takes the quorum's promises as a `[∗list]`; new
  `inv_chosen` (a quorum of acceptances numbered `n`, one of value `v`: `chosenW Γ v`, by one value per
  number), `accWs_lookup`, `accWsE_lookup`, `pfWs_lookup`; `paxos_alloc` over `accIds` and `cliIds`.
- **Proposer**: `initMap accIds` (in `Agents.lean`, `own_proposer`'s map) and its lookup lemma replace
  the literal three-entry map; `majority()` returns `W64 maj`; `majorityReached`'s loop keeps the list
  of distinct acceptors counted (`quoProm`), `prepare`/`propose` slices of length `maj`; `run` builds the
  quorum's promise list for `inv_issue`.
- **Learner**: `chosen()`'s count of a number is the length of a list of distinct acceptors that
  accepted a proposal of that number (`chInv`); at `count ≥ maj` the list is a quorum and
  `inv_chosen` gives `chosenW`.
- **The addresses are a parameter** (§5 item 3, the protocol's part): `agentMap addrs` (`accM`/`lrnM`/
  `cliM addrs`, the three loops of `agentAddrs`, in `Deploy.lean`), `allProtos Γ addrs`,
  `is_cluster Γ addrs c cl`; `RunServer.spec` and `NewNetCluster.spec` take `addrs` with
  `addrs.length = nA + nL + nC` and pass `W64 nA`, `W64 nL`, `W64 nC`; `RunServer.spec`'s node is any
  `1 ≤ me ≤ nA + nL` (acceptor iff `me ≤ nA`). `examples/paxosnet/Addrs.lean` (the kit's literal
  addresses) deleted. The protocol needs no `addrs.Nodup` and no `addrOk`: those are the network
  start's (B1/top level).

### B1: the statement, the deployment, the deployment class (done 2026-12-01, helper h28)

Same branch. `lake build Paxos` green (3169 jobs), no `sorry`, no axiom; `etc/tier-check.py --check` ok.

- **The statement** `Paxos/Spec/github_com/xiang90/paxos/examples/paxosnet/TopLevelRobustness.lean`: §3's
  draft as written (`paxos_dist.{ClientAddrs,Deployment}`, `deploymentLit`, `machines`,
  `paxos_robust.spec`).
- **Defs** `Proof/.../paxosnet/DeployDefs.lean`: `Deployment.{cliPaxosAddrs,serveAddrs,paxosAddrs,addrs}`
  (Go's `PaxosAddrs(d)`, `serveAddrs(d)`, `Addrs()`), `na`, `nl`, `nc`, `maxAcceptors`/`maxLearners`/
  `maxClients` 1000, **`WF`** (decidable), `length_*`; `DeployRepr.lean` (`deployRepr v D`: the three
  slices, `deployRepr_lens`); `DeploymentLit.lean` (`wp_deploymentLit`: the two string slices by
  `wp_sliceLit_exprs` at `strLitE a = Val #a`, the clients' as rabia's).
- **Specs and proofs**: `Spec/.../{AddrOk,decimal,WellFormed,Deployment__Addrs,PaxosAddrs}.lean`, their
  proofs in `Proof/.../paxosnet/` (`AddrOk`, `decimal`: rabia's, the Go byte for byte the same;
  `WellFormed`: five size checks, then the loop over `Addrs()`; `PaxosAddrs`: three range loops;
  `Deployment__Addrs`: `PaxosAddrs` (its spec, which returns the slice's capacity too) then the serve
  loop). In no `Link` yet.
- **The class** `Proof/.../paxosnet/PxCfg.lean`: `class PxCfg where cfgD : paxos_dist.Deployment; cfgWF :
  cfgD.WF`; `PxCfg.toPaxosNs` (B2's class from the sizes), `pxAddrs := cfgD.paxosAddrs` (the protocol's
  `addrs`), `serveAddr c`, `pxAddrs_length`, `addrs_nodup`, `addrs_ok`.
- **The entry points' specs** (`Specs.lean`): `Orch.spec`, `Client.spec`, `Acceptor.spec`,
  `Learner.spec` under `[PxCfg]` (each machine's share: the orchestrator's remote resources over
  `cfgD.serveAddrs`; client `c`'s `clientTok`, remote address, `allProtos Γ pxAddrs`; acceptor `i`'s
  `stOwn Γ (i+1) init`; a learner's nothing but `isPaxos` and the protocols), and `*.specBad` (malformed
  `D` or an index past the machines: returns at once).
- `ModelSet`/`ModelProof` no longer take `go.BasicIntoValInj` (as vr's: `go.intoVal_inj` at `GoString`
  needs no binder), so the statement has none.

### Driver proofs and the top level: `paxos_robust` proved (done 2026-12-01, helper h28)

Same branch. `lake build Paxos` green (3322 jobs); `#print axioms paxos_robust`: `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry`; `etc/tier-check.py --check` ok.

- `Specs.lean`: also `attempt`, `digit`, `digits` (length ≤ 20), `serveAddrs`, `runClient` specs.
- `DriverProof.lean` (was the kit's `KitProof`): `Codec` (unchanged), `Gen` (`"v" ++ digits(c+1)`), `digit`,
  `digits`, `attempt`, `serveAddrs`, `Orch` (WellFormed, then remote's `Check` over `cfgD.serveAddrs`),
  `runClient` (`NewNetCluster(PaxosAddrs(d), c, nA, nL, nC)`, `ServeClient` at `d.Clients[c].Serve`),
  `Client`, `Acceptor` (`RunServer(…, 1+i, …)`), `Learner` (`RunServer(…, nA+1+j, …)`), and the four
  `wp_proofBad`. Each takes its callees' specs as hypotheses.
- `Link.lean` (namespace `EtcdGrove.paxosnet`), `BootLinked.lean` (`wp_boot`: `paxosnet`'s generated
  `wp_initialize'` at `PkgTable`'s `getIsPkgInit`, from the empty package state; no owned resources),
  `Start.lean` (`paxos_start`, the shares `orchShare`/`clientShare`/`accShare`/`lrnShare`),
  `ProgsLinked.lean` (four programs, `machines_getElem?`, `pxPs_split`, `wp_*Prog`, `wp_*Prog_bad`),
  `TopLevelRobustness.lean` (`paxos_robust`, vr's shape: `by_cases d.WF`, `PxCfg := ⟨d, hD⟩`).
- `old/paxos-driver/` deleted (2026-12-01, lead).

**Left** (not done): `etc/tcb-collections/paxos.txt` baseline check (`tcb-report --check` on the VM),
`etc/tcb-report.py --check` of the whole baseline, `etc/gen-init.py --check`/`gen-driver-boottable --check`
again, the full default `lake build`, `notes/STATUS.md`, deleting `old/paxos-driver/`, the plan's
State line, and the CLAUDE.md bullet's "in progress".
