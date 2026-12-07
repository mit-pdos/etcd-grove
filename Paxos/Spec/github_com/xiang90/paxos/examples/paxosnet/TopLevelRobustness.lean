/- Lean-first (no Rocq counterpart).

**paxos: a write-once register decided by xiang90/paxos over Go's net** (dsverify-lab's fork of
xiang90/paxos and our driver, `examples/dsverify/paxos`), **over every deployment** `d`
(`paxos_dist.Deployment`, Go's `paxosnet.Deployment`: each acceptor machine's and each learner machine's
address, each client machine's paxos and serve addresses), passed to every machine's program as a Go
value (`deploymentLit d`, below). Every program first checks `d` (Go's `paxosnet.WellFormed`: 1 to 1000
acceptors, 0 to 1000 learners, 1 to 1000 clients, every address valid and distinct from the others) and
returns at once if the check fails, so the statement assumes nothing of `d`: on a malformed deployment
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

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above). `Robust` itself requires every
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

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def paxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [paxosnet_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]
    (d : paxos_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (paxos_dist.machines d σ) g threads remoteStepBound

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
