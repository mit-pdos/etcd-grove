/- Lean-first (no Rocq counterpart).

**gryff: a register with compare-and-swap replicated by Gryff over Go's net** (dsverify-lab's
gryff-bump-1 fork of Gryff and our driver, `examples/dsverify/gryff`), **over every deployment** `d`
(`gryff_dist.Deployment`, Go's `gryffnet.Deployment`: the master machine's address, each replica
machine's address, each client machine's serve address), passed to every machine's program as a Go
value (`deploymentLit d`, below). Every program first checks `d` (Go's `gryffnet.WellFormed`: 2 or
3 replicas, 1 to `2 ^ 18` clients, every address and every replica's net/rpc address (its port plus
1000) valid and distinct from the others, and the port of every address a server listens at on all
local addresses (the master's, the replicas' and their net/rpc addresses) the port of no other
address) and returns at once if the check fails, so the statement assumes nothing of `d`: on a
malformed deployment every machine stops after its check. The bounds are the proof's: its model of
Gryff is for two or three replicas (the code runs 2 to 5: its read-modify-write handler's dependency arrays
have a fixed size of 5, `epaxosrmwhandler.go:21` `DS = 5`, indexed by replica id, and six replicas
panic at the first compare-and-swap, `issues/gryff-epaxos-rmw-six-replicas-panic.md`; one replica never
answers a read or a compare-and-swap; the proof's register is built on two or three, its frontier the tag
a majority of the replicas' tags reach, and the handler's branches for more than three replicas are not modelled, so
another count needs a new protocol proof, a later item: `notes/gryff-general-plan.md`), and it bounds a run's requests (4 per client) so that every replica's
instances stay within Gryff's instance rows (`2 ^ 21` slots) and every tag's timestamp within an
`int32`. The machines (`gryff_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `gryffnet.Orch(d)`): `remote.Check` of the clients' operations, a number
  drawn at random from 1 to `K` (4) each, against the register with pending operations (porcupine over
  `model.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `gryffnet.Client(d, c)`): `remote.ServeClient` at its serve
  address, an operation one Gryff request (a read, a write or an RMW compare-and-swap, as Gryff's
  client sends it in proxy mode) to replica `c mod n` (`n` the number of replicas), over a connection it opens at its first
  operation and after a failure, each time under a fresh Gryff client id; at most `K` answered;
* the master's machine (`σ (1 + m)`, `m` the number of clients, `gryffnet.Master(d)`): Gryff's master
  for the `n` replicas, its net/rpc server under net/http at its port;
* replica `i`'s machine (`σ (2 + m + i)`, `gryffnet.Replica(d, i)`): registers its address with the
  master over net/rpc (which gives its Gryff id and the replicas' addresses), runs a Gryff replica
  (proxy mode, linearizable, the EPaxos RMW handler) for its peers and clients at its port, and serves
  the master's pings over net/rpc at its port plus 1000.

**What porcupine is asked to accept.** An operation is a read, a write of a value, or a
compare-and-swap `CAS(A, B)` (set `B` if the value is `A`; Gryff's reply does not say whether it
swapped) on one int64 register, initially 0; client `c`'s `j`-th is a write of `100 (c + 1) + j`, a
read, a CAS from its own write, a read (and so on), so two writes never write the same value. An
operation whose call fails or gets no reply is unknown. The model (`Model()`) accepts a history only
if its operations can be put in one order, consistent with real time (an operation that returned
before another was called comes first), in which every answered read returns the register's value at
its point, every answered write and CAS takes effect there, and every write or CAS of unknown outcome
takes effect once, at some point after its call, or never. So a read that returns a value no write
wrote, a value overwritten before the read was called, or 0 after an answered write, is rejected. A
read of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless porcupine
accepts the history, this says porcupine accepts every history, under every fault the net extension
allows (connections cut at any read or write, any delay, a dial refused); Gryff's and the driver's own
panics (an index out of range, a nil map) are excluded too.

**The bounds.** Deployment: the proof's (above). Steps: the proof's; remote's clock hands out one
receipt per step and its counters must not wrap (`remoteStepBound`). Threads: Net's net/rpc server
under net/http (`rpcThreadBound`, its `int32` wait-group counter and `DefaultServeMux`'s reader slots).

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above). `Robust` itself requires every
machine to be a fresh Go process and the machines and the network to start in their extensions'
initial states (no listener, no connection). The class is the translation's package assumption
(`gryffnet.Assumptions`); the extension is the net extension (`netExts`), closed world (only the
deployment's machines use the network). Trusted besides: the Goose translation of the fork and the
driver (`Gryff/Code/gryff/`), with the prophecy patch `etc/proph-patches/gryff/` (prophecy code only,
checked by `etc/prophcheck`), the net/rpc model's codec generated from `examples/gryffnet/rpc.toml`
(`models/net/rpc/rpcgen.py`), Net's net/rpc and net/http models (translated), and the named axioms
listed in `etc/tcb-collections/gryff.txt`: `context.WithCancel.wp_proofValBg`,
`context.WithValue.wp_proofPtr` (Net's interim), `math.rand.Seed.wp_proof` (an environment claim: the
deployment does not set `GODEBUG=randseednop=0`), and the opaque `net.http.godebugHttpmuxgo121`. (Net's
`net.http.wp_init_first` and `net.http.wp_initialize'`, interim axioms until 2026-12-16, are proved, #61.)

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`gryff_dist.Deployment`, Go's `gryffnet.Deployment` field by field),
the deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the
statement (`gryff_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Gryff.GeneratedProof.gryff.examples.gryffnet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace gryff_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `gryffnet.Deployment`: the master machine's address (where the replicas register), the
replica machines' addresses (`replicas[i]` runs replica machine `i`: its peers and clients reach it
there, the master its net/rpc server at its port plus 1000), the client machines' serve addresses
(`clients[c]` is client `c`'s). Which deployments the programs run is Go's `gryffnet.WellFormed`: 2 or 3
replicas, 1 to `2 ^ 18` clients, every address and every replica's net/rpc address valid
(`Net.addrOk`) and distinct from the others, every server's listening port no other address's; on any
other deployment every machine's program returns at once. -/
structure Deployment where
  master : GoString
  replicas : List GoString
  clients : List GoString

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

/-- **The deployment as a Go value**: the composite literal
`gryffnet.Deployment{Master: …, Replicas: []string{…}, Clients: []string{…}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let str (a : GoString) := KeyedElement none (ElementExpression go.string (Val #a))
  lit gryff.examples.gryffnet.Deployment.ty
    [fld go!"Master" go.string (Val #d.master),
     fld go!"Replicas" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.replicas.map str)),
     fld go!"Clients" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.clients.map str))]

variable [GoSemanticsFunctions]

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `gryffnet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `gryffnet.Orch(d)`;
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `gryffnet.Client(d, c)`;
* the master's machine (`σ (1 + d.clients.length)`): `gryffnet.Master(d)`;
* replica `i`'s machine (`σ (2 + d.clients.length + i)`, `i < d.replicas.length`):
  `gryffnet.Replica(d, i)`. -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (gryff.examples.gryffnet.initialize' #() ;; (@! gryff.examples.gryffnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Master) (deploymentLit d), σ (1 + d.clients.length)) ::
     (List.range d.replicas.length).map (fun (i : Nat) =>
      (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Replica) (deploymentLit d) #(W64 i),
        σ (2 + d.clients.length + i))))

end programs

end gryff_dist

/-! ## The statement -/

namespace gryff.examples.gryffnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def gryff_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [gryffnet_sem : gryff.examples.gryffnet.Assumptions]
    (d : gryff_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (gryff_dist.machines d σ) g rpcThreadBound remoteStepBound

end gryff.examples.gryffnet
end Perennial
