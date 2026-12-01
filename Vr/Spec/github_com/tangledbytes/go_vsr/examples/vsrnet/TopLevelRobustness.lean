/- Lean-first (no Rocq counterpart).

**vr: a key-value store replicated by go-vsr (Viewstamped Replication) over Go's net** (dsverify-lab's
fork of tangledbytes/go-vsr and our driver, `examples/dsverify/vr`), **over every deployment** `d`
(`vr_dist.Deployment`, Go's `vsrnet.Deployment`: each server machine's go-vsr and configuration
addresses, each client machine's serve, configuration and go-vsr addresses), passed to every machine's
program as a Go value (`deploymentLit d`, `TopLevelDefs.lean`). Every program first checks `d` (Go's
`vsrnet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 13` clients, every address valid and distinct from
the others, and the servers' go-vsr addresses increasing in go-vsr's member order) and returns at once
if the check fails, so the statement takes no premise on `d`: on a malformed deployment every machine
stops after its check. The bounds: the configuration carries its number of replicas in one byte; the
proof bounds every message by the number of clients; go-vsr's replicas and clients sort their members
with `ipv4port.Less`, which orders different IPs by their first two bytes only, and a replica's ID is
its address's place in that order. The machines (`vr_dist.machines d σ`, from the local states `σ k`),
none of which crashes:

* the orchestrator (`σ 0`, `vsrnet.Orch(d)`): chooses a configuration (the replicas' heartbeat and the
  clients' request timeouts, at random; the number of replicas, the number of servers) and sends it to
  every client machine and every server, each until it acknowledges it; then `remote.Check` of the
  clients' operations, a number drawn at random from 1 to `Ops` (8) each, against the key-value map
  with pending puts (porcupine over `vsrnet.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `vsrnet.Client(d, c)`): waits for the configuration, makes its
  go-vsr client (ID `c + 1`, every server's go-vsr address a member), then `remote.ServeClient` at its
  serve address, an operation one request through that client, polled until its reply or a bound on
  the polls;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `vsrnet.Server(d, i)`): waits for
  the configuration, then runs go-vsr replica `i` (every server's go-vsr address a member) serving the
  key-value store `vsrkv`, its event loop forever. Every server is a replica.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; a put's value names its client (`"v<c>-<r>"`), so two clients never put the same value. A
put is the replicated operation `SET k v`, a get `GET k`, both through go-vsr's log; the store answers
a get with the key's value. An operation that gets no reply within its polls, or whose request could
not be sent, is unknown, and so is every later operation of its client (go-vsr's client keeps the
request pending). The model (`Model()`) accepts a history only if its operations can be put in one
order, consistent with real time (an operation that returned before another was called comes first),
in which every answered put sets its key to its value, every answered get returns its key's value at
its point (nothing if it has none), and every put of unknown outcome takes effect once, at some point
after its call, or never. So a get that returns a value no put of its key wrote, a value overwritten
before the get was called, or nothing after an answered put of its key, is rejected. A get of unknown
outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none has
a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); the replicas' and
clients' own panics (go-vsr's assertions, an index out of range) are excluded too.

**The bounds** are the proof's. Steps: remote's clock hands out one receipt per step and its counters
must not wrap (`remoteStepBound`, `Vr/Proof/Bounds.lean`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen by
the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to be
a fresh Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`vsrnet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the driver
(`Vr/Code/github_com/tangledbytes/`), the `encoding/json` model (`models/encoding/json`) with the codec
generated from `examples/vsrnet/json.toml` (`models/json/jsongen.py`), the `log/slog` model (translated
with its bodies); the axioms the proof rests on are listed in `etc/tcb-collections/vr.txt` (none).
-/
module

public import Vr.Proof.Bounds
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.TopLevelDefs

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def vr_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [vsrnet_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
    (d : vr_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (vr_dist.machines d σ) g threads remoteStepBound

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
