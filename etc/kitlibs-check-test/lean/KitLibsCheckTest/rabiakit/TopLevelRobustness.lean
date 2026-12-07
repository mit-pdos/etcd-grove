-- Frozen copy (2026-12-01, notes/rabia-plain-plan.md step A) of the rabia kit's `TopLevelRobustness.lean` as landed
-- before rabia left the kits (Dsverify/Spec/rabia/examples/rabianet/TopLevelRobustness.lean, kitgen's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
/-
**The rabia kit, closed** (dsverify-lab's rabia-r1wake-1 on examples/lib/remote; notes/dsv-rabia.md):
twelve machines, none of which crashes -- the orchestrator (chooses a configuration at random and
sends it to every client machine and to the servers it names, then `remote.Check` of six clients'
eight operations against the key-value map with pending puts), six client machines (each waits for
the configuration, configures Rabia and connects its Rabia client endpoint, then
`remote.ServeClient`) and five server machines (each waits for the configuration and, if it is one
of its `n` servers, runs a Rabia server; rabia over TCP) -- deployed at `rabiaKitAddrs`
(`DistDeploy`: the addresses distinct and valid, no connection, no listener). In every execution
of fewer than `remoteStepBound` (`2 ^ 63`) steps, with any number of threads, no thread of any machine is stuck and none
has a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the
net extension allows.

**Premise** (at the bundle `remoteGF` the proof uses, for every machine's heap): go-redis v8's
initializer runs without panicking (`InitHyp`; its axiom review refuted it as an axiom,
`notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md`). Not premises: the functions of the
libraries translated with names only (zerolog's `New(nil)`, a logger's levels, events and `Msg`; gogo `proto`'s
`Register*` calls in `message`'s initialization; math/rand's `NewSource`/`New`/`(*rngSource).Int63`)
and the environment claim that nobody sends SIGINT or SIGTERM to the deployment's processes
(`signal.Notify(c, SIGINT, SIGTERM)` registers a channel that never receives) are per-function
trust-boundary axioms, and so are the initializers of zerolog, gogo `proto`, `gogoproto` and
`os/signal` (their `wp_initialize'`); every axiom the result rests on is listed in
`etc/tcb-collections/dsv-rabia.txt`. `log.Println` is proved from Perennial's trusted model of
`log`; `math/rand`'s initializer, package-level `Intn` and `(*Rand).Intn` from Perennial's code.
Proved in
`Dsverify/Proof/rabia/examples/rabianet/TopLevelRobustness.lean`.
-/
module

public import KitLibsCheckTest.rabiakit.TopLevelDefs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Net.Statement.DistDeploy
public import Robustness.Statement
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared
public import Proof.github_com.go_redis.redis.v8.Init

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace rabia.examples.rabianet

open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- A machine's heap over `remoteGF` at the deployment's Go local context `lctx` (the heaps the
proof makes, one per machine): the global ghost state `G` and the local `L`, its local context
`lctx`. The premises below hold of every such heap. -/
abbrev heapAt [lctx : GoLocalContext] (G : GooseGlobalGS HasLC.hasLC remoteGF)
    (L : GooseLocalGS remoteGF) : HeapGS HasLC.hasLC remoteGF :=
  ⟨G, { L with goose_go_local_context := lctx }⟩

/-- See the file header. -/
def rabia_remote_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [orch_sem : cmd.orch.Assumptions]
    [client0_sem : cmd.client0.Assumptions]
    [client1_sem : cmd.client1.Assumptions]
    [client2_sem : cmd.client2.Assumptions]
    [client3_sem : cmd.client3.Assumptions]
    [client4_sem : cmd.client4.Assumptions]
    [client5_sem : cmd.client5.Assumptions]
    [server1_sem : cmd.server1.Assumptions]
    [server2_sem : cmd.server2.Assumptions]
    [server3_sem : cmd.server3.Assumptions]
    [server4_sem : cmd.server4.Assumptions]
    [server5_sem : cmd.server5.Assumptions]
    [go.BasicIntoValInj],
    (∀ G L, letI := heapAt G L; github_com.go_redis.redis.v8.InitHyp remoteGF) →
    ∀ (σ : Nat → state) (g : GlobalState) (threads : Nat),
    DistDeploy rabiaKitAddrs (system σ) g →
    Robustness.Robust [] (system σ) g threads remoteStepBound

end rabia.examples.rabianet
end Perennial
