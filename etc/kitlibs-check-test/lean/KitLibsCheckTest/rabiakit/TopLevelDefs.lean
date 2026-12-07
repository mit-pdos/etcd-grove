-- Frozen copy (2026-12-01, notes/rabia-plain-plan.md step A) of the rabia kit's `TopLevelDefs.lean` as landed
-- before rabia left the kits (Dsverify/Proof/rabia/examples/rabianet/TopLevelDefs.lean, kitgen's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
/-
The rabia kit's deployment (notes/dsv-rabia.md): its twelve machines' boot programs and addresses,
the definitions its top-level statement (`Spec/rabia/examples/rabianet/TopLevelRobustness.lean`)
names (as paxos's `TopLevelDefs.lean`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.Net.Deploy
public import KitLibsCheckTest.rabiakit.cmd.orch
public import KitLibsCheckTest.rabiakit.cmd.client0
public import KitLibsCheckTest.rabiakit.cmd.client1
public import KitLibsCheckTest.rabiakit.cmd.client2
public import KitLibsCheckTest.rabiakit.cmd.client3
public import KitLibsCheckTest.rabiakit.cmd.client4
public import KitLibsCheckTest.rabiakit.cmd.client5
public import KitLibsCheckTest.rabiakit.cmd.server1
public import KitLibsCheckTest.rabiakit.cmd.server2
public import KitLibsCheckTest.rabiakit.cmd.server3
public import KitLibsCheckTest.rabiakit.cmd.server4
public import KitLibsCheckTest.rabiakit.cmd.server5
public import KitLibsCheckTest.rabiakit.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace rabia.examples.rabianet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- The boot program of a command: run its package's initializer `init`, then call its `main`. -/
def boot [GoGlobalContext] (init : val) (main : GoString) : Expr :=
  Seq (App (Val init) (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

/-- The system: the twelve machines, from the local states `σ i`: the orchestrator, client
machines 0..5, server machines 1..5 (each a command of `examples/rabianet/cmd`). -/
def system [GoGlobalContext] (σ : Nat → state) : List (Expr × state) :=
  [(boot cmd.orch.initialize' cmd.orch.main, σ 0), (boot cmd.client0.initialize' cmd.client0.main, σ 1), (boot cmd.client1.initialize' cmd.client1.main, σ 2), (boot cmd.client2.initialize' cmd.client2.main, σ 3), (boot cmd.client3.initialize' cmd.client3.main, σ 4), (boot cmd.client4.initialize' cmd.client4.main, σ 5), (boot cmd.client5.initialize' cmd.client5.main, σ 6), (boot cmd.server1.initialize' cmd.server1.main, σ 7), (boot cmd.server2.initialize' cmd.server2.main, σ 8), (boot cmd.server3.initialize' cmd.server3.main, σ 9), (boot cmd.server4.initialize' cmd.server4.main, σ 10), (boot cmd.server5.initialize' cmd.server5.main, σ 11)]

/-- The deployment's addresses: the server machines' proxy, network and configuration addresses
and the client machines' configuration addresses (`protoAddrs`, `Addrs.lean`), then the client
machines' addresses for the orchestrator's calls (`ClientAddrs()`). -/
def rabiaKitAddrs : List GoString := protoAddrs ++ (List.range nC).map cliAddr

end rabia.examples.rabianet
end Perennial
