-- Frozen copy (2026-12-01, notes/paxos-plain-plan.md step A) of the paxos kit's `TopLevelDefs.lean` as landed
-- before paxos left the kits (Dsverify/Proof/github_com/xiang90/paxos/examples/paxosnet/TopLevelDefs.lean, kitgen's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
/-
The paxos kit's deployment (notes/dsv-paxos.md): its ten machines' boot programs and addresses, the
definitions its top-level statement (`Spec/.../paxosnet/TopLevelRobustness.lean`) names.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.Net.Deploy
public import KitLibsCheckTest.paxoskit.cmd.orch
public import KitLibsCheckTest.paxoskit.cmd.client0
public import KitLibsCheckTest.paxoskit.cmd.client1
public import KitLibsCheckTest.paxoskit.cmd.client2
public import KitLibsCheckTest.paxoskit.cmd.client3
public import KitLibsCheckTest.paxoskit.cmd.server1
public import KitLibsCheckTest.paxoskit.cmd.server2
public import KitLibsCheckTest.paxoskit.cmd.server3
public import KitLibsCheckTest.paxoskit.cmd.server4
public import KitLibsCheckTest.paxoskit.cmd.server5
public import KitLibsCheckTest.paxoskit.Addrs
public import Net.Statement.DistDeploy
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.xiang90.paxos.examples.paxosnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- The boot program of a command: run its package's initializer `init`, then call its `main`. -/
def boot [GoGlobalContext] (init : val) (main : GoString) : Expr :=
  Seq (App (Val init) (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

/-- The system: the ten machines, from the local states `σ i`: the orchestrator, client machines
0..3, servers 1..5 (each a command of `examples/paxosnet/cmd`). -/
def system [GoGlobalContext] (σ : Nat → state) : List (Expr × state) :=
  [(boot cmd.orch.initialize' cmd.orch.main, σ 0), (boot cmd.client0.initialize' cmd.client0.main, σ 1), (boot cmd.client1.initialize' cmd.client1.main, σ 2), (boot cmd.client2.initialize' cmd.client2.main, σ 3), (boot cmd.client3.initialize' cmd.client3.main, σ 4), (boot cmd.server1.initialize' cmd.server1.main, σ 5), (boot cmd.server2.initialize' cmd.server2.main, σ 6), (boot cmd.server3.initialize' cmd.server3.main, σ 7), (boot cmd.server4.initialize' cmd.server4.main, σ 8), (boot cmd.server5.initialize' cmd.server5.main, σ 9)]

/-- The deployment's addresses: the paxos nodes' (`PaxosAddrs()`) and the client machines'
(`ClientAddrs()`). -/
def paxosKitAddrs : List GoString := github_com.xiang90.paxos.addrs ++ clientAddrs

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
