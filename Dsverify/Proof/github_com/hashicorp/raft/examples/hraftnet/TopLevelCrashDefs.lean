/- Lean-first (no Rocq counterpart).

The hraft kit's crash deployment (`hraft_robust`; notes/dsv-hraft.md, "hraft_robust"): its
machines' programs over the net extension and the Linux file extension (`kvraftExts`), the
definitions the statement (`Spec/.../hraftnet/TopLevelRobustness.lean`, `hraft_robust.spec`) names
beyond `TopLevelDefs.lean`'s: the servers here are the restartable ones (package `rserver`), the
orchestrator and the clients the same programs (`orchProg`, `clientProg`).
-/
module

public import GooseLang.Ext.NetFs.Adequacy
public import Dsverify.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet.rserver
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelDefs

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI NetFs

namespace github_com.hashicorp.raft.examples.hraftnet

section fs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasFs

/-- A machine's Linux file system: the file extension's local state. -/
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

/-- The restartable servers' data directory (`rserver.DataDir`). -/
def hraftDataDir : GoString := go!"/var/lib/hraft"

end fs

end github_com.hashicorp.raft.examples.hraftnet

namespace hraft_dist

section programs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **Server `i`'s restartable machine's program** (raft server `i + 1`): `rserver`'s
initialization, then `rserver.ServerR(d, i, "/var/lib/hraft")` (`hraftnet.WellFormed(d)` and
`i < len(d.Servers)`, then raft over stores kept in the data directory, at `d.Servers[i]`'s
addresses): the same expression at the first start and after every crash. -/
def rserverProg (d : Deployment) (i : Nat) : Expr :=
  hraftnet.rserver.initialize' #() ;;
  App (App (App (Val (@! hraftnet.rserver.ServerR)) (deploymentLit d)) (Val #(W64 i)))
    (Val #hraftnet.hraftDataDir)

/-- **The machines that crash**: server `i`'s restartable machine, from the local state
`σ (1 + d.clients.length + i)` (`i < d.servers.length`; `machines`' numbering). -/
def crashServers (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (List.range d.servers.length).map (fun i => (rserverProg d i, σ (1 + d.clients.length + i)))

/-- **The machines that never crash**: the orchestrator (`σ 0`) and client `c`'s machine
(`σ (1 + c)`, `c < d.clients.length`), the no-crash deployment's programs. -/
def stableMachines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) :: (List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c)))

end programs

end hraft_dist
end Perennial
