/- Lean-first (no Rocq counterpart).

# The traced hraft deployment: the definitions its top-level statement is written in (#68 H2)

The definitions `Spec/.../antithesis/TopLevelRobustness.lean` names (notes/hraft-antithesis-plan.md,
H2): the deployment as the programs receive it (a Go value: `hraft_ant.Deployment`, `deploymentLit`),
the machines' programs (`orchProg`, `clientProg`, `serverProg`, `collectorProg`) and the machines
(`hraft_ant.machines`). As the kit's (`hraftnet/TopLevelDefs.lean`, whose `hraft_dist.Deployment` and
`hraft_dist.deploymentLit` the deployment's `Kit` field reuses), there is no premise on the deployment:
every program checks it first (Go's `antithesis.WellFormed`) and returns at once if it fails. The bounds
are the kit's (`hraftStepBound`, `hraftThreadBound`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelDefs
public import Dsverify.GeneratedProof.github_com.hashicorp.raft.examples.antithesis

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace hraft_ant

/-- Go's `antithesis.Deployment`: the kit's deployment (`hraft_dist.Deployment`: the server machines'
addresses, `kit.servers[i]` raft server `i + 1`'s, and the client machines'), the collector machine's
net/rpc address, and the run's pre-vote setting (every server's `PreVoteDisabled = !preVote`, and the
checker's constant `PreVote`). Which deployments the programs run is Go's `antithesis.WellFormed`: the
kit's (`hraftnet.WellFormed`: at most 255 servers, 1 to 8 clients, every address valid and distinct), at
least 3 servers (`MinServers`: the model's scope, `HashicorpRaft.tla`'s "three or more fixed voters"),
and the collector's address valid and distinct from the kit's; on any other deployment every machine's
program returns at once. -/
structure Deployment where
  kit : hraft_dist.Deployment
  collector : GoString
  preVote : Bool

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.hashicorp.raft.examples in
/-- **The deployment as a Go value**: the composite literal
`antithesis.Deployment{Kit: hraftnet.Deployment{…}, Collector: …, PreVote: …}`, field for field `d`
(`Kit` as the kit's `hraft_dist.deploymentLit`). -/
def deploymentLit (d : Deployment) : Expr :=
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  App (Val (GoInstruction (CompositeLiteral antithesis.Deployment.ty))) (LiteralValue
    [fld go!"Kit" hraftnet.Deployment.ty (hraft_dist.deploymentLit d.kit),
     fld go!"Collector" go.string (Val #d.collector),
     fld go!"PreVote" go.bool (Val #d.preVote)])

variable [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **The orchestrator's machine's program**: `antithesis`'s initialization, then `antithesis.Orch(d)`
(`WellFormed(d)`, then: the restricted admin, which forever asks a random server, or the leader one
names, for a leadership transfer, to the server raft picks or to a random one; and `remote.Check` of the
clients' operations, a number drawn at random from 1 to `MaxOps` each, against the kit's list model:
`hraftnet.RemoteCheck`). -/
def orchProg (d : Deployment) : Expr :=
  antithesis.initialize' #() ;;
  App (Val (@! antithesis.Orch)) (deploymentLit d)

open github_com.hashicorp.raft.examples in
/-- **Client `c`'s machine's program**: `antithesis`'s initialization, then `antithesis.Client(d, c)`
(`WellFormed(d)`, then the kit's client, `hraftnet.Client(d.Kit, c)`). -/
def clientProg (d : Deployment) (c : Nat) : Expr :=
  antithesis.initialize' #() ;;
  App (App (Val (@! antithesis.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.hashicorp.raft.examples in
/-- **Server `i`'s machine's program** (raft server `i + 1`, a machine that never crashes):
`antithesis`'s initialization, then `antithesis.Server(d, i)` (`WellFormed(d)` and
`i < len(d.Kit.Servers)`, then raft over in-memory stores, bootstrapped with every server a voter, no
snapshot store, its stores, state machine, transport and role traced to the collector at
`d.Collector`). -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  antithesis.initialize' #() ;;
  App (App (Val (@! antithesis.Server)) (deploymentLit d)) (Val #(W64 i))

open github_com.hashicorp.raft.examples in
/-- **The collector's machine's program**: `antithesis`'s initialization, then
`antithesis.Collector(d)` (`WellFormed(d)`, then the report service at `d.Collector`, which runs
`check.Checker.Next` on every report it takes and panics on a verdict). -/
def collectorProg (d : Deployment) : Expr :=
  antithesis.initialize' #() ;;
  App (Val (@! antithesis.Collector)) (deploymentLit d)

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`, `c < d.kit.clients.length`), server `i`'s
machine (`σ (1 + m + i)`, `i < d.kit.servers.length`, `m` the number of clients), the collector's
(`σ (1 + m + n)`, `n` the number of servers). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) ::
    ((List.range d.kit.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
     (List.range d.kit.servers.length).map (fun i => (serverProg d i, σ (1 + d.kit.clients.length + i))) ++
     [(collectorProg d, σ (1 + d.kit.clients.length + d.kit.servers.length))])

end programs

end hraft_ant

end Perennial
