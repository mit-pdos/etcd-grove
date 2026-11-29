/- Lean-first (no Rocq counterpart).

# The hraft kit: the definitions its top-level statements are written in

The definitions `Spec/.../hraftnet/TopLevelRobustness.lean` names (notes/dsv-hraft.md, "The
deployment"): the deployment as the programs receive it (a Go value: `hraft_dist.Deployment`,
`deploymentLit`), the machines' programs (`orchProg`, `clientProg`, `serverProg`), the machines
(`hraft_dist.machines`) and the two bounds. Hand-written (etcd/dist's pattern, its
`TopLevelDefs.lean`): there is no premise on the deployment, since every program checks it first
(Go's `hraftnet.WellFormed`) and returns at once if it fails.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Dsverify.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace hraft_dist

/-! ## The deployment, as the programs receive it (Go's `hraftnet.Deployment`, field by field) -/

/-- Go's `hraftnet.Member`: a server machine's net/rpc address (raft's RPCs and the API) and its
configuration listener's address. -/
structure Member where
  rpc : GoString
  conf : GoString

/-- Go's `hraftnet.Deployment`: the server machines (`servers[i]` is raft server `i + 1`'s) and the
client machines' addresses (`clients[c]` is client `c`'s). Which deployments the programs run is
Go's `hraftnet.WellFormed`: 1 to `MaxServers` (255) servers, 1 to `MaxClients` (8) clients, every
address valid (`Net.addrOk`) and distinct from the others; on any other deployment every machine's
program returns at once. -/
structure Deployment where
  servers : List Member
  clients : List GoString

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.hashicorp.raft.examples in
/-- **The deployment as a Go value**: the composite literal
`hraftnet.Deployment{Servers: []hraftnet.Member{{RPC: …, Conf: …}, …}, Clients: []string{…}}`,
field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  let memberE (m : Member) := KeyedElement none (ElementExpression hraftnet.Member.ty
    (lit hraftnet.Member.ty [fld go!"RPC" go.string (Val #m.rpc), fld go!"Conf" go.string (Val #m.conf)]))
  lit hraftnet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType hraftnet.Member.ty)
       (lit (go.GoType.SliceType hraftnet.Member.ty) (d.servers.map memberE)),
     fld go!"Clients" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string)
         (d.clients.map (fun a => KeyedElement none (ElementExpression go.string (Val #a)))))]

variable [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **The orchestrator's machine's program**: `hraftnet`'s initialization, then `hraftnet.Orch(d)`
(`WellFormed(d)`, then: the first configuration's size drawn and sent, the admin, `remote.Check`
of the clients' operations). -/
def orchProg (d : Deployment) : Expr :=
  hraftnet.initialize' #() ;;
  App (Val (@! hraftnet.Orch)) (deploymentLit d)

open github_com.hashicorp.raft.examples in
/-- **Client `c`'s machine's program**: `hraftnet`'s initialization, then `hraftnet.Client(d, c)`
(`WellFormed(d)` and `c < len(d.Clients)`, then `remote.ServeClient` at `d.Clients[c]`). -/
def clientProg (d : Deployment) (c : Nat) : Expr :=
  hraftnet.initialize' #() ;;
  App (App (Val (@! hraftnet.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.hashicorp.raft.examples in
/-- **Server `i`'s machine's program** (raft server `i + 1`, servers that never crash):
`hraftnet`'s initialization, then `hraftnet.Server(d, i)` (`WellFormed(d)` and `i < len(d.Servers)`,
then raft over in-memory stores, at `d.Servers[i]`'s addresses). -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  hraftnet.initialize' #() ;;
  App (App (Val (@! hraftnet.Server)) (deploymentLit d)) (Val #(W64 i))

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`), server `i`'s
machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) ::
    ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
     (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i))))

end programs

/-- **The deployment the kit ran at before the deployment value** (Go's `hraftnet.KitDeployment()`:
six servers, five clients, machine `k` at `10.77.k.1`, servers on machines 1..6 with net/rpc at port
7700 and the configuration at 7701, clients on machines 7..11 at port 7700): the statements'
corollaries `hraft_nocrash_robust_kit`/`hraft_robust_kit` instantiate the statements at it. -/
def kitDeployment : Deployment where
  servers := [⟨go!"10.77.1.1:7700", go!"10.77.1.1:7701"⟩, ⟨go!"10.77.2.1:7700", go!"10.77.2.1:7701"⟩,
    ⟨go!"10.77.3.1:7700", go!"10.77.3.1:7701"⟩, ⟨go!"10.77.4.1:7700", go!"10.77.4.1:7701"⟩,
    ⟨go!"10.77.5.1:7700", go!"10.77.5.1:7701"⟩, ⟨go!"10.77.6.1:7700", go!"10.77.6.1:7701"⟩]
  clients := [go!"10.77.7.1:7700", go!"10.77.8.1:7700", go!"10.77.9.1:7700", go!"10.77.10.1:7700",
    go!"10.77.11.1:7700"]

end hraft_dist

namespace github_com.hashicorp.raft.examples.hraftnet

/-- The step bound: the proof's (dsverify-lab hraft-4's receipt bound, `ReceiptBoundLe (2 ^ 62)`:
terms and indexes stay below `2 ^ 62`). -/
def hraftStepBound : Nat := 2 ^ 62

/-- The thread bound: the proof's (dsverify-lab hraft-4's D15: `goFunc`'s `WaitGroup` and the
`RWMutex` reader pools split into quarter thread tokens); below net/rpc's server's `2 ^ 31` and
net/http's first initialization's `2 ^ 30`. -/
def hraftThreadBound : Nat := 2 ^ 28

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
