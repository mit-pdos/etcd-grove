/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the deployment, its programs and the bounds (statement vocabulary)

The part of etcd-dist's statement definitions that is the deployment itself (KC-5, 2026-12-01: moved
verbatim from `Proof/.../examples/etcd/dist/TopLevelDefs.lean`, which imports this module, so that other
examples' statement files can hold their own trusted definitions over it without a Proof-tree import):
the deployment as the programs receive it (a Go value: `Deployment`, `deploymentLit`), the machines and
their boot programs (`serverProg`, `clientProg`, `nodeProg`, `machines`) and the two bounds
(`etcdThreads`, `etcdSteps`). The rest (bootstrap's results, start states, environment premises, the
ghost state) stays in `TopLevelDefs.lean`.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

/-! ## The deployment, as the programs receive it (Go's `deployment.Deployment`, field by field)

The statement quantifies over the Go value every machine's program receives: these structures mirror
`examples/etcd/dist/deployment`'s types field for field (Go's `int`/`int64`/`uint64` as `w64`), and
`deploymentLit` is the composite literal of that value. What a deployment means (the workloads, the
compactor, which deployments are well formed) is the programs' own business (Go's
`deployment.WellFormed`); its Lean vocabulary is the proofs' (`DeploymentDefs.lean`), not the
statement's. -/

/-- Go's `deployment.Member`: a member's name (its data directory `/tmp/etcd-grove-data/<name>.etcd`,
its WAL area `/tmp/etcd-grove-wal/<name>.etcd`), its peer address (its one peer URL `http://peer`, served
by its peer handler) and its client address (served by etcd's gRPC API). -/
structure Member where
  name : GoString
  peer : GoString
  client : GoString

/-- Go's `deployment.ServerCfg`: the auto-compactor's mode and retention (off when the retention is 0),
the snapshot count, the catch-up entries, the simple token provider (in a well-formed deployment, on exactly when
an auth workload, `auth` or `authLease`, runs: `typed.Deployment.WellFormed`, §27.7 Q1). -/
structure ServerCfg where
  compactorMode : GoString
  retention : w64
  snapCount : w64
  catchUp : w64
  auth : Bool

/-- Go's `deployment.Workload`: its kind (`deployment.Kind`, an `int`: `KV` 0, `Watch` 1, `Cache` 2,
`Compact` 3, `PutGet` 4, `Auth` 5, `AuthLease` 6, `LeaseRead` 7, `LeaseCatchup` 8, `LeaseExpiry` 9,
`Durable` 10) and its two parameters. -/
structure Workload where
  kind : w64
  clients : w64
  ops : w64

/-- Go's `deployment.Deployment`: the members (in the initial cluster's order), the token, the server
configuration, the workloads (each run by an orchestrator machine) and, per workload, its client
machines' addresses. -/
structure Deployment where
  members : List Member
  token : GoString
  cfg : ServerCfg
  workloads : List Workload
  nodes : List (List GoString)

/-! ## The programs

Every machine's program receives the **whole deployment** as a Go value (`deploymentLit d`) and its own
index, and first checks the deployment (Go's `deployment.WellFormed`), returning at once if it fails
(rule: a premise the program can check is the program's, with a Go test that the check passes and the
real path runs: `TestWellFormed`, `TestDist`). So the statement has no premise on the deployment: on a
malformed one every machine stops after its check. -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- **The deployment as a Go value**: the composite literal
`deployment.Deployment{Members: []deployment.Member{{Name: …, Peer: …, Client: …}, …}, Token: …,
Cfg: deployment.ServerCfg{…}, Workloads: []deployment.Workload{{Kind: …, Clients: …, Ops: …}, …},
Nodes: [][]string{{…}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let str (s : GoString) := ElementExpression go.string (Val #s)
  let lit (t : go.GoType) (es : List keyed_element) := App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  let memberE (m : Member) := KeyedElement none (ElementExpression deployment.Member.ty
    (lit deployment.Member.ty [fld go!"Name" go.string (Val #m.name), fld go!"Peer" go.string (Val #m.peer),
      fld go!"Client" go.string (Val #m.client)]))
  let workloadE (w : Workload) := KeyedElement none (ElementExpression deployment.Workload.ty
    (lit deployment.Workload.ty [fld go!"Kind" deployment.Kind.ty (Val #w.kind),
      fld go!"Clients" go.int (Val #w.clients), fld go!"Ops" go.int (Val #w.ops)]))
  let nodesE (ns : List GoString) := KeyedElement none (ElementExpression (go.GoType.SliceType go.string)
    (lit (go.GoType.SliceType go.string) (ns.map (fun n => KeyedElement none (str n)))))
  lit deployment.Deployment.ty
    [fld go!"Members" (go.GoType.SliceType deployment.Member.ty)
       (lit (go.GoType.SliceType deployment.Member.ty) (d.members.map memberE)),
     fld go!"Token" go.string (Val #d.token),
     fld go!"Cfg" deployment.ServerCfg.ty
       (lit deployment.ServerCfg.ty [fld go!"CompactorMode" go.string (Val #d.cfg.compactorMode),
         fld go!"Retention" go.int64 (Val #d.cfg.retention), fld go!"SnapCount" go.uint64 (Val #d.cfg.snapCount),
         fld go!"CatchUp" go.uint64 (Val #d.cfg.catchUp), fld go!"Auth" go.bool (Val #d.cfg.auth)]),
     fld go!"Workloads" (go.GoType.SliceType deployment.Workload.ty)
       (lit (go.GoType.SliceType deployment.Workload.ty) (d.workloads.map workloadE)),
     fld go!"Nodes" (go.GoType.SliceType (go.GoType.SliceType go.string))
       (lit (go.GoType.SliceType (go.GoType.SliceType go.string)) (d.nodes.map nodesE))]

variable [GoSemanticsFunctions]

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- **Member `i`'s machine's boot program**: `server`'s initialization, then
`server.MainDeployment(d, i)` (`deployment.WellFormed(d)`, then `server.Main` of member `i`'s
configuration, `server.ConfigOf(d, i)`): the same expression at the first start and after every crash
(etcd's `NewServer` restarts from the WAL). -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  server.initialize' #() ;;
  App (App (Val (@! server.MainDeployment)) (deploymentLit d)) (Val #(W64 i))

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- **Workload `j`'s orchestrator machine's boot program**: `client`'s initialization, then
`client.Orchestrator(d, j)` (`deployment.WellFormed(d)`, then `client.MainReady` of workload `j` with the
members' client addresses and the workload's client machines' addresses, D8). -/
def clientProg (d : Deployment) (j : Nat) : Expr :=
  client.initialize' #() ;;
  App (App (Val (@! client.Orchestrator)) (deploymentLit d)) (Val #(W64 j))

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- **The `n`-th client machine's boot program** (in `nodeList`'s order): `client`'s initialization,
then `client.NodeDeployment(d, n)` (`deployment.WellFormed(d)`, then `client.NodeMain`: client machine
`c` of workload `w`, listening at its address, D8). -/
def nodeProg (d : Deployment) (n : Nat) : Expr :=
  client.initialize' #() ;;
  App (App (Val (@! client.NodeDeployment)) (deploymentLit d)) (Val #(W64 n))

/-- The members' machines, with their start states `σs`, in the members' order. -/
def servers (d : Deployment) (σs : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ))

/-- The workloads' orchestrator machines, with their start states `σc`, in the workloads' order. -/
def clients (d : Deployment) (σc : List state) : List (Expr × state) :=
  σc.mapIdx (fun j σ => (clientProg d j, σ))

/-- The workloads' client machines, with their start states `σn`, in `nodeList`'s order. -/
def nodeMachines (d : Deployment) (σn : List state) : List (Expr × state) :=
  σn.mapIdx (fun n σ => (nodeProg d n, σ))

/-- **Every machine of the deployment**: the members', then the orchestrators', then the client
machines'. -/
def machines (d : Deployment) (σs σc σn : List state) : List (Expr × state) :=
  servers d σs ++ clients d σc ++ nodeMachines d σn

end programs

/-! ## The bounds -/

/-- **The statements' thread bound** (`Robust`'s `threads`): the executions covered are those along which
every machine keeps fewer than `etcdThreads` live threads. It is the logic's thread bound on every machine
(`Net.robust_of_distBootILT`): at least the levels of a thread token a serving member uses (`srvLevelK =
5`), at most the `2 ^ 28` the server's and the clients' specs cap it by (their reader-slot pools and
`RWMutex` readers; `notes/etcd-dist-plan.md` §14). -/
def etcdThreads : Nat := 2 ^ 28

/-- **The statements' step bound** (`Robust`'s `bound`): the executions covered are those of fewer than
`etcdSteps` steps. It is the cap on the proofs' time receipts (`receiptBound ≤ 2 ^ 48`), the highest the
specs allow, for three lifetime counters of the Go code: etcd's request-id generator (`idutil`) issues
`prefix | (suffix mod 2 ^ 48)`, distinct only for fewer than `2 ^ 48` ids per generator; the mvcc store's
changes (revisions, compactions) are counted below `2 ^ 48`; and the auth store's admin requests, one
receipt each (its fuel), stay below `2 ^ 48`, which keeps its revision and its permissions within their
bounds (`auth/Fuel.lean`; `notes/etcd-dist-plan.md` §14). -/
def etcdSteps : Nat := 2 ^ 48

end etcd_dist
end EtcdGrove
end Perennial

end
