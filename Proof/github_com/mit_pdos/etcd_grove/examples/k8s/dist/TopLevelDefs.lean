/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the definitions its top-level statement is written in

The statement's definitions (the Spec file imports this module): the deployment as the programs receive
it (a Go value: `Deployment`, `deploymentLit`), the machines and their boot programs (`orchProg`,
`nodeProg`, `machines`; split by fault model for the crash statement, `memberMachines`, `orchMachines`,
`clientMachines`) and the counts of machines (`orchCount`, `Deployment.nodeCount`). The members'
programs, start states, bootstrap log, environment premises and bounds are etcd-dist's
(`Proof/.../examples/etcd/dist/TopLevelDefs.lean`), at the deployment's cluster. No premise is on the
deployment: every program checks it (Go's `dist.WellFormed`, the members `deployment.WellFormed` of the
cluster) and returns if it fails.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.k8s.dist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-! ## The deployment, as the programs receive it (Go's `dist.Deployment`, field by field)

These structures mirror `examples/k8s/dist`'s types field for field (Go's `int` as `w64`), and
`deploymentLit` is the composite literal of that value. Which deployments are well formed is the
programs' business (Go's `dist.WellFormed`); its Lean vocabulary is the proofs' (`DeploymentDefs.lean`). -/

/-- Go's `dist.Workload` (`dist.go`): its kind (`dist.Kind`, an `int`: `Store` 0, `Compactor` 1) and its
sizes: the store's unary clients and their operations each, its watchers and their watches each, its API
server machines; the compactor's rounds. -/
structure Workload where
  kind : w64
  clients : w64
  ops : w64
  watchers : w64
  wops : w64
  apiservers : w64
  rounds : w64

/-- Go's `dist.Deployment` (`deploy.go`): the etcd cluster (an etcd-dist deployment, run by the members),
the store and compactor workloads over it, and their client machines' addresses. -/
structure Deployment where
  cluster : etcd_dist.Deployment
  storeW : Workload
  compW : Workload
  storeAddrs : List GoString
  compAddrs : List GoString

/-- Go's `Store` and `Compactor` (`dist.Kind`). -/
def storeKind : w64 := W64 0
def compactorKind : w64 := W64 1

/-- Go's `CompactorMachines` (`compactor.go`: `1 + comp.Servers + 1`, the writer, `comp.Servers = 3` API
servers with a compactor of their own, and the process of the shared one). -/
def compactorMachines : Nat := 1 + 3 + 1

/-- How many client machines a workload has (Go's `NodeCount`, as an integer). -/
def Workload.nodeCountZ (w : Workload) : Int :=
  if w.kind = storeKind then sint.Z w.apiservers
  else if w.kind = compactorKind then compactorMachines
  else 0

/-- **How many client machines `d` has**: Go's `NodeCount(d.StoreW) + NodeCount(d.CompW)` (the store's
API server machines, then the compactor's), `0` if negative. `Deployment.Node` names exactly these on a
well-formed deployment; on a deployment `WellFormed` refuses, every machine returns at once. -/
def Deployment.nodeCount (d : Deployment) : Nat :=
  (d.storeW.nodeCountZ + d.compW.nodeCountZ).toNat

/-- **The number of orchestrator machines**: one per workload (Go's `StoreWorkload`, `CompactorWorkload`). -/
def orchCount : Nat := 2

/-! ## The programs

Every machine's program receives the **whole deployment** as a Go value (`deploymentLit d`) and its own
index; the k8s machines first check it (Go's `dist.WellFormed`), returning at once if it fails
(`TestWellFormed`: the check passes on the test's deployments and refuses malformed ones), the members
check the cluster (etcd-dist's `deployment.WellFormed`). -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **The deployment as a Go value**: the composite literal `dist.Deployment{Cluster: <the cluster's
literal, etcd_dist.deploymentLit>, StoreW: dist.Workload{Kind: …, Clients: …, Ops: …, Watchers: …,
WOps: …, Apiservers: …, Rounds: …}, CompW: …, StoreAddrs: []string{…}, CompAddrs: []string{…}}`,
field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let str (s : GoString) := ElementExpression go.string (Val #s)
  let lit (t : go.GoType) (es : List keyed_element) := App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  let workloadE (w : Workload) := lit dist.Workload.ty
    [fld go!"Kind" dist.Kind.ty (Val #w.kind), fld go!"Clients" go.int (Val #w.clients),
     fld go!"Ops" go.int (Val #w.ops), fld go!"Watchers" go.int (Val #w.watchers),
     fld go!"WOps" go.int (Val #w.wops), fld go!"Apiservers" go.int (Val #w.apiservers),
     fld go!"Rounds" go.int (Val #w.rounds)]
  let addrsE (addrs : List GoString) := lit (go.GoType.SliceType go.string) (addrs.map (fun a => KeyedElement none (str a)))
  lit dist.Deployment.ty
    [fld go!"Cluster" github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment.ty
       (etcd_dist.deploymentLit d.cluster),
     fld go!"StoreW" dist.Workload.ty (workloadE d.storeW),
     fld go!"CompW" dist.Workload.ty (workloadE d.compW),
     fld go!"StoreAddrs" (go.GoType.SliceType go.string) (addrsE d.storeAddrs),
     fld go!"CompAddrs" (go.GoType.SliceType go.string) (addrsE d.compAddrs)]

variable [GoSemanticsFunctions]

/-- **Member `i`'s machine's boot program**: etcd-dist's member program on the cluster, unchanged
(`server`'s initialization, then `server.MainDeployment(d.Cluster, i)`), its members given their cluster
(`--initial-cluster`): a discovery service of `d.cluster` is not run, and not used. -/
def serverProg (d : Deployment) (i : Nat) : Expr := etcd_dist.serverProg d.cluster.withoutDiscovery i

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **Workload `j`'s orchestrator machine's boot program** (`0` the store, `1` the compactor): `dist`'s
initialization, then `dist.Orchestrator(d, j)` (`dist.WellFormed(d)`, then `MainReady` of workload `j`
with the members' client addresses and the workload's client machines' addresses). -/
def orchProg (d : Deployment) (j : Nat) : Expr :=
  dist.initialize' #() ;;
  App (App (Val (@! dist.Orchestrator)) (deploymentLit d)) (Val #(W64 j))

open github_com.mit_pdos.etcd_grove.examples.k8s in
/-- **The `n`-th client machine's boot program** (the store's API server machines, then the compactor's
writer and API server machines): `dist`'s initialization, then `dist.NodeDeployment(d, n)`
(`dist.WellFormed(d)`, then `NodeMain`: client machine `c` of workload `j`). -/
def nodeProg (d : Deployment) (n : Nat) : Expr :=
  dist.initialize' #() ;;
  App (App (Val (@! dist.NodeDeployment)) (deploymentLit d)) (Val #(W64 n))

/-- **Every machine of the deployment**, with their start states: the members' (`σs`, in the cluster's
members' order), the two orchestrators' (`σo`), the client machines' (`σn`). -/
def machines (d : Deployment) (σs σo σn : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ)) ++
  σo.mapIdx (fun j σ => (orchProg d j, σ)) ++
  σn.mapIdx (fun n σ => (nodeProg d n, σ))

/-! ### The machines split by fault model (`k8s_robust.spec`)

The crash statement lets the members crash and restart and keeps every k8s machine up, so it names the
members' machines (`Robust`'s `crashing` list) apart from the orchestrators' and client machines'
(its `stable` list). Together, in this order, they are `machines` (`machines_eq_split`). -/

/-- **The members' machines** (the crashing ones in `k8s_robust.spec`), with their start states `σs`, in
the cluster's members' order: etcd-dist's member program on the cluster (`serverProg`). -/
def memberMachines (d : Deployment) (σs : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (serverProg d i, σ))

/-- **The two orchestrator machines**, with their start states `σo` (`orchProg`). -/
def orchMachines (d : Deployment) (σo : List state) : List (Expr × state) :=
  σo.mapIdx (fun j σ => (orchProg d j, σ))

/-- **The client machines** (the store's API server machines, then the compactor's), with their start
states `σn` (`nodeProg`). -/
def clientMachines (d : Deployment) (σn : List state) : List (Expr × state) :=
  σn.mapIdx (fun n σ => (nodeProg d n, σ))

/-- `machines` is the members' machines, then the orchestrators', then the client machines'. -/
theorem machines_eq_split (d : Deployment) (σs σo σn : List state) :
    machines d σs σo σn = memberMachines d σs ++ (orchMachines d σo ++ clientMachines d σn) := by
  simp only [machines, memberMachines, orchMachines, clientMachines, List.append_assoc]

/-- The members' machines are etcd-dist's at the cluster (`etcd_dist.servers`). -/
theorem memberMachines_eq (d : Deployment) (σs : List state) :
    memberMachines d σs = etcd_dist.servers d.cluster.withoutDiscovery σs := rfl

/-- A machine's start state is one of the statement's (env80, 2026-12-02: for the per-machine
environment premises). -/
theorem machines_env {d : Deployment} {σs σo σn : List state} {m : Expr × state}
    (hm : m ∈ machines d σs σo σn) : m.2 ∈ σs ++ σo ++ σn := by
  simp only [machines, List.mem_append, List.mem_mapIdx] at hm
  simp only [List.mem_append]
  rcases hm with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl (List.getElem_mem hk))
  · exact Or.inl (Or.inr (List.getElem_mem hk))
  · exact Or.inr (List.getElem_mem hk)

end programs

end k8s_dist
end EtcdGrove
end Perennial

end
