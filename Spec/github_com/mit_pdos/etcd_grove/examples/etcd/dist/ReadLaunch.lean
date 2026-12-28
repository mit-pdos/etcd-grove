/- The optional stable read proxy in examples/etcd/dist/run.go.
   The launch plan selects a prefix within the KV workload. All machines
   keep their original deployment argument and each checks it in Go. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentDefs
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readlaunch
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch

def serveProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (proxy : GoString) : Expr :=
  initialize' #() ;;
  App (App (Val (@! Serve)) (deploymentLit d)) (Val #proxy)

def nodeProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (n : Nat) (proxy : GoString) : Expr :=
  initialize' #() ;;
  App (App (App (Val (@! Node)) (deploymentLit d)) (Val #(W64 n))) (Val #proxy)

def routedProg [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (p : GoString) (count n : Nat) : Expr :=
  match d.nodeList[n]? with
  | some (w, i, _) =>
    if w.kind = W64 0 ∧ i < count then nodeProg d n p else etcd_dist.nodeProg d n
  | none => etcd_dist.nodeProg d n

def stable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (p : GoString) (count : Nat) (σc σn : List state) (σp : state) :
    List (Expr × state) :=
  clients d σc ++ σn.mapIdx (fun n σ => (routedProg d p count n, σ)) ++ [(serveProg d p, σp)]


/-- The optional machine has the same start requirements as a client. -/
structure Plan [GooseExts] where
  addr : GoString
  count : Nat
  initial : state

/-- The proxy must also avoid every listener reserved for a joining process
when the deployment contains a membership workload. -/
def Plan.enabled [GooseExts] (r : Plan) (d : Deployment) : Prop :=
  d.cfg.auth = false ∧ Net.addrOk r.addr = true ∧ r.addr ∉ d.addrs ∧
  (d.hasMembership → r.addr ∉ d.joining.addrs) ∧
  r.addr.length ≤ typed.maxLen ∧ 0 < r.count ∧
  ∃ w ∈ d.workloads, w.kind = W64 0 ∧ (r.count : Int) ≤ sint.Z w.clients

def starts [GooseExts] [ElemExt Fs.fsExt] (plan : Option Plan) : Prop :=
  ∀ r ∈ plan, ClientStart r.initial ∧
    (extLocal Fs.fsExt r.initial.world).env go!"GRPC_BINARY_LOG_FILTER" = go!""

open Classical in
def programs [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
    (d : Deployment) (σc σn : List state) : Option Plan → List (Expr × state)
  | none => clients d σc ++ nodeMachines d σn
  | some r =>
    if r.enabled d then stable d r.addr r.count σc σn r.initial
    else clients d σc ++ nodeMachines d σn

end Perennial.EtcdGrove.readlaunch
