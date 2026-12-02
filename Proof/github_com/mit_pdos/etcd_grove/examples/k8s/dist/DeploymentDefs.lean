/- Lean-first (no Rocq counterpart).

# `k8s/dist`: a deployment's Go value, and which deployments are well formed

The proofs' vocabulary of the deployment (the statement's is `TopLevelDefs.lean`):

- `deploymentRepr v d`: the Go value `v : dist.Deployment` holds `d` (persistent): its cluster holds `d`'s
  cluster (etcd-dist's `deploymentRepr`), its workloads are `d`'s, its address slices point read-only to
  `d`'s lists. The composite literal `deploymentLit d` evaluates to such a value.
- `Deployment.WellFormed d`: what Go's `dist.WellFormed` checks (`deploy.go`), as `WellFormed`'s spec
  states it on `err = nil`: the cluster etcd-dist's well-formed deployment with no auth, no etcd compactor
  and no etcd workload; the store workload's bounds (`Workload.StoreOk`); the compactor's kind and at least
  one round (`Workload.CompactorOk`); the backend quota bound (`Deployment.QuotaOk`); the address counts;
  every client machine address valid, of at most `maxLen` bytes, and distinct from each other and from the members'.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.k8s

section vals
variable [GooseExts]

/-- A workload's Go value. -/
def Workload.val (w : Workload) : dist.Workload :=
  ⟨w.kind, w.clients, w.ops, w.watchers, w.wops, w.apiservers, w.rounds⟩

/-- Go's `NodeCount(w)` (`dist.go`): the store's API server machines, the compactor's `CompactorMachines`,
`0` for another kind. -/
def distNodeCount (w : dist.Workload) : w64 :=
  if w.Kind' = W64 0 then w.Apiservers' else if w.Kind' = W64 1 then W64 5 else W64 0

/-- Go's `AddrCount(w)` (`dist.go`): the store's clients (`storeClients`, `Clients + Watchers` in Go's
wrapping arithmetic), otherwise `NodeCount(w)`. -/
def distAddrCount (w : dist.Workload) : w64 :=
  if w.Kind' = W64 0 then w.Clients' + w.Watchers' else distNodeCount w

end vals

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [deployment_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Assumptions]

/-- **The Go value `v` holds the deployment `d`** (persistent; see the file header). -/
def deploymentRepr (v : dist.Deployment) (d : Deployment) : IProp GF :=
  iprop(etcd_dist.deploymentRepr v.Cluster' d.cluster ∗
    ⌜v.StoreW' = d.storeW.val⌝ ∗ ⌜v.CompW' = d.compW.val⌝ ∗
    v.StoreAddrs' ↦*□ d.storeAddrs ∗ v.CompAddrs' ↦*□ d.compAddrs)

instance deploymentRepr_persistent (v : dist.Deployment) (d : Deployment) :
    Persistent (deploymentRepr (GF := GF) v d) := by
  unfold deploymentRepr; infer_instance

end repr

/-! ## Well-formed deployments (Go's `dist.WellFormed`) -/

/-- The store workload's clients: its unary clients, then its watchers (Go's `storeClients`). -/
def Workload.storeClients (w : Workload) : Int := sint.Z w.clients + sint.Z w.watchers

/-- **The store workload's bounds** (Go's `dist.WellFormed`): kind `Store`; every count non-negative; at
least one and fewer than `2 ^ 31` clients (unary clients and watchers); `1` to that many API server
machines; operations and watches per client below `2 ^ 29`; and the operation count
`Clients·Ops + Watchers·WOps` below `2 ^ 48` (lintest's; the history's size then stays below `2 ^ 62`). -/
def Workload.StoreOk (w : Workload) : Prop :=
  w.kind = storeKind ∧
  0 ≤ sint.Z w.clients ∧ 0 ≤ sint.Z w.watchers ∧ 0 ≤ sint.Z w.ops ∧ 0 ≤ sint.Z w.wops ∧
  1 ≤ w.storeClients ∧ w.storeClients < 2 ^ 31 ∧
  1 ≤ sint.Z w.apiservers ∧ sint.Z w.apiservers ≤ w.storeClients ∧
  sint.Z w.ops < 2 ^ 29 ∧ sint.Z w.wops < 2 ^ 29 ∧
  sint.Z w.clients * sint.Z w.ops + sint.Z w.watchers * sint.Z w.wops < 2 ^ 48

/-- **The compactor workload's** (Go's `dist.WellFormed`): kind `Compactor`, at least one round. -/
def Workload.CompactorOk (w : Workload) : Prop :=
  w.kind = compactorKind ∧ 1 ≤ sint.Z w.rounds

/-- **The backend quota bound** (Go's `dist.WellFormed`; the derivation is the Go comment on
`quotaWrites`): fewer than `2 ^ 20` compactor rounds, and the store's operations `Clients·Ops` plus
`8400` (`quotaRoundWrites`) writes per compactor round below `2 ^ 19 - 2 ^ 16` (`quotaWrites`: the
writes that, at one bbolt page each, keep the backend below etcd's 2 GiB quota with `2 ^ 16` pages
reserved). -/
def Deployment.QuotaOk (d : Deployment) : Prop :=
  sint.Z d.compW.rounds < 2 ^ 20 ∧
  sint.Z d.storeW.clients * sint.Z d.storeW.ops + sint.Z d.compW.rounds * 8400 < 2 ^ 19 - 2 ^ 16

/-- The members' addresses (each member's peer, then client address). -/
def Deployment.memberAddrs (d : Deployment) : List GoString :=
  d.cluster.members.flatMap (fun m => [m.peer, m.client])

/-- **A well-formed deployment** (see the file header). -/
def Deployment.WellFormed (d : Deployment) : Prop :=
  d.cluster.WellFormed ∧
  d.cluster.cfg.auth = false ∧ sint.Z d.cluster.cfg.retention = 0 ∧ d.cluster.workloads = [] ∧
  d.storeW.StoreOk ∧ d.compW.CompactorOk ∧ d.QuotaOk ∧
  (d.storeAddrs.length : Int) = d.storeW.storeClients ∧ d.compAddrs.length = compactorMachines ∧
  (∀ a ∈ d.storeAddrs ++ d.compAddrs, a.length ≤ etcd_dist.typed.maxLen ∧ Net.addrOk a = true) ∧
  (d.memberAddrs ++ d.storeAddrs ++ d.compAddrs).Nodup

end k8s_dist
end EtcdGrove
end Perennial

end
