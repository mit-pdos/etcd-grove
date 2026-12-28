/-
**A cluster started in one process, as a deployment** (#34, 2026-12-28): `clusterD ms token` is the `etcd_dist.Deployment`
of the members `ms` and the cluster token `token`, so that the facts about what Go's `bootstrap` computes for a deployment
(`etcd_dist.BootFacts`, `distPs`, `distCtxs`: `etcd/dist/TopLevelDefs.lean`) are stated once, for `etcd_robust`'s machines and
for the clusters a program starts itself (`k8s_robust_single_process`). Only the members' names and peer addresses and the
token are read by them. Lean-first; a defs module (the statement's).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section pure
variable [GooseExts]

/-- **The cluster of the members `ms` with the token `token`, as a deployment**: no workload, no client machine, the
compactor and the token provider off, the database's quota etcd's default (`quota` 0), and no member stops (`stopAfter` 0). -/
def clusterD (ms : List GMember) (token : GoString) : etcd_dist.Deployment where
  members := ms.map (fun m => ⟨m.Name', m.Peer', m.Client', false, [], W64 0⟩)
  token := token
  cfg := ⟨[], W64 0, W64 1, W64 1, false, W64 0, W64 0, false, W64 0⟩
  workloads := []
  nodes := []

/-- **What Go's `bootstrap` computes at a first start of the cluster** (`etcd_dist.BootFacts`, `etcd_robust_nocrash`'s: `boot`
is the node API's bootstrap log of the peers and contexts Go computes, the peers' 16 low bits distinct and not `0`), **and no
member's id one of raft's two local message targets** (`math.MaxUint64`, `math.MaxUint64 - 1`: raft's `Config.validate`
refuses them and etcd's start panics; `etcd_robust`'s programs check it, `Deployment.WellFormed`). -/
def ClusterBoot (ms : List GMember) (token : GoString) (boot : List LogEntry) : Prop :=
  etcd_dist.BootFacts (clusterD ms token) boot ∧
    ∀ id ∈ (clusterD ms token).ids, id ≠ W64 18446744073709551615 ∧ id ≠ W64 18446744073709551614

end pure

end etcdstart
end EtcdGrove
end Perennial

end
