/- Lean-first (no Rocq counterpart).

# The hraft kit's deployment, as the proofs see it

The statements' deployment `hraft_dist.Deployment` (`TopLevelDefs.lean`) and what the proofs say of
it (notes/dsv-hraft.md, "The deployment"):

* its derived lists: the servers' net/rpc addresses `srvA` (server `j`'s at `j - 1`), their
  configuration addresses `cfgA`, every address `addrs` (Go's `Deployment.Addrs()`: `srvA`, then
  `cfgA`, then the clients'), its sizes `ns` and `nc`;
* **`WF`**, the deployment Go's `hraftnet.WellFormed` accepts (1 to 255 servers, 1 to 8 clients, every
  address valid and distinct);
* **`deployRepr v D`**: the Go value `v` (`hraftnet.Deployment`) holds `D` (its slices point read-only
  to `D`'s members and client addresses; persistent).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelDefs
public import GooseLang.Ext.Net.Impl

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace hraft_dist

section pure
variable [GooseExts]

/-- The servers' net/rpc addresses (server `j`'s at index `j - 1`). -/
def Deployment.srvA (d : Deployment) : List GoString := d.servers.map Member.rpc

/-- The servers' configuration addresses (server `j`'s at index `j - 1`). -/
def Deployment.cfgA (d : Deployment) : List GoString := d.servers.map Member.conf

/-- Every address of `d` (Go's `Deployment.Addrs()`): the servers' net/rpc addresses, their
configuration addresses, the clients'. -/
def Deployment.addrs (d : Deployment) : List GoString := d.srvA ++ d.cfgA ++ d.clients

/-- The number of servers. -/
abbrev Deployment.ns (d : Deployment) : Nat := d.servers.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most servers (Go's `MaxServers`). -/
abbrev maxServers : Nat := 255

/-- The most clients (Go's `MaxClients`). -/
abbrev maxClients : Nat := 8

/-- **A well-formed deployment** (Go's `hraftnet.WellFormed`): 1 to 255 servers, 1 to 8 clients, every
address valid (`Net.addrOk`) and distinct from the others. -/
structure Deployment.WF (d : Deployment) : Prop where
  ns_pos : 1 ≤ d.ns
  ns_le : d.ns ≤ maxServers
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.ns ∧ d.ns ≤ maxServers ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧ d.addrs.Nodup ∧
      ∀ a ∈ d.addrs, Net.addrOk a = true)
    ⟨fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩, fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩⟩

theorem Deployment.srvA_length (d : Deployment) : d.srvA.length = d.ns := by simp [srvA]
theorem Deployment.cfgA_length (d : Deployment) : d.cfgA.length = d.ns := by simp [cfgA]

theorem Deployment.WF.srvA_nodup {d : Deployment} (h : d.WF) : d.srvA.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.nodup).1).1

theorem Deployment.WF.cfgA_nodup {d : Deployment} (h : d.WF) : d.cfgA.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.nodup).1).2.1

theorem Deployment.WF.clients_nodup {d : Deployment} (h : d.WF) : d.clients.Nodup :=
  (List.nodup_append.mp h.nodup).2.1

theorem Deployment.WF.srvA_ok {d : Deployment} (h : d.WF) : ∀ a ∈ d.srvA, Net.addrOk a = true :=
  fun a ha => h.ok a (by simp [addrs, ha])

theorem Deployment.WF.cfgA_ok {d : Deployment} (h : d.WF) : ∀ a ∈ d.cfgA, Net.addrOk a = true :=
  fun a ha => h.ok a (by simp [addrs, ha])

theorem Deployment.WF.clients_ok {d : Deployment} (h : d.WF) : ∀ a ∈ d.clients, Net.addrOk a = true :=
  fun a ha => h.ok a (by simp [addrs, ha])

/-- The kit's old deployment is well formed (by evaluation in the kernel). -/
theorem kitDeployment_wf : kitDeployment.WF := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold Deployment.addrs Deployment.srvA Deployment.cfgA kitDeployment; decide +kernel
  · unfold Deployment.addrs Deployment.srvA Deployment.cfgA kitDeployment; decide +kernel

end pure

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

/-- A member's Go value. -/
def Member.val (m : Member) : github_com.hashicorp.raft.examples.hraftnet.Member := ⟨m.rpc, m.conf⟩

/-- **The Go value `v` holds the deployment `D`** (persistent): its slices point read-only to `D`'s
members (their Go values) and to its client addresses. -/
def deployRepr (v : github_com.hashicorp.raft.examples.hraftnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(v.Servers' ↦*□ D.servers.map Member.val ∗ v.Clients' ↦*□ D.clients)

instance deployRepr_persistent (v : github_com.hashicorp.raft.examples.hraftnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

end repr

end hraft_dist
end Perennial
