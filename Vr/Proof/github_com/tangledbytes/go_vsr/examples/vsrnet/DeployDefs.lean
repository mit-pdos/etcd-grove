/- Lean-first (no Rocq counterpart).

# vr's deployment, as the proofs see it

The statement's deployment `vr_dist.Deployment` (`Vr/Spec/.../vsrnet/TopLevelRobustness.lean`) and what the proofs say of it:

* its derived lists: every address `addrs` (Go's `Deployment.Addrs()`: the servers' go-vsr
  addresses, their configuration addresses, the clients' serve, configuration and go-vsr
  addresses), the go-vsr addresses `vsrAddrs` (the clients', then the servers': the addresses whose
  protocol is go-vsr's), the members `members` (the servers' go-vsr addresses), the configuration
  addresses `cfgAddrs` (the clients', then the servers'), the serve addresses `serveAddrs`, and the
  sizes `ns`, `nc`;
* **`WF`**, the deployment Go's `vsrnet.WellFormed` accepts: 1 to 255 servers, 1 to `2 ^ 13`
  clients, every address valid and distinct, every go-vsr address parsed back by go-vsr
  (`ipv4port.parsesBack`), the members increasing in go-vsr's order (`ipv4port.lessAddr`).
-/
module

public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.TopLevelRobustness
public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.Model
public import GooseLang.Ext.Net.Impl

@[expose] public section

noncomputable section

namespace Perennial

namespace vr_dist

open github_com.tangledbytes.go_vsr.pkg

/-- The members: the servers' go-vsr addresses (replica `i`'s at `i`). -/
def Deployment.members (d : Deployment) : List GoString := d.servers.map ServerAddrs.vsr

/-- The go-vsr addresses: the clients', then the servers' (`members`). -/
def Deployment.vsrAddrs (d : Deployment) : List GoString :=
  d.clients.map ClientAddrs.vsr ++ d.members

/-- The configuration addresses: the clients', then the servers'. -/
def Deployment.cfgAddrs (d : Deployment) : List GoString :=
  d.clients.map ClientAddrs.conf ++ d.servers.map ServerAddrs.conf

/-- The clients' serve addresses (client `c`'s at `c`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- Every address of `d` (Go's `Deployment.Addrs()`): the servers' go-vsr and configuration
addresses, then the clients' serve, configuration and go-vsr addresses. -/
def Deployment.addrs (d : Deployment) : List GoString :=
  d.members ++ d.servers.map ServerAddrs.conf ++ d.serveAddrs ++ d.clients.map ClientAddrs.conf ++
    d.clients.map ClientAddrs.vsr

/-- The number of servers. -/
abbrev Deployment.ns (d : Deployment) : Nat := d.servers.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most servers (Go's `MaxServers`). -/
abbrev maxServers : Nat := 255

/-- The most clients (Go's `MaxClients`). -/
abbrev maxClients : Nat := 2 ^ 13

/-- **A well-formed deployment** (Go's `vsrnet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  ns_pos : 1 ≤ d.ns
  ns_le : d.ns ≤ maxServers
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true
  back : ∀ a ∈ d.vsrAddrs, ipv4port.parsesBack a = true
  order : d.members.Pairwise (fun a b => ipv4port.lessAddr a b = true)

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.ns ∧ d.ns ≤ maxServers ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧ d.addrs.Nodup ∧
      (∀ a ∈ d.addrs, Net.addrOk a = true) ∧ (∀ a ∈ d.vsrAddrs, ipv4port.parsesBack a = true) ∧
      d.members.Pairwise (fun a b => ipv4port.lessAddr a b = true))
    ⟨fun ⟨a, b, c, e, f, g, h, i⟩ => ⟨a, b, c, e, f, g, h, i⟩,
     fun ⟨a, b, c, e, f, g, h, i⟩ => ⟨a, b, c, e, f, g, h, i⟩⟩

theorem Deployment.members_sub (d : Deployment) : ∀ a ∈ d.members, a ∈ d.vsrAddrs :=
  fun a h => List.mem_append_right _ h

theorem Deployment.vsrAddrs_sub (d : Deployment) : ∀ a ∈ d.vsrAddrs, a ∈ d.addrs := by
  intro a h
  unfold vsrAddrs at h
  unfold addrs
  rcases List.mem_append.1 h with h | h <;> simp_all

theorem Deployment.cfgAddrs_sub (d : Deployment) : ∀ a ∈ d.cfgAddrs, a ∈ d.addrs := by
  intro a h
  unfold cfgAddrs at h
  unfold addrs
  rcases List.mem_append.1 h with h | h <;> simp_all

theorem Deployment.serveAddrs_sub (d : Deployment) : ∀ a ∈ d.serveAddrs, a ∈ d.addrs := by
  intro a h
  unfold addrs
  simp_all

theorem Deployment.WF.serve_nodup {d : Deployment} (h : d.WF) : d.serveAddrs.Nodup := by
  have hn := h.nodup
  unfold Deployment.addrs at hn
  exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hn).1).1).2.1

theorem Deployment.serveAddrs_getD {d : Deployment} (c : Nat) (hc : c < d.nc) :
    d.serveAddrs[c]? = some (d.serveAddrs.getD c []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [Deployment.serveAddrs] using hc)]
  rfl

end vr_dist

end Perennial
