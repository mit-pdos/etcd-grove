/- Lean-first (no Rocq counterpart).

# rabia's deployment, as the proofs see it

The statement's deployment `rabia_dist.Deployment` (`Rabia/Spec/.../rabianet/TopLevelRobustness.lean`)
and what the proofs say of it:

* its derived lists: the servers' proxy addresses `proxyAddrs`, network addresses `netAddrs` (Go's
  `netAddrs(d)`, `Conf.Peers`) and configuration addresses `cfgAddrs`, the clients' serve addresses
  `serveAddrs` (Go's `serveAddrs(d)`) and configuration addresses `cliCfgAddrs`, every address `addrs`
  (Go's `Deployment.Addrs()`: those five lists in that order), and the sizes `ns`, `nc`;
* **`WF`**, the deployment Go's `rabianet.WellFormed` accepts: 1 to 255 servers, 1 to `2 ^ 27`
  clients, every address valid and distinct.
-/
module

public import Rabia.Spec.rabia.examples.rabianet.TopLevelRobustness

@[expose] public section

noncomputable section

namespace Perennial

namespace rabia_dist

/-- The servers' proxy addresses (server `i`'s at `i`). -/
def Deployment.proxyAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.proxy

/-- The servers' network addresses (server `i`'s at `i`; Go's `netAddrs(d)`, Rabia's `Conf.Peers`). -/
def Deployment.netAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.net

/-- The servers' configuration addresses (server `i`'s at `i`). -/
def Deployment.cfgAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.conf

/-- The clients' serve addresses (client `c`'s at `c`; Go's `serveAddrs(d)`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- The clients' configuration addresses (client `c`'s at `c`). -/
def Deployment.cliCfgAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.conf

/-- Every address of `d` (Go's `Deployment.Addrs()`): the servers' proxy, network and
configuration addresses, then the clients' serve and configuration addresses. -/
def Deployment.addrs (d : Deployment) : List GoString :=
  d.proxyAddrs ++ d.netAddrs ++ d.cfgAddrs ++ d.serveAddrs ++ d.cliCfgAddrs

/-- The number of servers. -/
abbrev Deployment.ns (d : Deployment) : Nat := d.servers.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most servers (Go's `MaxServers`). -/
abbrev maxServers : Nat := 255

/-- The most clients (Go's `MaxClients`). -/
abbrev maxClients : Nat := 2 ^ 27

/-- **A well-formed deployment** (Go's `rabianet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  ns_pos : 1 ≤ d.ns
  ns_le : d.ns ≤ maxServers
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.ns ∧ d.ns ≤ maxServers ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧ d.addrs.Nodup ∧
      (∀ a ∈ d.addrs, Net.addrOk a = true))
    ⟨fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩,
     fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩⟩

theorem Deployment.length_proxyAddrs (d : Deployment) : d.proxyAddrs.length = d.ns := by
  simp [Deployment.proxyAddrs]
theorem Deployment.length_netAddrs (d : Deployment) : d.netAddrs.length = d.ns := by
  simp [Deployment.netAddrs]
theorem Deployment.length_cfgAddrs (d : Deployment) : d.cfgAddrs.length = d.ns := by
  simp [Deployment.cfgAddrs]
theorem Deployment.length_serveAddrs (d : Deployment) : d.serveAddrs.length = d.nc := by
  simp [Deployment.serveAddrs]
theorem Deployment.length_cliCfgAddrs (d : Deployment) : d.cliCfgAddrs.length = d.nc := by
  simp [Deployment.cliCfgAddrs]

end rabia_dist

end Perennial
