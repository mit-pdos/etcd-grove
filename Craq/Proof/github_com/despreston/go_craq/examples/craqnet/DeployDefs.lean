/- Lean-first (no Rocq counterpart).

# craq's deployment, as the proofs see it

The statement's deployment `craq_dist.Deployment` (`Craq/Spec/.../craqnet/TopLevelRobustness.lean`) and
what the proofs say of it:

* its derived lists: every address `addrs` (Go's `Deployment.Addrs()`: the coordinator's, the chain
  machines' net/rpc addresses, their configuration addresses, the clients' serve and configuration
  addresses), the chain `chain` (the chain machines' net/rpc addresses, node `i`'s at `i`), the
  configuration addresses `cfgAddrs` (the clients', then the chain machines', `configure`'s order),
  the serve addresses `serveAddrs`, and the sizes `nn`, `nc`;
* **`WF`**, the deployment Go's `craqnet.WellFormed` accepts: 1 to 255 chain nodes, at least one
  client and at most `2 ^ 30` (remote's checker's bound), every address valid and distinct;
* the class `DeployCfg` (a well-formed deployment), which the driver's proofs take.
-/
module

public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.TopLevelRobustness
public import GooseLang.Ext.Net.Impl

@[expose] public section

noncomputable section

namespace Perennial

namespace craq_dist

/-- The chain: the chain machines' net/rpc addresses (node `i`'s at `i`). -/
def Deployment.chain (d : Deployment) : List GoString := d.nodes.map NodeAddrs.rpc

/-- The configuration addresses: the clients', then the chain machines' (`configure`'s order). -/
def Deployment.cfgAddrs (d : Deployment) : List GoString :=
  d.clients.map ClientAddrs.conf ++ d.nodes.map NodeAddrs.conf

/-- The clients' serve addresses (client `c`'s at `c`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- Every address of `d` (Go's `Deployment.Addrs()`): the coordinator's, the chain machines' net/rpc
and configuration addresses, then the clients' serve and configuration addresses. -/
def Deployment.addrs (d : Deployment) : List GoString :=
  d.coordinator :: (d.chain ++ d.nodes.map NodeAddrs.conf ++ d.serveAddrs ++
    d.clients.map ClientAddrs.conf)

/-- The number of chain nodes. -/
abbrev Deployment.nn (d : Deployment) : Nat := d.nodes.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most chain nodes (Go's `MaxNodes`). -/
abbrev maxNodes : Nat := 255

/-- The most clients (Go's `MaxClients`): the proof's bound, remote's checker's (`Check.spec`
takes fewer than `2 ^ 31` client addresses, and their number times the operations per client below
`2 ^ 60`). -/
abbrev maxClients : Nat := 2 ^ 30

/-- **A well-formed deployment** (Go's `craqnet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  nn_pos : 1 ≤ d.nn
  nn_le : d.nn ≤ maxNodes
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.nn ∧ d.nn ≤ maxNodes ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧ d.addrs.Nodup ∧
      (∀ a ∈ d.addrs, Net.addrOk a = true))
    ⟨fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩,
     fun ⟨a, b, c, e, f, g⟩ => ⟨a, b, c, e, f, g⟩⟩

theorem Deployment.chain_sub (d : Deployment) : ∀ a ∈ d.chain, a ∈ d.addrs := by
  intro a h
  unfold addrs
  simp_all

theorem Deployment.cfgAddrs_sub (d : Deployment) : ∀ a ∈ d.cfgAddrs, a ∈ d.addrs := by
  intro a h
  unfold cfgAddrs at h
  unfold addrs
  rcases List.mem_append.1 h with h | h <;> simp_all

theorem Deployment.serveAddrs_sub (d : Deployment) : ∀ a ∈ d.serveAddrs, a ∈ d.addrs := by
  intro a h
  unfold addrs
  simp_all

theorem Deployment.length_chain (d : Deployment) : d.chain.length = d.nn := by
  simp [chain]

theorem Deployment.length_serveAddrs (d : Deployment) : d.serveAddrs.length = d.nc := by
  simp [serveAddrs]

theorem Deployment.WF.chain_nodup {d : Deployment} (h : d.WF) : d.chain.Nodup := by
  have hn := h.nodup
  unfold Deployment.addrs at hn
  rw [List.nodup_cons] at hn
  exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hn.2).1).1).1

theorem Deployment.WF.coord_not_chain {d : Deployment} (h : d.WF) : d.coordinator ∉ d.chain := by
  have hn := h.nodup
  unfold Deployment.addrs at hn
  rw [List.nodup_cons] at hn
  exact fun hm => hn.1 (by simp_all)

theorem Deployment.WF.serve_nodup {d : Deployment} (h : d.WF) : d.serveAddrs.Nodup := by
  have hn := h.nodup
  unfold Deployment.addrs at hn
  rw [List.nodup_cons] at hn
  exact (List.nodup_append.1 (List.nodup_append.1 hn.2).1).2.1

theorem Deployment.WF.cfg_nodup {d : Deployment} (h : d.WF) : d.cfgAddrs.Nodup := by
  have hn := h.nodup
  unfold Deployment.addrs at hn
  rw [List.nodup_cons] at hn
  have h1 := List.nodup_append.1 hn.2
  have h2 := List.nodup_append.1 h1.1
  have h3 := List.nodup_append.1 h2.1
  unfold Deployment.cfgAddrs
  rw [List.nodup_append]
  refine ⟨h1.2.1, h3.2.1, ?_⟩
  intro x hx y hy hxy
  exact h1.2.2 y (List.mem_append_left _ (List.mem_append_right _ hy)) x hx hxy.symm

/-- **The deployment the proofs run in** (a class, vr's `VsrWire.Cfg`): a well-formed deployment;
the top-level proof makes it from the statement's `d` once `WellFormed(d)` holds. -/
class DeployCfg where
  cfgD : Deployment
  cfgWF : cfgD.WF

theorem Deployment.serveAddrs_getD {d : Deployment} (c : Nat) (hc : c < d.nc) :
    d.serveAddrs[c]? = some (d.serveAddrs.getD c []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [Deployment.serveAddrs] using hc)]
  rfl

end craq_dist

end Perennial
