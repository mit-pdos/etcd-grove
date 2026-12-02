/- Lean-first (no Rocq counterpart).

# swiftpaxos's deployment, as the proofs see it

The statement's deployment `swiftpaxos_dist.Deployment`
(`SwiftPaxos/Spec/.../swiftnet/TopLevelRobustness.lean`) and what the proofs say of it:

* the driver's address functions (`deployment.go`) on a string, as pure functions: `hostOf` (Go's
  `host`: what precedes the first `:`), `portNat` (Go's `port` on a valid address: its parse's port),
  `rpcAddrOf` (Go's `RPCAddr`: the host, the port plus `RPCOff` = 1000);
* its derived lists: every address `addrs` (Go's `Deployment.Addrs()`: the master's two, each
  replica's two, each client's three, in that order), the replicas' SwiftPaxos addresses
  `replicaAddrs`, their net/rpc addresses `rpcAddrs`, every address `WellFormed` checks `allAddrs`
  (`addrs`, then `rpcAddrs`: Go's `all`), the wildcard listeners' owners `wildAddrs` (the master's
  and each replica's SwiftPaxos address: they listen at its port on every local address), and the
  sizes `nr`, `nc`;
* **`WF`**, the deployment Go's `swiftnet.WellFormed` accepts: 1 to 34 replicas, 1 to 130 clients,
  every address of `allAddrs` valid and distinct, and no address of `allAddrs` but a wildcard
  owner itself at that owner's port (Go's `portAlone`).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.TopLevelRobustness
public import GooseLang.Ext.Net.Impl
public import Perennial.Proof.strings.Base
public import Perennial.Proof.fmt.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace swiftpaxos_dist

/-! ## The driver's address functions -/

/-- Go's `host(addr)`: `strings.Split(addr, ":")[0]`, what precedes the first `:`. -/
def hostOf (a : GoString) : GoString := (strings.split a go!":").headD []

/-- Go's `port(addr)` on a valid address: its port (its parse's, `Net.parseAddr`); `0` for an invalid
one (on which the driver never calls it). -/
def portNat (a : GoString) : Nat :=
  match Net.parseAddr a with
  | some (_, _, _, _, p) => p
  | none => 0

/-- Go's `RPCOff`: a replica's net/rpc port's offset above its SwiftPaxos port. -/
abbrev rpcOff : Nat := 1000

/-- Go's `RPCAddr(addr)` (`fmt.Sprintf("%s:%d", host(addr), port(addr)+RPCOff)`): the host, `:`,
the port plus `RPCOff` in decimal. -/
def rpcAddrOf (a : GoString) : GoString := hostOf a ++ go!":" ++ fmt.decimalNat (portNat a + rpcOff)

/-! ## The deployment's lists -/

/-- The replicas' SwiftPaxos addresses (replica `i`'s at `i`). -/
def Deployment.replicaAddrs (d : Deployment) : List GoString := d.replicas.map ServerAddrs.addr

/-- The replicas' net/rpc addresses (Go's `RPCAddr(d.Replicas[i].Addr)`, replica `i`'s at `i`). -/
def Deployment.rpcAddrs (d : Deployment) : List GoString := d.replicaAddrs.map rpcAddrOf

/-- The clients' serve addresses (client `c`'s at `c`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- Every address of `d` (Go's `Deployment.Addrs()`): the master's SwiftPaxos and configuration
addresses, then each replica's two, then each client's serve, configuration and start addresses. -/
def Deployment.addrs (d : Deployment) : List GoString :=
  [d.master.addr, d.master.conf] ++ d.replicas.flatMap (fun s => [s.addr, s.conf]) ++
    d.clients.flatMap (fun c => [c.serve, c.conf, c.start])

/-- Every address `WellFormed` checks (Go's `all`): `addrs`, then the replicas' net/rpc addresses. -/
def Deployment.allAddrs (d : Deployment) : List GoString := d.addrs ++ d.rpcAddrs

/-- The addresses whose machines listen at their port on every local address (the master's
`":port"`, a replica's `"0.0.0.0:port"`): the master's and the replicas' SwiftPaxos addresses. -/
def Deployment.wildAddrs (d : Deployment) : List GoString := d.master.addr :: d.replicaAddrs

/-- The number of replicas. -/
abbrev Deployment.nr (d : Deployment) : Nat := d.replicas.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most replicas (Go's `MaxReplicas`). -/
abbrev maxReplicas : Nat := 34

/-- The most clients (Go's `MaxClients`). -/
abbrev maxClients : Nat := 130

/-- **A well-formed deployment** (Go's `swiftnet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  nr_pos : 1 ≤ d.nr
  nr_le : d.nr ≤ maxReplicas
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.allAddrs.Nodup
  ok : ∀ a ∈ d.allAddrs, Net.addrOk a = true
  alone : ∀ w ∈ d.wildAddrs, ∀ a ∈ d.allAddrs, a ≠ w → portNat a ≠ portNat w

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.nr ∧ d.nr ≤ maxReplicas ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧
      d.allAddrs.Nodup ∧ (∀ a ∈ d.allAddrs, Net.addrOk a = true) ∧
      (∀ w ∈ d.wildAddrs, ∀ a ∈ d.allAddrs, a ≠ w → portNat a ≠ portNat w))
    ⟨fun ⟨a, b, c, e, f, g, i⟩ => ⟨a, b, c, e, f, g, i⟩,
     fun ⟨a, b, c, e, f, g, i⟩ => ⟨a, b, c, e, f, g, i⟩⟩

/-! ## Membership -/

theorem Deployment.mem_addrs_master (d : Deployment) : d.master.addr ∈ d.addrs := by
  simp [Deployment.addrs]

theorem Deployment.mem_addrs_masterConf (d : Deployment) : d.master.conf ∈ d.addrs := by
  simp [Deployment.addrs]

theorem Deployment.mem_addrs_replica (d : Deployment) {s : ServerAddrs} (h : s ∈ d.replicas) :
    s.addr ∈ d.addrs ∧ s.conf ∈ d.addrs := by
  unfold Deployment.addrs
  refine ⟨?_, ?_⟩ <;>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, h, by simp⟩))

theorem Deployment.mem_addrs_client (d : Deployment) {c : ClientAddrs} (h : c ∈ d.clients) :
    c.serve ∈ d.addrs ∧ c.conf ∈ d.addrs ∧ c.start ∈ d.addrs := by
  unfold Deployment.addrs
  refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, h, by simp⟩)

theorem Deployment.addrs_sub (d : Deployment) : ∀ a ∈ d.addrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_left _ h

theorem Deployment.rpcAddrs_sub (d : Deployment) : ∀ a ∈ d.rpcAddrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_right _ h

theorem Deployment.replicaAddrs_sub (d : Deployment) : ∀ a ∈ d.replicaAddrs, a ∈ d.addrs := by
  intro a h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  exact (d.mem_addrs_replica hs).1

theorem Deployment.wildAddrs_sub (d : Deployment) : ∀ a ∈ d.wildAddrs, a ∈ d.allAddrs := by
  intro a h
  rcases List.mem_cons.1 h with rfl | h
  · exact d.addrs_sub _ d.mem_addrs_master
  · exact d.addrs_sub _ (d.replicaAddrs_sub a h)

theorem Deployment.serveAddrs_sub (d : Deployment) : ∀ a ∈ d.serveAddrs, a ∈ d.addrs := by
  intro a h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact (d.mem_addrs_client hc).1

theorem Deployment.length_replicaAddrs (d : Deployment) : d.replicaAddrs.length = d.nr := by
  simp [Deployment.replicaAddrs]

theorem Deployment.length_rpcAddrs (d : Deployment) : d.rpcAddrs.length = d.nr := by
  simp [Deployment.rpcAddrs, Deployment.replicaAddrs]

end swiftpaxos_dist

end Perennial
