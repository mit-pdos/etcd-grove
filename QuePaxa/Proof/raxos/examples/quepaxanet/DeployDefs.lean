/-
The deployment's lists and its well-formedness (Go's `quepaxanet.WellFormed`, `deployment.go`), over
the statement's `quepaxa_dist.Deployment` (`QuePaxa/Spec/raxos/examples/quepaxanet/TopLevelRobustness.lean`).
-/
module

public import QuePaxa.Spec.raxos.examples.quepaxanet.TopLevelRobustness
public import GooseLang.Ext.Net.Impl
public import Perennial.Proof.strings.Base
public import Perennial.Proof.fmt.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace quepaxa_dist

/-! ## The driver's address functions -/

/-- Go's `host(addr)`: `strings.Split(addr, ":")[0]`, what precedes the first `:`. -/
def hostOf (a : GoString) : GoString := (strings.split a go!":").headD []

/-- Go's `port(addr)` on a valid address: its port (its parse's, `Net.parseAddr`); `0` for an invalid
one (on which the driver never calls it). -/
def portNat (a : GoString) : Nat :=
  match Net.parseAddr a with
  | some (_, _, _, _, p) => p
  | none => 0

/-! ## The deployment's lists -/

/-- The servers' proxy addresses (server `i`'s, QuePaxa replica `i + 1`'s, at `i`). -/
def Deployment.proxyAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.proxy

/-- The servers' recorder addresses (server `i`'s at `i`). -/
def Deployment.recAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.recorder

/-- The servers' configuration addresses (server `i`'s at `i`). -/
def Deployment.confAddrs (d : Deployment) : List GoString := d.servers.map ServerAddrs.conf

/-- The clients' QuePaxa addresses (client `c`'s at `c`). -/
def Deployment.clientAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.client

/-- The clients' configuration addresses (client `c`'s at `c`). -/
def Deployment.cconfAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.conf

/-- The clients' serve addresses (client `c`'s at `c`; Go's `serveAddrs(d)`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- Every address of `d` (Go's `Deployment.Addrs()`): each server's proxy, recorder and
configuration addresses, then each client's QuePaxa, configuration and serve addresses. -/
def Deployment.addrs (d : Deployment) : List GoString :=
  d.servers.flatMap (fun s => [s.proxy, s.recorder, s.conf]) ++
    d.clients.flatMap (fun c => [c.client, c.conf, c.serve])

/-- The addresses whose ports the servers listen at on every local address (QuePaxa's
`"0.0.0.0:" + port`): the proxies' and the recorders'. -/
def Deployment.wildAddrs (d : Deployment) : List GoString := d.proxyAddrs ++ d.recAddrs

/-- The number of servers (QuePaxa's `N`). -/
abbrev Deployment.ns (d : Deployment) : Nat := d.servers.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The fewest servers (Go's `MinServers`). -/
abbrev minServers : Nat := 1

/-- The most servers (Go's `MaxServers`). -/
abbrev maxServers : Nat := 255

/-- The bound on the slots (Go's `MaxSlots`). -/
abbrev maxSlots : Nat := 1000000

/-- The requests per client (Go's `K`). -/
abbrev reqsPerClient : Nat := 20

/-- **A well-formed deployment** (Go's `quepaxanet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  ns_pos : minServers ≤ d.ns
  ns_le : d.ns ≤ maxServers
  nc_pos : 1 ≤ d.nc
  slots : d.ns * d.nc * reqsPerClient < maxSlots
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true
  host : ∀ s ∈ d.servers, hostOf s.recorder = hostOf s.proxy
  alone : ∀ w ∈ d.wildAddrs, ∀ a ∈ d.addrs, a ≠ w → portNat a ≠ portNat w

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (minServers ≤ d.ns ∧ d.ns ≤ maxServers ∧ 1 ≤ d.nc ∧
      d.ns * d.nc * reqsPerClient < maxSlots ∧ d.addrs.Nodup ∧ (∀ a ∈ d.addrs, Net.addrOk a = true) ∧
      (∀ s ∈ d.servers, hostOf s.recorder = hostOf s.proxy) ∧
      (∀ w ∈ d.wildAddrs, ∀ a ∈ d.addrs, a ≠ w → portNat a ≠ portNat w))
    ⟨fun ⟨a, b, c, e, f, g, i, j⟩ => ⟨a, b, c, e, f, g, i, j⟩,
     fun ⟨a, b, c, e, f, g, i, j⟩ => ⟨a, b, c, e, f, g, i, j⟩⟩

/-! ## Membership and lengths -/

theorem Deployment.mem_addrs_server (d : Deployment) {s : ServerAddrs} (h : s ∈ d.servers) :
    s.proxy ∈ d.addrs ∧ s.recorder ∈ d.addrs ∧ s.conf ∈ d.addrs := by
  unfold Deployment.addrs
  refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_append_left _ (List.mem_flatMap.2 ⟨s, h, by simp⟩)

theorem Deployment.mem_addrs_client (d : Deployment) {c : ClientAddrs} (h : c ∈ d.clients) :
    c.client ∈ d.addrs ∧ c.conf ∈ d.addrs ∧ c.serve ∈ d.addrs := by
  unfold Deployment.addrs
  refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, h, by simp⟩)

theorem Deployment.wildAddrs_sub (d : Deployment) : ∀ a ∈ d.wildAddrs, a ∈ d.addrs := by
  intro a h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact (d.mem_addrs_server hs).1
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact (d.mem_addrs_server hs).2.1

theorem Deployment.length_proxyAddrs (d : Deployment) : d.proxyAddrs.length = d.ns := by
  simp [Deployment.proxyAddrs]
theorem Deployment.length_recAddrs (d : Deployment) : d.recAddrs.length = d.ns := by
  simp [Deployment.recAddrs]
theorem Deployment.length_confAddrs (d : Deployment) : d.confAddrs.length = d.ns := by
  simp [Deployment.confAddrs]
theorem Deployment.length_clientAddrs (d : Deployment) : d.clientAddrs.length = d.nc := by
  simp [Deployment.clientAddrs]
theorem Deployment.length_cconfAddrs (d : Deployment) : d.cconfAddrs.length = d.nc := by
  simp [Deployment.cconfAddrs]
theorem Deployment.length_serveAddrs (d : Deployment) : d.serveAddrs.length = d.nc := by
  simp [Deployment.serveAddrs]

/-- The slot bound in the form the proof uses: the workload's tickets, one per server, client and
request, are fewer than `MaxSlots`. -/
theorem Deployment.WF.tickets_lt {d : Deployment} (h : d.WF) :
    d.ns * d.nc * reqsPerClient < maxSlots := h.slots

end quepaxa_dist

end Perennial
