/- Lean-first (no Rocq counterpart).

# paxos's deployment, as the proofs see it

The statement's deployment `paxos_dist.Deployment` (`Paxos/Spec/.../paxosnet/TopLevelRobustness.lean`)
and what the proofs say of it:

* its derived lists: the clients' paxos addresses `cliPaxosAddrs` and serve addresses `serveAddrs` (Go's
  `serveAddrs(d)`), the paxos node addresses `paxosAddrs` (Go's `PaxosAddrs(d)`: the acceptors', the
  learners', the clients' paxos addresses), every address `addrs` (Go's `Deployment.Addrs()`: the paxos
  node addresses, then the clients' serve addresses), and the sizes `na`, `nl`, `nc`;
* **`WF`**, the deployment Go's `paxosnet.WellFormed` accepts: 1 to 1000 acceptors, 0 to 1000 learners,
  1 to 1000 clients, every address valid and distinct.
-/
module

public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.TopLevelRobustness

@[expose] public section

noncomputable section

namespace Perennial

namespace paxos_dist

/-- The clients' paxos node addresses (client `c`'s at `c`). -/
def Deployment.cliPaxosAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.paxos

/-- The clients' serve addresses (client `c`'s at `c`; Go's `serveAddrs(d)`). -/
def Deployment.serveAddrs (d : Deployment) : List GoString := d.clients.map ClientAddrs.serve

/-- The paxos node addresses in paxos's layout (Go's `PaxosAddrs(d)`): acceptor `i + 1`'s at `i`,
learner `2001 + j`'s at `na + j`, client `c`'s at `na + nl + c`. -/
def Deployment.paxosAddrs (d : Deployment) : List GoString :=
  d.acceptors ++ d.learners ++ d.cliPaxosAddrs

/-- Every address of `d` (Go's `Deployment.Addrs()`): the paxos node addresses, then the clients'
serve addresses. -/
def Deployment.addrs (d : Deployment) : List GoString := d.paxosAddrs ++ d.serveAddrs

/-- The number of acceptors. -/
abbrev Deployment.na (d : Deployment) : Nat := d.acceptors.length

/-- The number of learners. -/
abbrev Deployment.nl (d : Deployment) : Nat := d.learners.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The most acceptors, learners, clients (Go's `MaxAcceptors`, `MaxLearners`, `MaxClients`). -/
abbrev maxAcceptors : Nat := 1000
abbrev maxLearners : Nat := 1000
abbrev maxClients : Nat := 1000

/-- **A well-formed deployment** (Go's `paxosnet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  na_pos : 1 ≤ d.na
  na_le : d.na ≤ maxAcceptors
  nl_le : d.nl ≤ maxLearners
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.addrs.Nodup
  ok : ∀ a ∈ d.addrs, Net.addrOk a = true

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (1 ≤ d.na ∧ d.na ≤ maxAcceptors ∧ d.nl ≤ maxLearners ∧ 1 ≤ d.nc ∧
      d.nc ≤ maxClients ∧ d.addrs.Nodup ∧ (∀ a ∈ d.addrs, Net.addrOk a = true))
    ⟨fun ⟨a, b, c, e, f, g, h⟩ => ⟨a, b, c, e, f, g, h⟩,
     fun ⟨a, b, c, e, f, g, h⟩ => ⟨a, b, c, e, f, g, h⟩⟩

theorem Deployment.length_cliPaxosAddrs (d : Deployment) : d.cliPaxosAddrs.length = d.nc := by
  simp [Deployment.cliPaxosAddrs]
theorem Deployment.length_serveAddrs (d : Deployment) : d.serveAddrs.length = d.nc := by
  simp [Deployment.serveAddrs]
theorem Deployment.length_paxosAddrs (d : Deployment) :
    d.paxosAddrs.length = d.na + d.nl + d.nc := by
  simp only [Deployment.paxosAddrs, Deployment.cliPaxosAddrs, List.length_append, List.length_map]

end paxos_dist

end Perennial
