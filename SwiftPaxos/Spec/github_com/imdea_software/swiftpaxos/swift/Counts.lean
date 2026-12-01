/-
The deployment's client count, as the protocol invariant `sp.inv` sees it (notes/swiftpaxos-plain-plan.md,
§1 and §8 "B2").

`sp.inv` (`Spec/swift/Inv.lean`) names every client node: the registration tokens of their
predictions (`allPNodes`), the nodes of the linearization cut (`l2Nodes`, `cfgPNodes`), and the
client ids its registered commands may carry (`1 .. nc`). The number of clients is the
deployment's (`len(d.Clients)`, `examples/swiftnet/deployment.go`), at most `MaxClients` = 130: the
code's own bound (a new leader's `MSync` carries fewer than `MaxOps` = 1000 commands of each
client, with at most two dependency ids per command in all, and must fit gob's limit of `2 ^ 33`
bytes, `swift.syncFits_of`, which holds for up to 130 clients and not 131).

A class rather than an explicit parameter: `sp.inv` and every predicate built on it take it by
instance, so their statements and the hundreds of uses of `sp.inv γ γc γm γl` are unchanged; a
deployment's proof provides the instance from its deployment (`nc := d.Clients.length`). The
replica nodes need no such parameter: `sp.inv` allocates `MaxReplicas` = 30 replica slots and a
configuration of `N ≤ 30` replicas uses the first `N` (`Conf.valid`).
-/
module

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos

/-- The deployment's number of clients `nc`, `1 ≤ nc ≤ 130` (client ids `1 .. nc`, client node `c`
has id `c + 1`). -/
class SwCounts where
  nc : Nat
  nc_pos : 1 ≤ nc
  nc_le : nc ≤ 130

end Perennial.github_com.imdea_software.swiftpaxos
