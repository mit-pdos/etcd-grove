/-
Interim (rabia-plain B2, until the addresses are the deployment's: notes/rabia-plain-plan.md §5 item
1, §8 "B2"): the bridge between the number of servers `RabiaNs.ns` (`Core/Model.lean`, the
configuration's `N`, 1 to 255) and the address tables' server slots `maxS`
(`examples/rabianet/Addrs.lean`, still the old kit's five literal addresses per role).

The protocol proofs are over any `ns` (and any `F` with `2F < N`, `0` included); only the facts that
look up a server's address, or its broadcast log's invariant in `shared`'s `List.range maxS`, need
`ns ≤ maxS`. Once `maxS` is the deployment's number of servers (`d.servers.length`, which is `ns`),
this class goes: the address class provides `RabiaNs`, and `RabiaSlots.ns_le_maxS` is `le_refl`.
-/
module

public import Rabia.Proof.rabia.Core.Model
public import Rabia.Proof.rabia.examples.rabianet.Addrs

@[expose] public section

namespace Perennial.rabia

/-- The number of servers fits the address tables' server slots (interim; see the file header). -/
class RabiaSlots extends model.RabiaNs where
  ns_le_maxS : ns ≤ maxS

namespace model

/-- A configuration's servers have addresses (interim; see the file header). -/
theorem RCfg.Ok.n_le_maxS [RabiaSlots] {c : RCfg} (h : c.Ok) : c.n ≤ maxS := by
  rw [h.n_eq]; exact RabiaSlots.ns_le_maxS

end model

end Perennial.rabia
