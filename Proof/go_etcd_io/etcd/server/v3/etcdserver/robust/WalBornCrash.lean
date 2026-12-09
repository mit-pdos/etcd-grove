/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component, decision (c) of 2026-12-09: the WAL history lent to raft; branch
`robust-scaffold-rndur/2026-12-09`, not for landing).** The crash of a born WAL (`WalAbs.made md (c :: H) m`) whose
history `walHistH` raft's durable invariant (`rnDurInvK`) owns for the whole run: the store's born arm only lends it,
and gets it back at a crash through `rnDurK_crash.law`'s callback, which returns a prefix `Hs.take j` (`n ≤ j ≤ |Hs|`,
`n` the synced mark) of the history raft held then. The next generation's abstract state is recomputed from that
prefix (`walAbsOfHist`, `WalReads.lean`), not taken from the store's ghost state.

(The `walHistAbs` bridge that was here went with `walHistAbs`: the store states its abstract history as `walReadsOf`'s,
finding B.)

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

end Robust
end EtcdGrove
end Perennial
