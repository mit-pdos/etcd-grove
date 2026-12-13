/- Lean-first (no Rocq counterpart).

**The server's batch-lock row `Q`: the stored index's floor, one per lock generation** (I-L step 5; ledger
2026-12-12, "I-L step 5, the server's lock at `srvLockQ`"). `metaTMR`'s index-indexed row `Q` at the server's batch
lock is the authority of a mono-nat ghost `γq` at the stored index (`kbIcLaw_floor`'s `Q`): every save moves it up
(`srvLockQ_mono`, the hooks' `hQ` through `bootQMono`), and the certificate law's order half reads it. Each open
allocates its own `γq` at the stored index it opens at (`srvLockQ_alloc`, with the lower bound the data payload keeps):
`applySnapshot` never holds the old backend's lock, so a floor cannot move from one lock to the next, and the old lock's
floor keeps moving at its own saves (no retired arm). (backend-il lead 13, ledger 2026-12-12 "the batch lock's floor as
a fixed row of `metaTMR`") The floor is now `metaTMR`'s fixed row at `π.q`; `srvLockQ` and its lemmas are in
`InvApply`; this module keeps the mover at every backend's names. The image row of kveq-data `3ea472fa927`'s `lockImg` is not here
(the ledger's findings 1 and 2: the buckets move under the same stored index between saves).

Defs tier. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Perennial.Ghost.MonoNat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (I-L) The row at every backend's names, as `bootstrap`'s callers pass it (`bootQMono`). -/
theorem srvLockQ_mono (γq : GName) : bootQMono (GF := GF) (fun _ => srvLockQ γq) := fun _ => srvLockQ_hQ γq

end defs

end EtcdGrove
end Perennial
