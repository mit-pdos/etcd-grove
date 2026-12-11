/-
**The shared read transaction read-locked alone** (M6b-1, 2026-12-10; `notes/specs-only/ledger.md`,
"`KV.Rev`/`KV.FirstRev` over `revRd γ rt`"): `rtBare`, what the lock-only `readTx.RLock`/`RUnlock`
(`backend.readTx.RLock.specBare`, `RUnlock.specBare`) hold between the two: a reader slot of `readTx.mu`
read-locked, its resource under a later, and the reader token's other slots. No open share: a caller that
reads nothing under the lock (mvcc's `Rev()`/`FirstRev()`) needs no liveness of the interval, so the lock
serves after the backend's stop (Go: `backend.Close` leaves `readTx` and its mutex usable).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend

section preds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The shared read transaction read-locked, for no read** (M6b-1): a reader token (`rdTok`) with
its slot of `readTx.mu` read-locked and the mutex's resource held (under a later), given back whole
at `RUnlock` (`backend.readTx.RUnlock.specBare`). -/
def rtBare (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(∃ rt : Loc, bF go!"readTx" b ↦□ rt ∗
    sync.ownRWMutexRLocked (rmuOf (baseOf rt)) (rtRes γ P rt) ∗ ▷ rtRes γ P rt sync.rfrac ∗
    crTok γ b ∗ bmSlot γ b)

end preds

end backend
end EtcdGrove
end Perennial
