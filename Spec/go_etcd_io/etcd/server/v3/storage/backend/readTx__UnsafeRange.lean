/-
`UnsafeRange` (the backend). `rt.UnsafeRange(bucket, key, endKey, limit)` of the held shared read transaction: `rtRange`
of the readers' state (an end key nil or not empty; no limit above 1 on a bucket that is not
safe-range: that panics).
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `rt.UnsafeRange(bucket, key, endKey, limit)` of the held shared read transaction, with any
share `p` of bbolt's transaction (`rtHeldN` is `rtHeldFN … sync.rfrac.half`; the restore plan's
R5b) and **no open share** (the backend-auth-split stage's decision 1: the held read's interval is
live, `rtHeldFN`; the guard is at the acquisition, `RLock`): `rtRange` of the readers' state (an
end key nil or not empty; no limit above 1 on a bucket that is not safe-range: that panics). Go:
the interval's bbolt transaction stays open while `readTx.mu` is read-locked (the commit that would
roll it back, and the stop's, take `readTx.Lock()`). -/
abbrev backend.readTx.UnsafeRange.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → (sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) → P.has bi →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldFN γ P b rtx nm rv p ∗ isBucket bk bi ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
    (App (App (App (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldFN γ P b rtx nm rv p ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }}

/-- (I-B; D67 step 1c, ledger 1df751cf45e) `rt.UnsafeRange(bucket, key, endKey, limit)` **by the batch lock's
holder, without `RLock`** (Go: `cindex.UnsafeConsistentIndex` → `schema.UnsafeReadConsistentIndex(be.ReadTx())`,
from the post-lock hook `getTxPostLockInsideApplyHook`, under the batch lock): the batch lock's physical half of the
shared read transaction (`rtHeldBLN`, out of the held lock by `batchLocked_rtHeldBL`, at the readers' state
`(st.C, st.R)`) in place of `rtHeldFN`; `rtRange` of the readers' state, as `readTx.UnsafeRange.spec`. Race-free:
the read buffer and the transaction change only under `readTx.Lock()`, which only the batch lock's holder takes. -/
abbrev backend.readTx.UnsafeRange.specBL : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (rtx : Loc) {nm : DBNames} (rv : RView) (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64),
  (endKey = slice.nil ↔ eb = []) → (sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) → P.has bi →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldBLN γ P b rtx nm rv ∗ isBucket bk bi ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
    (App (App (App (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"UnsafeRange")) (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
  {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldBLN γ P b rtx nm rv ∗
      key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }}

end spec

end EtcdGrove
end Perennial
