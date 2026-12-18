/-
`LockForSafeRangeDelete` (the backend). `b.LockForSafeRangeDelete()`: `safeRangeDeleteMu` read-locked, with a reader's
share of the safe-range delete right it guards (`srdRight`; #92 landing 2a, ledger 2026-12-18).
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

/-- `b.LockForSafeRangeDelete()`: `safeRangeDeleteMu` read-locked, with a reader's share of the safe-range delete
right (`srdRight γ b`, the lock's resource: the defragmentation mark unset, and a quarter of `b.db`), at the read lock's
fraction `sync.rfrac`, which `UnlockForSafeRangeDelete` takes back. (#92 landing 2a, ledger 2026-12-18; until then the
lock guarded nothing, `fun _ => True`.) -/
abbrev backend.backend.LockForSafeRangeDelete.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ sync.ownRWMutex (bF go!"safeRangeDeleteMu" b) (srdRight γ b) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"LockForSafeRangeDelete")) (Val #()))
  {{ RET #(); sync.ownRWMutexRLocked (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗ srdRight γ b sync.rfrac }}

end spec

end EtcdGrove
end Perennial
