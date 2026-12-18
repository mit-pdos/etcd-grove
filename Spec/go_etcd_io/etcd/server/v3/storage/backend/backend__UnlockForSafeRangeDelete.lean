/-
`UnlockForSafeRangeDelete` (the backend). `b.UnlockForSafeRangeDelete()`: `safeRangeDeleteMu` read-unlocked.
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

/-- `b.UnlockForSafeRangeDelete()`: `safeRangeDeleteMu` read-unlocked, the reader's share of the safe-range delete
right (`srdRight γ b sync.rfrac`, what `LockForSafeRangeDelete` gave) given back. (#92 landing 2a, ledger 2026-12-18.) -/
abbrev backend.backend.UnlockForSafeRangeDelete.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ sync.ownRWMutexRLocked (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗ srdRight γ b sync.rfrac }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"UnlockForSafeRangeDelete")) (Val #()))
  {{ RET #(); sync.ownRWMutex (bF go!"safeRangeDeleteMu" b) (srdRight γ b) }}

end spec

end EtcdGrove
end Perennial
