/-
`LockForSafeRangeDelete` (the backend). `b.LockForSafeRangeDelete()`: `safeRangeDeleteMu` read-locked (it guards nothing here:
defragmentation, its writer, is out of scope).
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `b.LockForSafeRangeDelete()`: `safeRangeDeleteMu` read-locked (it guards nothing here:
defragmentation, its writer, is out of scope). -/
abbrev backend.backend.LockForSafeRangeDelete.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ sync.ownRWMutex (bF go!"safeRangeDeleteMu" b) (fun _ => iprop(True)) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"LockForSafeRangeDelete")) (Val #()))
  {{ RET #(); sync.ownRWMutexRLocked (bF go!"safeRangeDeleteMu" b) (fun _ => iprop(True)) }}

/-- `b.LockForSafeRangeDelete()`: `safeRangeDeleteMu` read-locked (it guards nothing here:
defragmentation, its writer, is out of scope). -/
abbrev backend.backend.LockForSafeRangeDelete.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ sync.ownRWMutex (bF go!"safeRangeDeleteMu" b) (fun _ => iprop(True)) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"LockForSafeRangeDelete")) (Val #()))
  {{ RET #(); sync.ownRWMutexRLocked (bF go!"safeRangeDeleteMu" b) (fun _ => iprop(True)) }}

end spec

end EtcdGrove
end Perennial
