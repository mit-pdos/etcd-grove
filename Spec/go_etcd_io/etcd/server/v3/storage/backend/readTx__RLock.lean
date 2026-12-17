/-
`RLock` (the backend). `rt.RLock()` of the shared read transaction: held, over the readers' state now.
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RtBare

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

/-- `rt.RLock()` of the shared read transaction: held, over the readers' state now, its interval
live (`rtHeld`). The guard against a stopped backend is here, at the acquisition (the
backend-auth-split stage's decision 1): an open share in, and back at once; the held read needs
none (`readTx.UnsafeRange`). -/
abbrev backend.readTx.RLock.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b ∗ bOpen γ qo }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); ∃ (rtx : Loc) (nm : DBNames) (rv : RView), rtHeld γ P b rtx nm rv ∗ bOpen γ qo }}

/-- **`rt.RLock()` for no read** (M6b-1, 2026-12-10): a reader token's slot of `readTx.mu` read-locked
(`rtBare`), no open share in: the lock alone, for a caller that reads nothing under it (mvcc's
`Rev()`/`FirstRev()`, whose store's read transaction is never ranged). -/
abbrev backend.readTx.RLock.specBare : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (rt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); rtBare γ P b }}

end spec

end EtcdGrove
end Perennial
