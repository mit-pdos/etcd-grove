/-
`RLock` (the backend). `rt.RLock()` of the shared read transaction: held, over the readers' state now.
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `rt.RLock()` of the shared read transaction: held, over the readers' state now, its interval
live (`rtHeld`). The guard against a stopped backend is here, at the acquisition (the
backend-auth-split stage's decision 1): an open share in, and back at once; the held read needs
none (`readTx.UnsafeRange`). -/
abbrev backend.readTx.RLock.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (rt : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b ∗ bOpen γ qo }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); ∃ (rtx : Loc) (rv : RView), rtHeld γ P b rtx rv ∗ bOpen γ qo }}

/-- `rt.RLock()` of the shared read transaction: held, over the readers' state now, its interval
live (`rtHeld`). The guard against a stopped backend is here, at the acquisition (the
backend-auth-split stage's decision 1): an open share in, and back at once; the held read needs
none (`readTx.UnsafeRange`). -/
abbrev backend.readTx.RLock.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (rt : Loc) (qo : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"readTx" b ↦□ rt ∗ rdTok γ P b ∗ bOpen γ qo }}
    (App (Val (rt @!! go.GoType.PointerType readTx.ty @!! go!"RLock")) (Val #()))
  {{ RET #(); ∃ (rtx : Loc) (rv : RView), rtHeld γ P b rtx rv ∗ bOpen γ qo }}

end spec

end EtcdGrove
end Perennial
