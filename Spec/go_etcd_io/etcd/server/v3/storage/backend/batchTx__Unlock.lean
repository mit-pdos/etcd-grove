/-
`batchTx.Unlock` (`batch_tx.go`). `t.Unlock()` (the batch transaction's own): the batch lock released with its free resource (nothing to commit: `pending` is below the limit, or the backend stopped).
Lean-first (no Rocq counterpart); see `InvBatch.lean` and `InvBackend.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.Unlock()` (the batch transaction's own): the batch lock released with its free resource (nothing to commit: `pending` is below the limit, or the backend stopped). -/
abbrev backend.batchTx.Unlock.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ sync.ownMutex (muOf t) ∗
      ((∃ (st : BSess) (db : Loc), batchPhys γ b t db st ∗ batchGhostAt γ P st true ∗ ⌜freeOk P st⌝ ∗ W ∗ Pk) ∨
       (pendOf t ↦ W64 0 ∗ bStopped γ)) }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); True }}

/-- `t.Unlock()` (the batch transaction's own): the batch lock released with its free resource (nothing to commit: `pending` is below the limit, or the backend stopped). -/
abbrev backend.batchTx.Unlock.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ sync.ownMutex (muOf t) ∗
      ((∃ (st : BSess) (db : Loc), batchPhys γ b t db st ∗ batchGhostAt γ P st true ∗ ⌜freeOk P st⌝ ∗ W ∗ Pk) ∨
       (pendOf t ↦ W64 0 ∗ bStopped γ)) }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"Unlock")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
