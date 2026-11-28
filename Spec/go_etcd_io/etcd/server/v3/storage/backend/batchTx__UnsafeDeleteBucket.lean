/-
`batchTx.UnsafeDeleteBucket` (`batch_tx.go`). `t.UnsafeDeleteBucket(bucket)` on the writer: the bucket deleted (absent or not), one more pending operation.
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.UnsafeDeleteBucket(bucket)` on the writer: the bucket deleted (absent or not), one more pending operation. -/
abbrev backend.batchTx.UnsafeDeleteBucket.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo),
  bi.name ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeDeleteBucket")) (Val #bk))
  {{ RET #(); btW γ t (st.delBucket bi) }}

/-- `t.UnsafeDeleteBucket(bucket)` on the writer: the bucket deleted (absent or not), one more pending operation. -/
abbrev backend.batchTx.UnsafeDeleteBucket.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo),
  bi.name ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeDeleteBucket")) (Val #bk))
  {{ RET #(); btW γ t (st.delBucket bi) }}

end spec

end EtcdGrove
end Perennial
