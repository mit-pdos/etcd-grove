/-
`batchTx.UnsafeDeleteForCompaction` (`batch_tx.go`, etcd-io/etcd#21982). `t.UnsafeDeleteForCompaction(bucket, key)`
on the writer: `t.UnsafeDelete(bucket, key)` of the same `*batchTx` (bbolt's writer deletes the entry, one more
pending operation).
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

/-- `t.UnsafeDeleteForCompaction(bucket, key)` on the writer: as `batchTx.UnsafeDelete` (its body calls it on the same
`*batchTx`): bbolt's writer deletes the entry, one more pending operation. -/
abbrev backend.batchTx.UnsafeDeleteForCompaction.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac)
    (own : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi ∗
      (if own then key ↦*{dk} kb else txBytes st.tx γ.db key kb) }}
    (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeDeleteForCompaction")) (Val #bk)) (Val #key))
  {{ RET #(); btW γ t (st.del bi kb) ∗ (if own then key ↦*{dk} kb else txBytes st.tx γ.db key kb) }}

end spec

end EtcdGrove
end Perennial
