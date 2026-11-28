/-
`batchTx.UnsafeSeqPut` (`batch_tx.go`). `t.UnsafeSeqPut(bucket, key, value)` on the writer (`unsafePut` with `seq = true`).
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.UnsafeSeqPut(bucket, key, value)` on the writer (`unsafePut` with `seq = true`). -/
abbrev backend.batchTx.UnsafeSeqPut.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString) (dk : DFrac),
  0 < kb.length → kb.length ≤ maxKeySize →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
    (App (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeSeqPut")) (Val #bk)) (Val #key)) (Val #value))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ btW γ t (st.put bi kb vb true) ∗ key ↦*{dk} kb }}

/-- `t.UnsafeSeqPut(bucket, key, value)` on the writer (`unsafePut` with `seq = true`). -/
abbrev backend.batchTx.UnsafeSeqPut.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString) (dk : DFrac),
  0 < kb.length → kb.length ≤ maxKeySize →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
    (App (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeSeqPut")) (Val #bk)) (Val #key)) (Val #value))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ btW γ t (st.put bi kb vb true) ∗ key ↦*{dk} kb }}

end spec

end EtcdGrove
end Perennial
