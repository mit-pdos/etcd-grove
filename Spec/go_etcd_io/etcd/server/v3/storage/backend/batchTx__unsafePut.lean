/-
`batchTx.unsafePut` (`batch_tx.go`). `t.unsafePut(bucket, key, value, seq)` on the writer: bbolt's writer sets the entry (the bucket must exist: else `lg.Fatal`), one more pending operation.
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.unsafePut(bucket, key, value, seq)` on the writer: bbolt's writer sets the entry (the bucket must exist: else `lg.Fatal`), one more pending operation; it returns only for an entry (key plus value) of at most `bboltEntryMax` bytes (bbolt's `Put` refuses a larger one, and the backend exits by `lg.Fatal`). -/
abbrev backend.batchTx.unsafePut.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString) (dk : DFrac) (seq : Bool),
  0 < kb.length → kb.length ≤ maxKeySize →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
    (App (App (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"unsafePut")) (Val #bk)) (Val #key)) (Val #value)) (Val #seq))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ btW γ t (st.put bi kb vb seq) ∗ key ↦*{dk} kb }}

/-- `t.unsafePut(bucket, key, value, seq)` on the writer: bbolt's writer sets the entry (the bucket must exist: else `lg.Fatal`), one more pending operation; it returns only for an entry (key plus value) of at most `bboltEntryMax` bytes (bbolt's `Put` refuses a larger one, and the backend exits by `lg.Fatal`). -/
abbrev backend.batchTx.unsafePut.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo) (key value : GoSlice) (kb vb : GoString) (dk : DFrac) (seq : Bool),
  0 < kb.length → kb.length ≤ maxKeySize →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
    (App (App (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"unsafePut")) (Val #bk)) (Val #key)) (Val #value)) (Val #seq))
  {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗ btW γ t (st.put bi kb vb seq) ∗ key ↦*{dk} kb }}

end spec

end EtcdGrove
end Perennial
