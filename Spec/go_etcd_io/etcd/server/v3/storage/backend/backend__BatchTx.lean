/-
`BatchTx` (the backend). `b.BatchTx()`: the batch transaction, `b.batchTx`.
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `b.BatchTx()`: the batch transaction, `b.batchTx`. -/
abbrev backend.backend.BatchTx.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"BatchTx")) (Val #()))
  {{ (t : Loc), RET #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t);
      bF go!"batchTx" b ↦□ t }}

/-- `b.BatchTx()`: the batch transaction, `b.batchTx`. -/
abbrev backend.backend.BatchTx.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"BatchTx")) (Val #()))
  {{ (t : Loc), RET #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t);
      bF go!"batchTx" b ↦□ t }}

end spec

end EtcdGrove
end Perennial
