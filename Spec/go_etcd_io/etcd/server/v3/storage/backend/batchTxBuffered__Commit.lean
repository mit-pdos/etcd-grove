/-
`Commit` (the backend). `t.Commit()`: the batch transaction committed under the lock (the hook runs with the client's
resource); the readers' view unchanged.
Lean-first (no Rocq counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend:
the buffers, bbolt as a key-value contract, the locks and the views".
(2026-10-12: a write-back's budget token pays for the commit: a commit leaves the hook's
puts in the write buffer, and the token budget bounds how many accumulate before a write-back.)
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

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) `t.Commit()`: the batch transaction committed under the lock (the hook runs with the client's
resource); the readers' view unchanged. -/
abbrev backend.batchTxBuffered.Commit.specM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X Y : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y }}

/-- `t.Commit()`: the batch transaction committed under the lock (the hook runs with the client's
resource); the readers' view unchanged. -/
abbrev backend.batchTxBuffered.Commit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X Y : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y }}

/-- (G1, 2026-11-28: generic in the backend's mode `md`; `spec` is its plain text.) (backend-snapshot B2) **`Commit.spec` with the commit counter**: the commit passes a commit point
(or a no-op one), which arms the snapshots' registrations (`backend.Snapshot`'s own `Commit()`): a lower
bound `n` of the counter before is `n + 1` after. -/
abbrev backend.batchTxBuffered.Commit.specCntM (md : BMode hlc GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X Y : IProp GF)
    (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b md ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y ∗
      cntLb γ n }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y ∗ cntLb γ (n + 1) }}

/-- (backend-snapshot B2) **`Commit.spec` with the commit counter**: the commit passes a commit point
(or a no-op one), which arms the snapshots' registrations (`backend.Snapshot`'s own `Commit()`): a lower
bound `n` of the counter before is `n + 1` after. -/
abbrev backend.batchTxBuffered.Commit.specCnt : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X Y : IProp GF)
    (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y ∗
      cntLb γ n }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y ∗ cntLb γ (n + 1) }}

end spec

end EtcdGrove
end Perennial
