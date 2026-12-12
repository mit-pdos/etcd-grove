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

/-- `t.Commit()`: the batch transaction committed under the lock (the hook runs with the client's
resource); the readers' view unchanged. -/
abbrev backend.batchTxBuffered.Commit.spec : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X : IProp GF) (Y : Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReqD γ P Pk Pkh Sv b X Y Pr Hk }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ ∃ D : Data, Y D ∗ bSynced γ D }}

/-- (backend-snapshot B2) **`Commit.spec` with the commit counter**: the commit passes a commit point
(or a no-op one), which arms the snapshots' registrations (`backend.Snapshot`'s own `Commit()`): a lower
bound `n` of the counter before is `n + 1` after. -/
abbrev backend.batchTxBuffered.Commit.specCnt : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X : IProp GF)
    (Y : Data → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReqD γ P Pk Pkh Sv b X Y Pr Hk ∗
      cntLb γ n }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ (∃ D : Data, Y D ∗ bSynced γ D) ∗ cntLb γ (n + 1) }}

end spec

end EtcdGrove
end Perennial
