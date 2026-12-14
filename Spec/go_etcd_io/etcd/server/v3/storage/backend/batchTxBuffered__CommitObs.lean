/- I-B. batchTxBuffered.Commit with a linear observation at the locked writer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Commit
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs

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

/-- I-B. The caller observes the synced writer while the batch mutex is still held. -/
abbrev backend.batchTxBuffered.Commit.specObs : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b : Loc) (t : Loc) (qo : Qp) (X : IProp GF) (Y : Data → IProp GF) (Q : IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackendS γ P W Pk Pkh Sv b Pr Hk ∗ bF go!"batchTx" b ↦□ t ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReqD γ P Pk Pkh Sv b X Y Pr Hk ∗ batchSyncObs γ P W Pk Pr b qo Q ∗ cntLb γ n }}
    (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"Commit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Q ∗ (∃ D : Data, Y D ∗ bSynced γ D) ∗ cntLb γ (n + 1) }}

end spec

end EtcdGrove
end Perennial
