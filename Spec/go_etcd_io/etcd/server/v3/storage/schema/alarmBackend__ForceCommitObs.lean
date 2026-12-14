/- I-B. alarmBackend.ForceCommit with a linear observation at the locked writer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__ForceCommit
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- I-B. The caller observes the synced writer while the batch mutex is still held. -/
abbrev schema.alarmBackend.ForceCommit.specObs : Prop :=
  ∀ (ab : go_etcd_io.etcd.server.v3.storage.schema.alarmBackend) (γ : backend.BNames) (P : backend.BParams)
    (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be : Loc) (qo : Qp) (Q : IProp GF),
  ab.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
    #be →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.bOpen γ qo ∗ backend.wbTok γ ∗
      backend.batchSyncObs γ P W Pk Pr be qo Q }}
    (App (Val (ab @!! go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty @!! go!"ForceCommit"))
      (Val #()))
  {{ RET #(); backend.bOpen γ qo ∗ Q }}

end spec

end EtcdGrove
end Perennial
