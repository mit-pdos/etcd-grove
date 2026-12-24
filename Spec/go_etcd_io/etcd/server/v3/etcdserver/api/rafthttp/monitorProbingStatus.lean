/- The probe monitor retains the selected status even if the id is removed
and later added again. It owns no right to close its stop channel. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
public import Spec.github_com.xiang90.probing.Status

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev rafthttp.monitorProbingStatus.spec : Prop :=
  ∀ (lg s : Loc) (id name : GoString) (h : Loc) (short long : w64),
    utf8Valid id → prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ probing.observed s ∗
      globalAddr rafthttp.statusErrorInterval ↦□ short ∗
      globalAddr rafthttp.statusMonitoringInterval ↦□ long }}
    (App (App (App (App (App (Val (@! rafthttp.monitorProbingStatus)) (Val #lg))
      (Val #(interface.mkOk (go.PointerType github_com.xiang90.probing.status.ty) #s)))
      (Val #id)) (Val #name)) (Val #h))
  {{ RET #(); True }}

end Perennial.EtcdGrove
