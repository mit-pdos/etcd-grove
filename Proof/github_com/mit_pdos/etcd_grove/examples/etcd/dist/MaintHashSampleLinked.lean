/- Instantiate the distributed Maintenance workload with the common
history's hash relation. The caller supplies only the service endpoints. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashSample
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.Results

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net etcd_dist CorruptionCheck

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt]
variable [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_RunMaint_committed [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (γ : ServerRaftNames) (γk : KVNames) :
    RunMaint.spec (maintService γk (hashAnswerOk (GF := GF) γ γk)) := by
  intro eps addrs loops rounds hV Htb hne Hok
  iintro %Φ ⟨#Hpkg, Hlt, #Heps, #Hmembers⟩ HΦ
  iapply (wp_RunMaint γk (hashAnswerOk γ γk) eps addrs loops rounds hV Htb hne Hok)
    $$ [$Hpkg $Hlt $Heps] HΦ
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hmembers
  iintro H
  iframe H
  iapply maintHashAgree_holds

end Perennial.EtcdGrove.etcd_dist_client

end
