/- Lean-first (no Rocq counterpart).

# `etcd/dist/client`: the health workload, linked (#102 item 9)

`wp_RunHealth : RunHealth.spec`: `RunHealth` and its rounds with their callees' proofs: the members' clients of the
other workloads (`wp_newMaintenanceClientDist`), the client's `Get` over any endpoint's table (`v3.kv.wp_GetG`), and
`net/http`'s request and transport at the trust boundary (`NewRequest_ok`, `Request.WithContext.wp_proofMethod`,
`RespCloseAny_ok`, `transport.NewTimeoutTransport.wp_proof`), which the members' own code already rests on.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthPath
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.proxyEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthGet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.revision
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.freshCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.localCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunHealth
public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.go_etcd_io.etcd.client.v3.WithSerializable
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport
public import Proof.net.http.AxiomsCore
public import Proof.net.http.URLStringPlainLinked
public import Proof.context.WithCancelBackground
public import Proof.os.GetenvLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI etcd_dist Net

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_healthGet : healthGet.spec (GF := GF) (hG := hG) :=
  healthGet.wp_proof http.wp_URLString http.NewRequest_ok http.Request.WithContext.wp_proofMethod http.RespCloseAny_ok
    context.wp_Background context.WithCancelBackground.wp_proof

theorem wp_revision [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    revision.spec (GF := GF) (hG := hG) :=
  revision.wp_proof (Or.inr (by go_type_set)) context.wp_Background context.WithTimeoutBackground.wp_proof
    context.wp_ErrAny client.v3.kv.wp_GetG

theorem wp_healthRound [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    healthRound.spec (GF := GF) (hG := hG) :=
  healthRound.wp_proof (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64) healthPath.wp_proof
    (freshCheck.wp_proof wp_healthGet wp_revision WithSerializable.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)
    (localCheck.wp_proof wp_healthGet sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)

/-- **The health workload** (see the file header). -/
theorem wp_RunHealth [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [π : NetProtoGS] :
    RunHealth.spec (GF := GF) (hG := hG) :=
  RunHealth.wp_proof (proxyEnvSet.wp_proof os.Getenv.wp_linked) wp_newMaintenanceClientDist
    transport.NewTimeoutTransport.wp_proof wp_healthRound ended.wp_proof client.v3.Client.wp_Close strconv.Itoa.wp_proof
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

end links

end etcd_dist_client
end EtcdGrove
end Perennial

end
