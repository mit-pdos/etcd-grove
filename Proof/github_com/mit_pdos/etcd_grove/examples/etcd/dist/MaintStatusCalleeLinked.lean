/- (#101 items 4 and 10, d4-status-srv, 2026-12-21) **The server's calls of `Status`, from the reader's view**: every
callee of `v3rpc.statusCallee`, under the per-call loan of `statusCalleeAt`, from
`isServerReadM` (its `srvStatusRO`: the whole configuration, the alarm store and the cluster; the committed and
applied indices' invariants; the logger) and the linked specs of the server, the backend, the version adapter and
the trust boundary `AlarmMember.String.implOk`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintCallees
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`statusCalleeAt` from the reader's view** (any auth setting; `statusCalleeAt_of_specs`, linked). -/
theorem statusCalleeAt_of_read [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (au : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReadM au s E γr ⊢ □ statusCalleeAt s E (fun _ => True) :=
  statusCalleeAt_of_specs EtcdServer.wp_CommittedIndex EtcdServer.wp_AppliedIndex EtcdServer.wp_Backend backend.backend.wp_SizeInUse backend.backend.wp_Size EtcdServer.wp_IsLearner EtcdServer.wp_Config serverVersionAdapter.wp_GetStorageVersion serverVersionAdapter.wp_GetDowngradeInfo EtcdServer.wp_Alarms AlarmMember.wp_String au s E γr

end Perennial.EtcdGrove.CorruptionCheck

end
