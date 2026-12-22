/-
**The naming workload of `examples/etcd/dist/client`, linked** (#102 item 7): `RunNaming.wp_proof` and its functions'
at their callees' linked results: the endpoints manager's and the resolver's (`client/v3/naming/Link.lean`), the
client's `Close`, and `etcd_dist.Watch_dist.wp_proof`. No axiom of its own. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.context.WithTimeoutBackgroundMd
public import Proof.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunNaming
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingWrites
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingAdd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingDel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingCollect
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHistory
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingSame
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingRemoves
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingFind
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingConn__UpdateState
public import Proof.go_etcd_io.etcd.client.v3.naming.Link
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **naming's writes, linked.** -/
theorem wp_namingWrites [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    namingWrites.spec (GF := GF) (hG := hG) :=
  namingWrites.wp_proof (namingAdd.wp_proof naming.wp_NewAddUpdateOpts) (namingDel.wp_proof naming.wp_NewDeleteUpdateOpts)
    naming.endpointManager.wp_Update naming.endpointManager.wp_AddEndpoint naming.endpointManager.wp_DeleteEndpoint
    naming.endpointManager.wp_List EtcdGrove.strconv.Itoa.wp_proof context.wp_Background
    context.WithTimeoutBackground.wp_proof context.wp_ErrAny

/-- **naming's orchestrator, linked.** -/
theorem wp_RunNaming [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunNaming.spec (GF := GF) (hG := hG) :=
  RunNaming.wp_proof (newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients) ended.wp_proof
    (Watch_dist.wp_proof client.v3.watcher.wp_Watch context.wp_ErrAny) context.wp_ErrAny
    naming.wp_NewManager naming.endpointManager.wp_NewWatchChannel naming.wp_NewBuilder naming.builder.wp_Scheme
    naming.builder.wp_Build naming.resolver.wp_Close namingConn.UpdateState.wp_proof wp_namingWrites
    namingCollect.wp_proof (namingHistory.wp_proof namingSame.wp_proof namingRemoves.wp_proof)
    (namingFind.wp_proof namingHas.wp_proof) namingHas.wp_proof _root_.Perennial.time.wp_AfterFunc
    _root_.Perennial.time.Timer.wp_Stop EtcdGrove.strconv.Itoa.wp_proof EtcdGrove.Client.Close.wp_proof

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
