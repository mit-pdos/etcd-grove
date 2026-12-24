/-
**The STM transfers workload of `examples/etcd/dist/client`, linked** (#102 item 13): `RunSTM.wp_proof` and its functions'
at their callees' linked results: the STM library's (`client/v3/concurrency/Link.lean`), the cross-machine clientv3 calls,
and the client's STM on an owned prefix (`isEtcdSTMClient_of_new`). No axiom of its own. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.context.WithTimeoutBackgroundMd
public import Proof.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunSTM
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmAudit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmBalance
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmKey
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PfxSTMClientLinked
public import Proof.strconv.FormatInt

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist go_etcd_io.etcd.client.v3.concurrency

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

/-- **stm's balance, linked.** -/
theorem wp_stmBalance : stmBalance.spec (GF := GF) (hG := hG) :=
  stmBalance.wp_proof _root_.Perennial.strconv.wp_Atoi _root_.Perennial.errors.wp_New

/-- **stm's transfer, linked.** -/
theorem wp_stmTransfer [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    stmTransfer.spec (GF := GF) (hG := hG) :=
  stmTransfer.wp_proof (stmKey.wp_proof EtcdGrove.strconv.Itoa.wp_proof) wp_stmBalance
    (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64) EtcdGrove.strconv.Itoa.wp_proof
    context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny concurrency.wp_WithAbortContext
    concurrency.wp_WithIsolation concurrency.wp_NewSTM sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

/-- **stm's audit, linked.** -/
theorem wp_stmAudit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    stmAudit.spec (GF := GF) (hG := hG) :=
  stmAudit.wp_proof wp_stmBalance context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    (WithPrefix.wp_proof getPrefix.wp_proof) client.v3.kv.wp_Get sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

/-- **stm's orchestrator, linked.** -/
theorem wp_RunSTM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunSTM.spec (GF := GF) (hG := hG) :=
  RunSTM.wp_proof isEtcdSTMClient_of_new (newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients) ended.wp_proof
    (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64) wp_stmTransfer wp_stmAudit
    EtcdGrove.strconv.Itoa.wp_proof EtcdGrove.strconv.FormatInt.wp_proof client.v3.Client.wp_Close
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
