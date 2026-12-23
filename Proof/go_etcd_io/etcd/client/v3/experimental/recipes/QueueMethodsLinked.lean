/- Queue methods instantiated with the linked client and recipe primitives. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.Link
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitEvents
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitPrefixEvents
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueuePutNewKV
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueDeleteRevKey
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueNewUniqueKV
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueClaimFirstKey
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueNew
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueEnqueue
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueDequeue

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

theorem wp_NewQueueNetwork : NewQueue.specQueue (GF := GF) (hG := hG) :=
  NewQueue.wp_proofQueue context.wp_TODO

theorem wp_putNewKVQueue : putNewKV.specQueue (GF := GF) (hG := hG) :=
  putNewKV.wp_proofQueue v3.wp_Version v3.wp_Compare v3.wp_WithLease v3.wp_OpPut context.wp_TODO

theorem wp_deleteRevKeyQueue : deleteRevKey.specQueue (GF := GF) (hG := hG) :=
  deleteRevKey.wp_proofQueue v3.wp_ModRevision v3.wp_Compare v3.wp_OpDelete context.wp_TODO

theorem wp_waitEventsQueue [HasExt reflectExt] : waitEvents.specQueue (GF := GF) (hG := hG) :=
  waitEvents.wp_proofQueue v3.WatchResponse.wp_Err

theorem wp_WaitPrefixEventsQueue [HasExt reflectExt] :
    WaitPrefixEvents.specQueue (GF := GF) (hG := hG) :=
  WaitPrefixEvents.wp_proofQueue v3.wp_WithPrefix v3.wp_WithRev wp_waitEventsQueue

theorem Queue.wp_EnqueueNetwork [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] :
    Queue.Enqueue.specQueue (GF := GF) (hG := hG) :=
  Queue.Enqueue.wp_proofQueue (newUniqueKV.wp_proofQueue wp_putNewKVQueue)

theorem Queue.wp_DequeueNetwork [HasExt reflectExt] :
    Queue.Dequeue.specQueue (GF := GF) (hG := hG) :=
  Queue.Dequeue.wp_proofQueue v3.wp_WithFirstRev (claimFirstKey.wp_proofQueue wp_deleteRevKeyQueue)
    wp_WaitPrefixEventsQueue wp_deleteRevKeyQueue

/-- A client may begin without having read any revision. The first Get
still supplies a positive revision if the queue must start a watch. -/
theorem Queue.wp_DequeueNetworkZero [HasExt reflectExt] (q client : Loc) (kp : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ networkQueue q client kp }}
      (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Dequeue")) (Val #()))
    {{ (v : GoString) (err : GoInterface), RET (PairV #v #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (it : EtcdKv) (r : w64), etcdReached r ∗
          dequeuedAt kp kp it r ∗ queueSelection kp (W64 0) it r ∗
          ⌜v = it.value ∧ sint.Z (W64 0) < sint.Z r⌝) ∨
        ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hq⟩ HΦ
  ihave #H0 := etcdReached_zero (GF := GF)
  iapply Queue.wp_DequeueNetwork q client kp (W64 0) $$ [$Hpkg $Hlt $Hq $H0] HΦ
  ipureintro; decide

theorem Queue.wp_EnqueueNetworkZero [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt]
    (q client : Loc) (kp val : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
        levelTok 0 ∗ networkQueue q client kp ∗ ⌜val.length ≤ recipesStrMax⌝ }}
      (App (Val (q @!! go.GoType.PointerType Queue.ty @!! go!"Enqueue")) (Val #val))
    {{ (err : GoInterface), RET #err; levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (key : GoString) (r : w64), etcdReached r ∗
          keyCreatedAt kp key val (W64 0) r ∗ etcdRevToken r ∗
          ⌜(kp ++ go!"/") <+: key ∧ sint.Z (W64 0) ≤ sint.Z r⌝) ∨
        ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Hpkg, Hlt, #Hq, %Hval⟩ HΦ
  ihave #H0 := etcdReached_zero (GF := GF)
  iapply Queue.wp_EnqueueNetwork q client kp val (W64 0) $$ [$Hpkg $Hlt $Hq $H0] HΦ
  ipureintro; exact Hval

end Perennial.EtcdGrove.recipes
end
