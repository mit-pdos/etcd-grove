/- Lock and Campaign use the same queue reads and the same four write shapes. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WaitWatch
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Contender
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency client
open go_etcd_io.etcd.server.v3.etcdserver

theorem contenderTxn_keep (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (t : TxnModel) (ht : contenderTxn t) (σ : KVState) (h : γ.W σ.changes) :
    γ.W (kvOpStep (.txn (txnWireOf t)) σ).changes := by
  rw [hW] at h ⊢
  apply onePutLog_step P _ _ σ h
  apply fenceWrite_onePutTxn
  cases ht with
  | acquire pfx k id => exact .acquire pfx k id
  | campaign k v id => exact .campaign k v id
  | proclaim k c v id => exact .proclaim k c v id
  | resign k c => exact .resign k c

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

def locksClient (γ : KMNames) (cl : Loc) (pfx : GoString) : IProp GF :=
  iprop(contenderOps (EM := etcdModelOfKV γ) cl pfx ∗ queueClient γ cl pfx)

instance locksClient_persistent (γ : KMNames) (cl : Loc) (pfx : GoString) :
    Persistent (locksClient (GF := GF) γ cl pfx) := by
  unfold locksClient contenderOps; infer_instance

theorem locksClient_ops (γ : KMNames) (cl : Loc) (pfx : GoString) :
    locksClient (GF := GF) γ cl pfx ⊢ contenderOps (EM := etcdModelOfKV γ) cl pfx := by
  unfold locksClient
  iintro ⟨$, -⟩

end Perennial.EtcdGrove.etcd_dist_client
