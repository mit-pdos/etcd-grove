/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# etcd's client for Kubernetes on the dist cluster's client

`kubeView Γ`: the client view (`ClientView`, `client/v3/kubernetes/View.lean`) of a `clientv3.Client` whose `*kv` is a
client of the auth-off cluster's KV `Γ.kv` (`etcd_dist.kvCallsAt`), and its three laws, at which the package's `+V`
specs are applied. `kubeAt kc Γ`: `kubernetes.New`'s client over it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.View
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist kubernetes

section view
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The view (see the file header). -/
def kubeView (Γ : DistView) : ClientView GF where
  kvs := [Γ.kv]
  live := iprop(True)
  handle cl := iprop(∃ api : Loc, kvCallsAt cl api Γ)
  kvAt api := client.isKv api Γ.kv false
  txnAt tp ci cd b := iprop(∃ (addrs : List GoString) (api : Loc),
    txnObjAt tp addrs ci cd b ∗ txnKvIs tp api ∗ client.isKv api Γ.kv false)

instance kubeView_handle_persistent (Γ : DistView) (cl : Loc) :
    Persistent ((kubeView (GF := GF) Γ).handle cl) := by
  unfold kubeView; infer_instance

theorem kubeView_kvField (Γ : DistView) : (kubeView (GF := GF) Γ).kvField := by
  intro cl
  simp only [kubeView]
  iintro ⟨%api, #H⟩
  iunfold kvCallsAt at H
  icases H with ⟨#Hf, #Hkv⟩
  iexists api
  iframe #

theorem kubeView_rangeLaw (h_get : kvGetFuture.law (GF := GF) (hG := hG)) (Γ : DistView) :
    (kubeView (GF := GF) Γ).rangeLaw :=
  kv_rangeLaw h_get _ Γ.kv rfl (fun _ => rfl)

theorem kubeView_txnLaws
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) (Γ : DistView) :
    (kubeView (GF := GF) Γ).txnLaws :=
  kv_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit _ Γ.kv rfl (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- **`kubernetes.New`'s client `kc`** of the cluster's KV (persistent). -/
def kubeCl (kc : Loc) (Γ : DistView) : IProp GF :=
  iprop(∃ cl : Loc, kc ↦□ (go_etcd_io.etcd.client.v3.kubernetes.Client.mk cl
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #kc)) ∗
    (kubeView Γ).handle cl)

instance kubeCl_persistent (kc : Loc) (Γ : DistView) : Persistent (kubeCl (GF := GF) kc Γ) := by
  unfold kubeCl; infer_instance

end view

end etcd_dist_client
end EtcdGrove
end Perennial
