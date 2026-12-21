/- Link the two checks with the concurrency client methods. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WaitWatchLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency
open EtcdGrove.client (KMNames etcdModelOfKV)

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem wp_locks_waitDeletes (γ : KMNames) :
    waitDeletes.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  intro ctx cs cl pfx maxCreateRev lo
  iintro %Φ ⟨#Hp, Hlt, #Hcl, #Hctx, #Hmd, #Hcc, #Hlo, %Hreq⟩ HΦ
  iunfold locksClient at Hcl
  icases Hcl with ⟨-, #Hq⟩
  iapply (wp_waitDeletes_queue γ ctx cs cl pfx maxCreateRev lo) $$ [Hlt] HΦ
  iframe Hlt
  iframe #
  ipureintro; exact Hreq

theorem wp_locks_NewMutex (γ : KMNames) :
    NewMutex.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact NewMutex.wp_proof_at (locksClient γ)

theorem wp_locks_NewElection (γ : KMNames) :
    NewElection.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact NewElection.wp_proof_at (locksClient γ)

theorem wp_locks_Mutex_tryAcquire (γ : KMNames) :
    Mutex.tryAcquire.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Mutex.tryAcquire.wp_proof_at (locksClient γ) (locksClient_ops γ)
    Session.wp_Client Session.wp_Lease v3.wp_CreateRevision v3.wp_Compare
    v3.wp_WithLease v3.wp_OpPut v3.wp_OpGet v3.wp_WithFirstCreate ResponseOp.wp_GetResponseRange

theorem wp_locks_Mutex_Unlock (γ : KMNames) :
    Mutex.Unlock.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Mutex.Unlock.wp_proof_at (locksClient γ) (locksClient_ops γ)
    Session.wp_Client

theorem wp_locks_Mutex_Lock (γ : KMNames) :
    Mutex.Lock.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Mutex.Lock.wp_proof_at (locksClient γ) (locksClient_ops γ)
    (wp_locks_Mutex_tryAcquire γ) ResponseOp.wp_GetResponseRange Session.wp_Client
    (wp_locks_waitDeletes γ) v3.Client.wp_Ctx (wp_locks_Mutex_Unlock γ)

theorem wp_locks_Election_Proclaim (γ : KMNames) :
    Election.Proclaim.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Election.Proclaim.wp_proof_at (locksClient γ) (locksClient_ops γ)
    Session.wp_Client v3.wp_CreateRevision v3.wp_Compare Session.wp_Lease v3.wp_WithLease v3.wp_OpPut

theorem wp_locks_Election_Resign (γ : KMNames) :
    Election.Resign.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Election.Resign.wp_proof_at (locksClient γ) (locksClient_ops γ)
    Session.wp_Client v3.wp_CreateRevision v3.wp_Compare v3.wp_OpDelete

theorem wp_locks_Election_Campaign (γ : KMNames) :
    Election.Campaign.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact Election.Campaign.wp_proof_at (locksClient γ) (locksClient_ops γ)
    Session.wp_Client Session.wp_Lease v3.wp_CreateRevision v3.wp_Compare
    v3.wp_WithLease v3.wp_OpPut v3.wp_OpGet ResponseOp.wp_GetResponseRange
    (wp_locks_Election_Proclaim γ) (wp_locks_Election_Resign γ) (wp_locks_waitDeletes γ) v3.Client.wp_Ctx

end Perennial.EtcdGrove.etcd_dist_client
