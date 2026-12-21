/- One contender checks its mutex acquisition and then its election result. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.contend
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewMutex
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Lock
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Key
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__IsOwner
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Unlock
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Client
public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewElection
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Campaign
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Key
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Rev
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Resign
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.Compare

@[expose] public section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency etcd_dist
open EtcdGrove.client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem contend.wp_proof
    (hNewMutex : ∀ γ : KMNames,
      NewMutex.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hMutexLock : ∀ γ : KMNames,
      Mutex.Lock.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hMutexKey : ∀ [_EM : EtcdModel GF], Mutex.Key.spec (GF := GF) (hG := hG))
    (hMutexIsOwner : ∀ [_EM : EtcdModel GF], Mutex.IsOwner.spec (GF := GF) (hG := hG))
    (hMutexUnlock : ∀ γ : KMNames,
      Mutex.Unlock.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hSessionClient : ∀ [_EM : EtcdModel GF], Session.Client.spec (GF := GF) (hG := hG))
    (hNewElection : ∀ γ : KMNames,
      NewElection.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hElectionCampaign : ∀ γ : KMNames,
      Election.Campaign.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hElectionKey : ∀ [_EM : EtcdModel GF], Election.Key.spec (GF := GF) (hG := hG))
    (hElectionRev : ∀ [_EM : EtcdModel GF], Election.Rev.spec (GF := GF) (hG := hG))
    (hElectionResign : ∀ γ : KMNames,
      Election.Resign.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (locksClient γ))
    (hCreateRevision : ∀ [_EM : EtcdModel GF], CreateRevision.spec (GF := GF) (hG := hG))
    (hCompare : ∀ [_EM : EtcdModel GF], Compare.spec (GF := GF) (hG := hG))
    (hcheck : fencePair.check.spec (GF := GF) (hG := hG)) :
    contend.spec (GF := GF) (hG := hG) := by
  intro π cl api s locks leaders eps V Γ ci cd γ σ P mn en ids side value hW hm he hne hv
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hctx, #Hmd, #Hcan, #Hce, #Hkv, #Hinv, #Hs, #Hmc, #Hec,
    #Hm, Hmt, #He, Het⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
  wp_auto
  wp_apply hNewMutex γ s σ cl (ids side) go!"locks/mutex" $$ [$Pn $Hs $Hmc] as %m ⟨#Hmut, Hst⟩
  · ipureintro; decide
  ihave #H0 : etcdReached (GF := GF) (W64 0) $$ []
  · iapply etcdReached_zero
  (try wp_auto)
  wp_apply hMutexLock γ m s σ cl (ids side) lockPrefix MutexSt.init ci cd (W64 0)
    $$ [$Pn $Hlt $Hmut $Hst $Hctx $Hmd $Hcan $H0] as %err ⟨Hlt, Hres⟩
  cases err
  case ok => wp_auto; iapply HΦ; iexact Hlt
  icases Hres with (⟨-, %k, %rev, %R, %hdr, Hst, -, -, Hlock, ⟨%resp, %fresh, Hacq⟩, %Hrev⟩ |
      ⟨Herr, -⟩ | ⟨%Herr, -⟩)
  rotate_left
  · iunfold isPkgErr at Herr
    icases Herr with ⟨-, %Hne⟩
    contradiction
  · contradiction
  ihave #Hf := lock_fence lockPrefix k rev R Hrev.2.2.1 Hrev.2.2.2 $$ Hlock
  (try wp_auto)
  wp_apply hSessionClient s σ cl (ids side) $$ [$Pn $Hs]
  (try wp_auto)
  wp_apply hMutexKey m ⟨k, rev, hdr⟩ $$ [$Pn $Hst] as Hst
  (try wp_auto)
  wp_apply hMutexIsOwner m ⟨k, rev, hdr⟩ $$ [$Pn $Hst] as %cmp ⟨Hst, #Hcmp⟩
  (try wp_auto)
  wp_apply hcheck cl api locks eps V Γ ci cd γ P lockPrefix mn ids side cmp k rev R resp fresh
    hW hm (by decide) hne $$ [$Hlt $Hmt $Hacq] as %ok Hlt
  · iframe #
    iExactEq Hcmp; rfl
  (try wp_auto)
  wp_apply hMutexUnlock γ m s σ cl (ids side) lockPrefix ⟨k, rev, hdr⟩ ci cd (W64 0)
    $$ [$Pn $Hlt $Hmut $Hst $Hctx $Hmd $H0] as %err ⟨Hlt, -⟩
  cases err
  case ok => wp_auto; iapply HΦ; iexact Hlt
  cases ok
  case false => wp_auto; iapply HΦ; iexact Hlt
  wp_auto
  wp_apply hNewElection γ s σ cl (ids side) go!"locks/election" $$ [$Pn $Hs $Hec] as %e ⟨#Hel, Hes⟩
  · ipureintro; decide
  (try wp_auto)
  wp_apply hElectionCampaign γ e s σ cl (ids side) electionPrefix ElectionSt.init ci cd value (W64 0)
    $$ [$Pn $Hlt $Hel $Hes $Hctx $Hmd $Hcan $H0] as %err ⟨Hlt, Hres⟩
  · ipureintro; exact hv
  cases err
  case ok => wp_auto; iapply HΦ; iexact Hlt
  icases Hres with (⟨-, %ek, %er, %r, %rv, %eR, %eh, Hes, -, -, -, ⟨%et, %ef, Heacq⟩, Hlead, %Her⟩ |
      ⟨%Herr, -⟩)
  rotate_left
  · contradiction
  obtain ⟨-, Hpos, Hle, -, Hrv, HR⟩ := Her
  ihave #Hef := campaign_fence electionPrefix ek er eR Hpos (by omega) $$ Hlead
  (try wp_auto)
  wp_apply hElectionKey e s ⟨ek, er, s, eh⟩ $$ [$Pn $Hes] as Hes
  (try wp_auto)
  wp_apply hCreateRevision ek $$ [$Pc] as %guard #Hguard
  (try wp_auto)
  wp_apply hElectionRev e s ⟨ek, er, s, eh⟩ $$ [$Pn $Hes] as Hes
  (try wp_auto)
  wp_apply hCompare guard (cmpKeyM .create ek) go!"=" .eq _ (.num er) $$ [$Pc $Hguard] as %owner #Howner
  · ipureintro; exact ⟨by decide, er, Or.inl rfl, rfl⟩
  (try wp_auto)
  wp_apply hSessionClient s σ cl (ids side) $$ [$Pn $Hs]
  (try wp_auto)
  wp_apply hElectionKey e s ⟨ek, er, s, eh⟩ $$ [$Pn $Hes] as Hes
  (try wp_auto)
  wp_apply hcheck cl api leaders eps V Γ ci cd γ P electionPrefix en ids side owner ek er eR et ef
    hW he (by decide) hne $$ [$Hlt $Het $Heacq] as %result Hlt
  · iframe #
    iExactEq Howner; rfl
  (try wp_auto)
  wp_apply hElectionResign γ e s σ cl (ids side) electionPrefix ⟨ek, er, s, eh⟩ ci cd (W64 0)
    $$ [$Pn $Hlt $Hel $Hes $Hctx $Hmd $H0] as %err ⟨Hlt, -⟩
  cases err <;> wp_auto <;> iapply HΦ <;> iexact Hlt

end Perennial.EtcdGrove.etcd_dist_client
