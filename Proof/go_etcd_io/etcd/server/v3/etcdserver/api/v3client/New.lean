/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3client/New.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.New
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.client.v3.WithZapLogger
public import Spec.go_etcd_io.etcd.client.v3.NewCtxClient
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewQuotaKVServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewQuotaLeaseServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewWatchServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewClusterServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewAuthServer
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.KvServerToKvClient
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.LeaseServerToLeaseClient
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.WatchServerToWatchClient
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.MaintenanceServerToMaintenanceClient
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.ClusterServerToClusterClient
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter.AuthServerToAuthClient
public import Spec.go_etcd_io.etcd.client.v3.NewKVFromKVClient
public import Spec.go_etcd_io.etcd.client.v3.NewLeaseFromLeaseClient
public import Spec.go_etcd_io.etcd.client.v3.NewWatchFromWatchClient
public import Spec.go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient
public import Spec.go_etcd_io.etcd.client.v3.NewClusterFromClusterClient
public import Spec.go_etcd_io.etcd.client.v3.NewAuthFromAuthClient
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.proxy.grpcproxy go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Assumptions]

theorem v3client.New.wp_proof
    (wp_Logger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (wp_WithZapLogger : WithZapLogger.spec (GF := GF) (hG := hG))
    (wp_NewCtxClient : NewCtxClient.spec (GF := GF) (hG := hG))
    (wp_NewQuotaKVServer : v3rpc.NewQuotaKVServer.spec (GF := GF) (hG := hG))
    (wp_KvServerToKvClient : adapter.KvServerToKvClient.spec (GF := GF) (hG := hG))
    (wp_NewKVFromKVClient : NewKVFromKVClient.spec (GF := GF) (hG := hG))
    (wp_NewQuotaLeaseServer : v3rpc.NewQuotaLeaseServer.spec (GF := GF) (hG := hG))
    (wp_LeaseServerToLeaseClient : adapter.LeaseServerToLeaseClient.spec (GF := GF) (hG := hG))
    (wp_NewLeaseFromLeaseClient : NewLeaseFromLeaseClient.spec (GF := GF) (hG := hG))
    (wp_NewWatchServer : v3rpc.NewWatchServer.spec (GF := GF) (hG := hG))
    (wp_WatchServerToWatchClient : adapter.WatchServerToWatchClient.spec (GF := GF) (hG := hG))
    (wp_NewWatchFromWatchClient : NewWatchFromWatchClient.spec (GF := GF) (hG := hG))
    (wp_NewMaintenanceServer : v3rpc.NewMaintenanceServer.spec (GF := GF) (hG := hG))
    (wp_MaintenanceServerToMaintenanceClient : adapter.MaintenanceServerToMaintenanceClient.spec (GF := GF) (hG := hG))
    (wp_NewMaintenanceFromMaintenanceClient : NewMaintenanceFromMaintenanceClient.spec (GF := GF) (hG := hG))
    (wp_NewClusterServer : v3rpc.NewClusterServer.spec (GF := GF) (hG := hG))
    (wp_ClusterServerToClusterClient : adapter.ClusterServerToClusterClient.spec (GF := GF) (hG := hG))
    (wp_NewClusterFromClusterClient : NewClusterFromClusterClient.spec (GF := GF) (hG := hG))
    (wp_NewAuthServer : v3rpc.NewAuthServer.spec (GF := GF) (hG := hG))
    (wp_AuthServerToAuthClient : adapter.AuthServerToAuthClient.spec (GF := GF) (hG := hG))
    (wp_NewAuthFromAuthClient : NewAuthFromAuthClient.spec (GF := GF) (hG := hG)) :
    v3client.New.spec (GF := GF) (hG := hG) := by
  intro s C d Hq
  wp_start as ⟨#Hcfg, #Hpi, %Hd, Hrd⟩
  iunfold v3rpc.grpcCfgOk at Hcfg
  icases Hcfg with ⟨#Hraft, #Hwok, #Hkv, #Hids, #Hlg0, #Hlg0k, #Hlg, #Hlgk, #Hqb, #Hmid, #Hn, %Hmax, -, -, #Hcl, -, -, -,
    -, -, -, #Hm, -, -, -, -, -, -, -, -, -, #Hmvcc, -⟩
  ihave #Hlg0n : zapLoggerOrNil (GF := GF) C.lg0 $$ []
  · unfold zapLoggerOrNil; iright; iexact Hlg0k
  iapply wp_fupd
  wp_auto
  wp_apply _root_.Perennial.context.wp_Background
  wp_apply wp_Logger s C.lg $$ [$Hlg $Hlgk $Hrd] as ⟨-, Hrd⟩
  wp_apply wp_WithZapLogger C.lg $$ [] as %f #Hf
  · unfold zapLoggerOrNil; iright; iexact Hlgk
  wp_apply wp_slice_literal (V := GoFunc) [f]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  wp_auto
  wp_apply wp_NewCtxClient _ _ [f] $$ [] as %c ⟨#Hcore, Hun⟩
  · iframe #
    ileft; iapply _root_.Perennial.context.ctxBg_background
  iunfold ctxClientUnset at Hun
  icases Hun with ⟨fKV, fLease, fWatcher, fMaint, fCluster, fAuth⟩
  ihave #Hcore' := Hcore
  iunfold ctxClientCore at Hcore'
  icases Hcore' with ⟨%Hcnn, #Hclg, -, #Hco, -⟩
  wp_apply wp_NewQuotaKVServer s C.A C.n C.lg C.qb Hq Hmax $$ [] as %kv ⟨%q1, %p1, %cid1, %mid1, %Hkv, #Hq1, #Hp1⟩
  · iframe #
  subst Hkv
  wp_apply wp_KvServerToKvClient as %a1v ⟨%a1, %Ha1, #Ha1⟩
  subst Ha1
  wp_apply wp_NewKVFromKVClient _ c _ $$ [] as %k1v ⟨%k1, %Hk1, #Hk1⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk1
  wp_apply wp_NewQuotaLeaseServer s C.A C.lg0 C.lg C.qb Hq $$ [] as %lv ⟨%q2, %p2, %cid2, %mid2, %Hlv, #Hq2, #Hp2⟩
  · iframe #
  subst Hlv
  wp_apply wp_LeaseServerToLeaseClient as %a2v ⟨%a2, %Ha2, #Ha2⟩
  subst Ha2
  wp_apply wp_NewLeaseFromLeaseClient _ c _ _ $$ [] as %k2v ⟨%k2, %Hk2, #Hk2, #Hk2c⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk2
  wp_apply wp_NewWatchServer s C.E C.tag C.wsl C.lg0 C.m d $$ [] as %wv ⟨%p3, %lg3, %cid3, %mid3, %Hwv, #Hp3, -⟩
  · iframe #; ipureintro; exact Hd
  subst Hwv
  wp_apply wp_WatchServerToWatchClient as %a3v ⟨%a3, %Ha3, #Ha3⟩
  subst Ha3
  wp_apply wp_NewWatchFromWatchClient _ c _ $$ [] as %k3v ⟨%k3, %lg3', %Hk3, Hk3⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk3
  wp_alloc ww as Hww
  wp_auto
  iStructNamedPrefix Hww "w"
  ipersist wWatcher
  wp_apply wp_NewMaintenanceServer s C.A C.lg0 C.wsl GoInterface.nil C.E.γ $$ [] as %mv ⟨%p4, %Hmv⟩
  · iframe #
  subst Hmv
  wp_apply wp_MaintenanceServerToMaintenanceClient as %a4v ⟨%a4, %Ha4, #Ha4⟩
  subst Ha4
  wp_apply wp_NewMaintenanceFromMaintenanceClient _ c _ $$ [] as %k4v ⟨%k4, %Hk4, #Hk4⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk4
  wp_apply wp_NewClusterServer s C.c $$ [] as %p5 #Hp5
  · iframe #
  wp_apply wp_ClusterServerToClusterClient as %a5v ⟨%a5, %Ha5, #Ha5⟩
  subst Ha5
  wp_apply wp_NewClusterFromClusterClient _ c _ $$ [] as %k5v ⟨%k5, %Hk5, #Hk5⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk5
  wp_auto
  wp_apply wp_NewAuthServer s as %p6 #Hp6
  wp_apply wp_AuthServerToAuthClient as %a6v ⟨%a6, %Ha6, #Ha6⟩
  subst Ha6
  wp_apply wp_NewAuthFromAuthClient _ c _ $$ [] as %k6v ⟨%k6, %Hk6, #Hk6⟩
  · iframe #; ipureintro; exact Hcnn
  subst Hk6
  wp_auto
  ipersist fKV
  ipersist fLease
  ipersist fWatcher
  ipersist fMaint
  ipersist fCluster
  ipersist fAuth
  imodintro
  iapply HΦ
  iframe Hrd
  unfold v3client.inProcClient
  iframe Hcore
  isplitr
  · unfold v3client.kvField; iexists k1, a1, q1, p1, cid1, mid1; iframe #
  isplitr
  · unfold v3client.leaseField; iexists k2, a2, q2, p2, cid2, mid2; iframe #
  isplitl [Hk3]
  · unfold v3client.watcherField; iexists ww, k3, lg3', a3, p3, lg3, cid3, mid3; iframe Hk3; iframe #
  isplitr
  · unfold v3client.maintenanceField; iexists k4, a4, p4; iframe #
  isplitr
  · unfold v3client.clusterField; iexists k5, a5, p5; iframe #
  · unfold v3client.authField; iexists k6, a6, p6; iframe #

end proof

end EtcdGrove
end Perennial
