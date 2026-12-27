/- The proxy is an ordinary client of the cluster. Its own table shares the
   cluster's KV names, with no reference to a server-local pointer. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ProxyReadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readproxy
open Iris Iris.BI Iris.ProofMode Net etcd_dist grpcproxy
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy (Serve)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt] [HasExt netExt] [π : NetProtoGS]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 1200000 in
theorem Serve.wp_proof (addr : GoString) (eps : GoSlice) (members : List GoString) (Γ : DistView)
    (V : client.WEnv GF) (hplain : plainEndpoints members) (hauth : Γ.auth = false)
    (ht : 2 ≤ threadBound GF) (hb : threadBound GF ≤ 2 ^ 30) (hfit : grpcRepliesFit) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy ∗
       levelTok 0 ∗ eps ↦*□ members ∗ callerMembersAt (Gg := hG.goose_globalGS) members Γ ∗
       proxyAddrAt addr Γ.kv }}
      (App (App (Val (@! Serve)) (Val #addr)) (Val #eps))
    {{ RET #(); True }} := by
  letI : ThreadBoundLe GF (2 ^ 30) := ⟨hb⟩
  wp_start as ⟨Ht, #He, #Hm, #Ha⟩
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy $$ []
  · iPkgInit
  ihave #Pg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Pn : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Htracing : iprop(tracingOff : IProp GF) $$ []
  · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
    iPkgInit
  wp_auto
  wp_apply zap.NewNop.wp_proof as %lg #Hlg
  wp_apply (etcdstart.wp_NewClients eps members lg V hb hplain) $$ [$Ht] as %cl %err ⟨-, Hcl⟩
  · iframe #
  icases Hcl with (⟨%he, #Hcl, -⟩ | %hfail)
  rotate_left
  · obtain ⟨he, -⟩ := hfail
    cases err with
    | nil => exact absurd rfl he
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst err
  wp_auto
  wp_apply (wp_NewKvProxy_at_members cl members V hb) $$ [$Hcl] as %p %done ⟨-, Hfields, -⟩
  icases Hfields with ⟨%api, %cache, Hkv, Hcache, Hcc, Hobj⟩
  wp_apply wp_NewServer $$ [] as %gs Hnew
  · iexact Htracing
  wp_apply (wp_RegisterKVServer_proxy p gs api members cache Γ hauth ht)
    $$ [$Hkv $Hcache $Hcc $Hobj $Hm $Hnew] as ⟨Hsrv, Hcalls⟩
  wp_apply (wp_Listen_proxy addr Γ.kv) $$ [$Ha] as %lis %err Hlis
  icases Hlis with (⟨%he, Hl⟩ | %he)
  · subst err
    wp_auto
    wp_apply (wp_Serve_proxy p gs api members Γ.kv none lis addr hfit)
      $$ [$Hcalls $Hsrv $Hl $Ha] as %_ -
    iapply HΦ; itrivial
  cases err with
  | nil => exact absurd rfl he
  | ok ei => ?_
  wp_auto
  iapply HΦ; itrivial

end Perennial.EtcdGrove.readproxy
