/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__GetMembersVersions.lean`, over `getMembersVersions`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetMembersVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getMembersVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem serverVersionAdapter.GetMembersVersions.wp_proof
    (hGMV : getMembersVersions.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hRT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.GetMembersVersions.spec (GF := GF) (hG := hG) := by
  intro va s cl lg U lid et tm
  wp_start as ⟨#Hva, #Hlg, #Hlgok, #Hcl, #Hrc, #Hpeers, #Hmid, #Hprt, #Het, #Htm⟩
  iunfold srvPeerRt at Hprt
  icases Hprt with ⟨%rt, #Hrtf, #Hrt⟩
  ihave #Hcfgp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply hMID s lid
  · iframe #
  (try wp_auto)
  wp_apply hRT _ et tm $$ [] as %d -
  · iframe #
  (try wp_auto)
  wp_apply hGMV lg cl U lid rt d $$ [] as %m Hm
  · iframe #
  (try wp_auto)
  iapply HΦ
  iexact Hm


end proof

end EtcdGrove
end Perennial
