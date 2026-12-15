/-
`verRouteOk_of_spec` adapts the proved version handler to the peer mux.
`promoteRouteOk_of_specRaft` records the alternative that takes a promotion contract.
Distributed members instead use `promoteRouteOk_raft` from `PeerAssembly.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler__ServeHTTPRaft

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The `/version` obligation from `versionHandler.spec`** (`/version` Stage C), on any network whose
protocol admits the handler's answers, for an `Rs` that lends `verReqRes sp γbe γlv r`. -/
theorem etcdhttp.verRouteOk_of_spec
    (hVH : etcdhttp.versionHandler.spec (GF := GF) (hG := hG))
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (sp lg : Loc) (γbe γlv : GName) (r : Qp)
    (hP : etcdhttp.verProtoOk (H.proto a)) :
    □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗
      http.rsLends Rs (etcdhttp.verReqRes sp γbe γlv r) ⊢ etcdhttp.verRouteOk H a Rs sp := by
  iintro ⟨#Hsrv, #Hlga, #Hlgz, #HL⟩
  iunfold etcdhttp.verRouteOk
  iintro !> %Φ !> #Hpkg HΦ
  iapply (hVH H a sp lg γbe γlv r hP) $$ [] [HΦ]
  · iframe Hpkg Hsrv Hlga Hlgz
  iintro %f
  inext
  iintro ⟨%Hf, #Hh⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hf
  iintro !> %pats
  ihave Hlend := (http.handlerFnFor_lend H a Rs (etcdhttp.verReqRes sp γbe γlv r) pats etcdhttp.verPath f) $$ HL
  iapply Hlend
  iexact Hh

/-- **The promote obligation from S5**, at the raft network's protocol, on the member's peer address, for an `Rs`
that lends `peerReqRes γn τ`. -/
theorem etcdhttp.promoteRouteOk_of_specRaft
    (hAx : etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft (GF := GF) (hG := hG))
    (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString) (Rs : IProp GF) (lg sp cl : Loc) (hdir : go!"http://" ++ pa ∈ γn.dir id) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      srvNetMember γn sp id τ ∗ isServerReqM on sp E ρ ∗ srvClusterAddr sp ↦□ cl ∗ zapLoggerOk lg ∗
      http.rsLends Rs (peerReqRes γn τ) ⊢
    etcdhttp.promoteRouteOk (raftHttpNet (netRh γn)) pa Rs lg
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #sp) cl := by
  iintro ⟨#Hpkg, #Hm, #Hrq, #Hcl, #Hzl, #HL⟩
  iunfold etcdhttp.promoteRouteOk
  iintro !> %hl %hv #Hhl %Hhv %pats
  obtain ⟨Hlg, Hsv, Hcv⟩ := Hhv
  ihave Hlend := (http.handlerFor_lend (raftHttpNet (netRh γn)) pa Rs (peerReqRes γn τ) pats etcdhttp.promotePat _) $$ HL
  iapply Hlend
  iunfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HX
  ihave #Hzl' : zapLoggerOk (GF := GF) hv.lg' $$ []
  · rw [Hlg]; iexact Hzl
  iapply (hAx γn id τ on E ρ pa sp cl hl hv pats wi r R γk rd hdir Hsv Hcv Hr.1 Hr.2) $$
    Hpkg Hm Hrq Hcl Hhl Hzl' Hra Hreq Htk Hbody Hw Hhd %Hfl HX

end lemmas

end EtcdGrove
end Perennial
