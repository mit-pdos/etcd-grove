/-
**The interim route axioms, consumed** (#85 S5/S6, h33, 2026-12-05; not linked): each draft route axiom's `.specRaft`,
taken as a hypothesis (as a proof takes its callees' specs; nothing here imports the axioms), gives the form the
peer mux's assembly consumes at the raft network's protocol, lending the mux's common per-request resource `Rs`
(`http.rsLends`, `notes/newpeerhandler-assembly.md` §2); and each S6 route axiom is implied by the proved spec of the
same function, so it claims no more than that spec with its unproved callee (`StorageVersion.spec`,
`store.hashByRev.spec`) did. No trusted text. Lean-first.

* `etcdhttp.versionHandler.specRaft_of_spec`, `EtcdServer.HashKVHandler.specRaft_of_spec`: the route axioms from
  the proved specs (at `verProtoOk_raft`, `hkvProtoOk_raft`; the version route's extra store token framed).
* `etcdhttp.verRouteOk_of_specRaft`, `etcdhttp.verRouteOk_of_spec`: the `/version` obligation from the route axiom
  (at `raftProto`) or from `versionHandler.spec` (any network whose protocol admits the answers).
* `etcdhttp.promoteRouteOk_of_specRaft`: the promote obligation from S5.
* `etcdhttp.membersRouteOk_of_specRaft`: the `/members` obligation from its route axiom.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandlerRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler__ServeHTTPRaft
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTPRaft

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

/-- **The `/version` route axiom is implied by `versionHandler.spec`** (proved over `StorageVersion.spec`): at the
raft network's protocol (`verProtoOk_raft`), lending the request's store token too (framed). -/
theorem etcdhttp.versionHandler.specRaft_of_spec
    (hVH : etcdhttp.versionHandler.spec (GF := GF) (hG := hG)) :
    etcdhttp.versionHandler.specRaft (GF := GF) (hG := hG) := by
  intro γn pa sp lg γ
  iintro %Φ ⟨#Hpkg, #Hsrv, -, -, -⟩ HΦ
  iapply (hVH (raftHttpNet (netRh γn)) pa sp (etcdhttp.verProtoOk_raft (netRh γn))) $$ [] [HΦ]
  · iframe Hpkg Hsrv
  iintro %f
  inext
  iintro ⟨%Hf, #Hh⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hf
  iintro !> %pats
  ihave #HL := http.rsLends_frame (srvBemuReader sp) (mvcc.api.mvccReaders γ 1)
  ihave Hlend := (http.handlerFnFor_lend (raftHttpNet (netRh γn)) pa
    iprop(srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1) (srvBemuReader sp) pats etcdhttp.verPath f) $$ HL
  iapply Hlend
  iexact Hh

/-- **The `/members/hashkv` route axiom is implied by `EtcdServer.HashKVHandler.spec`** (proved over
`store.hashByRev.spec`): its post at the raft network's protocol (`hkvProtoOk_raft`). -/
theorem EtcdServer.HashKVHandler.specRaft_of_spec
    (hH : EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG)) :
    EtcdServer.HashKVHandler.specRaft (GF := GF) (hG := hG) := by
  intro _ γn pa s lg γ
  iintro %Φ Hpre HΦ
  iapply (hH s lg γ) $$ [Hpre] [HΦ]
  · iexact Hpre
  iintro %h
  inext
  iintro ⟨Hlgr, %Hreg, #Hh⟩
  iapply HΦ
  iframe Hlgr
  isplitr
  · ipureintro; exact Hreg
  iintro !> %pats
  iapply Hh $$ %(raftHttpNet (netRh γn)) %pa %pats %(hkvProtoOk_raft (netRh γn))

/-- **The `/version` obligation from the route axiom**, at the raft network's protocol, for an `Rs` that lends the
route's need. -/
theorem etcdhttp.verRouteOk_of_specRaft
    (hAx : etcdhttp.versionHandler.specRaft (GF := GF) (hG := hG))
    (γn : NetNames GF) (pa : GoString) (Rs : IProp GF) (sp lg : Loc) (γ : mvcc.api.MvccName) :
    □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗ etcdhttp.verStoreOk sp γ ∗
      http.rsLends Rs iprop(srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1) ⊢
    etcdhttp.verRouteOk (raftHttpNet (netRh γn)) pa Rs sp := by
  iintro ⟨#Hsrv, #Hlg, #Hzl, #Hst, #HL⟩
  iunfold etcdhttp.verRouteOk
  iintro !> %Φ !> #Hpkg HΦ
  iapply (hAx γn pa sp lg γ) $$ [] [HΦ]
  · iframe Hpkg Hsrv Hlg Hzl Hst
  iintro %f
  inext
  iintro ⟨%Hf, #Hh⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hf
  iintro !> %pats
  ihave Hlend := (http.handlerFnFor_lend (raftHttpNet (netRh γn)) pa Rs
    iprop(srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1) pats etcdhttp.verPath f) $$ HL
  iapply Hlend
  iexact Hh

/-- **The `/version` obligation from `versionHandler.spec`**, on any network whose protocol admits the handler's
answers, for an `Rs` that lends the reader slot of `bemu`. -/
theorem etcdhttp.verRouteOk_of_spec
    (hVH : etcdhttp.versionHandler.spec (GF := GF) (hG := hG))
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (sp : Loc) (hP : etcdhttp.verProtoOk (H.proto a)) :
    □ etcdhttp.verSrvOk sp ∗ http.rsLends Rs (srvBemuReader sp) ⊢ etcdhttp.verRouteOk H a Rs sp := by
  iintro ⟨#Hsrv, #HL⟩
  iunfold etcdhttp.verRouteOk
  iintro !> %Φ !> #Hpkg HΦ
  iapply (hVH H a sp hP) $$ [] [HΦ]
  · iframe Hpkg Hsrv
  iintro %f
  inext
  iintro ⟨%Hf, #Hh⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hf
  iintro !> %pats
  ihave Hlend := (http.handlerFnFor_lend H a Rs (srvBemuReader sp) pats etcdhttp.verPath f) $$ HL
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

/-- **The `/members` obligation from its route axiom**, at the raft network's protocol, for any `Rs` (the handler
borrows nothing). -/
theorem etcdhttp.membersRouteOk_of_specRaft
    (hAx : etcdhttp.peerMembersHandler.ServeHTTP.specRaft (GF := GF) (hG := hG))
    (γn : NetNames GF) (pa : GoString) (Rs : IProp GF) (lg cl : Loc) (RM : membership.RcSide GF) (cid : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      membership.isRaftClusterG cl RM ∗ membership.clusterCid cl cid ∗ zapLoggerOk lg ⊢
    etcdhttp.membersRouteOk (raftHttpNet (netRh γn)) pa Rs lg cl := by
  iintro ⟨#Hpkg, #Hrc, #Hcid, #Hzl⟩
  iunfold etcdhttp.membersRouteOk
  iintro !> %hl %hv #Hhl %Hhv %pats
  obtain ⟨Hlg, Hcv⟩ := Hhv
  iunfold http.handlerFor
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  ihave #Hzl' : zapLoggerOk (GF := GF) hv.lg' $$ []
  · rw [Hlg]; iexact Hzl
  iapply (hAx γn pa Rs cl RM cid hl hv pats wi r R γk rd Hcv Hr.1 Hr.2) $$
    Hpkg Hrc Hcid Hhl Hzl' Hra Hreq Htk Hbody Hw Hhd %Hfl HRs

end lemmas

end EtcdGrove
end Perennial
