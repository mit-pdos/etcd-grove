/- Lean-first (no Rocq counterpart).

`NewPeerHandler_dist.wp_proofG` composes the peer mux at the raft network's protocol.
Each connection lends `peerReqRes γn τ ∗ threadTok` to the selected route through
`etcdhttp/PeerLend.lean`. The request predicate excludes the promotion subtree.
`NewPeerHandlerDistLinked.lean` discharges the other routes' contracts.
The downgrade and `/version` routes are lent at their need under a later (`PeerLend.lean`: the run pool's item is not
timeless and a request's contract gives no later credit); since h39 their specs (`DowngradeEnabledHandler.spec`, the
`versionHandler.spec`) are stated at that need.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RaftHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DowngradeEnabledHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersRoute
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVProtoRaft

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section routes
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [eh_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A one-pattern route at the mux's `Rs`**, from its handler at its own need `X`, which `Rs` lends. -/
theorem etcdhttp.routeOk_one (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF) (p : GoString)
    (h : GoInterface) :
    http.rsLends Rs X ∗ ⌜http.handlerRegOk h⌝ ∗ (□ ∀ pats : List GoString, http.handlerFor H a X pats p h) ⊢
      etcdhttp.routeOk H a Rs [p] h := by
  iintro ⟨#HL, %Hreg, #Hh⟩
  iunfold etcdhttp.routeOk
  iright
  isplitr
  · ipureintro; exact Hreg
  iintro !> %pats
  isplitl
  · iapply (http.handlerFor_lend H a Rs X pats p h) $$ HL
    iapply Hh
  · iempintro

/-- **A two-pattern route at the mux's `Rs`** (the lease handler's), as `routeOk_one`. -/
theorem etcdhttp.routeOk_two (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF) (p q : GoString)
    (h : GoInterface) :
    http.rsLends Rs X ∗ ⌜http.handlerRegOk h⌝ ∗
        (□ ∀ pats : List GoString, http.handlerFor H a X pats p h ∗ http.handlerFor H a X pats q h) ⊢
      etcdhttp.routeOk H a Rs [p, q] h := by
  iintro ⟨#HL, %Hreg, #Hh⟩
  iunfold etcdhttp.routeOk
  iright
  isplitr
  · ipureintro; exact Hreg
  iintro !> %pats
  ihave ⟨#H1, #H2⟩ := Hh $$ %pats
  isplitl
  · iapply (http.handlerFor_lend H a Rs X pats p h) $$ HL
    iexact H1
  isplitl
  · iapply (http.handlerFor_lend H a Rs X pats q h) $$ HL
    iexact H2
  · iempintro

/-- **The `/members` route's obligation**, from `peerMembersHandler.ServeHTTP`'s proved spec at etcd's cluster
contract, on a protocol that admits its answers (`peerMembersProtoOk_raft` at the raft network). -/
theorem etcdhttp.membersRouteOk_of_spec
    (hMem : etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk)
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (lg cl : Loc)
    (hP : etcdhttp.peerMembersProtoOk (H.proto a)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗
      etcdhttp.rcClusterOk (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl) ⊢
    etcdhttp.membersRouteOk H a Rs lg cl := by
  iintro ⟨#Hpkg, #Hzl, #Hrc⟩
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
  ihave #Hrc' : etcdhttp.rcClusterOk (GF := GF) hv.cluster' $$ []
  · rw [Hcv]; iexact Hrc
  iapply (hMem H a Rs hl hv wi r R γk rd hP Hr.1) $$ Hpkg Hhl Hzl' Hrc' Hra Htk Hbody Hw Hhd %Hfl HRs

end routes

namespace etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- `handlerOk` is persistent (as `etcdhttp/newPeerHandler.lean`'s local instance). -/
local instance handlerOk_persistent' (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) :
    Persistent (http.handlerOk H a Rs h) := by
  unfold http.handlerOk; infer_instance

/-- **`NewPeerHandler_dist.spec`, as this proof states it** (h37, 2026-12-05; h39: the statement's other
premises moved into `NewPeerHandler_dist.spec`, coordinator-E #85 7432141209; S4, 2026-12-05, #85 7436961410: the
run's `httpmuxgo121` setting too, so the two are now the same). -/
abbrev NewPeerHandler_dist.specG : Prop :=
  NewPeerHandler_dist.spec (GF := GF) (hG := hG)

/-- **`NewPeerHandler` on a started member, from its routes** (S09, 2026-12-12: promote route discharged
by `etcdhttp.promoteRouteOk_raft` via peer-address exclusion `raftNoPromote`, and `/version` route
discharged by the proved `etcdhttp.versionHandler.spec` via the member's pools). -/
theorem NewPeerHandler_dist.wp_proofG
    (hMvccP : mvcc.api.persistent.law (GF := GF))
    (hNPH : etcdhttp.newPeerHandler.spec (GF := GF))
    (hRaft : EtcdServer.RaftHandler.spec (GF := GF) (hG := hG))
    (hLease : EtcdServer.LeaseHandler.spec (GF := GF) (hG := hG))
    (hHKV : EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG))
    (hDg : EtcdServer.DowngradeEnabledHandler.spec (GF := GF) (hG := hG))
    (hMem : etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk)
    (hVerH : etcdhttp.versionHandler.spec (GF := GF) (hG := hG)) :
    NewPeerHandler_dist.specG (GF := GF) (hG := hG) := by
  intro _ HL lg s γn id τ on E ρ pa hDd hdir hlans hgo Hk Htie
  have hown : (netRh γn).owner pa = id := by
    rw [netRh_owner]; exact netOwner_of_mem γn.dir hDd id pa hdir
  have HT : 6 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  wp_start as ⟨#Hzl, #Hm, #Hrq, #Hpso, Hlgr, #Hsrc⟩
  ihave #Hpkgs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- the server's footprint
  ihave ⟨%nv, #Hpool⟩ := srvPeerServeOk_pools s E ρ $$ Hpso
  ihave ⟨%γg, #HLpool⟩ := etcdhttp.peerLend_pools HT (peerReqRes γn τ) s E ρ.rd nv $$ Hpool
  ihave ⟨#Hlr, #Hlp⟩ := srvPeerServeOk_lessor s E ρ $$ Hpso
  ihave ⟨%on', #Hrd⟩ := srvPeerServeOk_read s E ρ $$ Hpso
  ihave #Hhkv := srvPeerServeOk_hkv s E ρ $$ Hpso
  ihave ⟨%F, #Hdgs⟩ := srvPeerServeOk_dg s E ρ $$ Hpso
  ihave #Hvs := srvPeerServeOk_ver s E ρ $$ Hpso
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%rv, #Hrf⟩
  iunfold srvReadFieldsAtM at Hrf
  icases Hrf with ⟨-, -, #Hkva, #Hmvcc, -, -, -, -, -, #Hlga, #Hlgz, -⟩
  ihave #Hreq' := (isServerReqM_split on s E ρ).1 $$ Hrq
  icases Hreq' with ⟨⟨%v, #Hf⟩, -⟩
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, #Hrc, -⟩
  ihave #Hrco : etcdhttp.rcClusterOk (GF := GF) (interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #v.cluster) $$ []
  · iunfold etcdhttp.rcClusterOk
    ihave ⟨%Uc, #HrcG⟩ := membership.isRaftCluster_staticG v.cluster $$ Hrc
    iexists v.cluster, membership.rcStatic Uc, v.cid
    isplitr
    · ipureintro; rfl
    iframe Hcid
    iexact HrcG
  -- `NewPeerHandler`'s body
  wp_auto
  wp_apply (hRaft hgo s γn id τ pa hlans hown) $$ [] as %hr ⟨%Hrreg, #Hrh⟩
  · iframe #
  (try wp_auto)
  -- (lease timing S5 stage B) the lease handler's views at the deployment's auth setting `ρ.kv.au`
  ihave ⟨%on', #HrdA⟩ := srvPeerServeOk_read s E ρ $$ Hpso
  ihave %Hau' := isServerReadM_au on' s E ρ.rd $$ HrdA
  ihave %Hau := isServerReqM_au on s E ρ $$ Hrq
  ihave #HrdA' : isServerReadM (GF := GF) ρ.kv.au s E ρ.rd $$ []
  · rw [show ρ.kv.au = on' from Hau']; iexact HrdA
  ihave #HrqA : isServerReqM (GF := GF) ρ.kv.au s E ρ $$ []
  · rw [Hau]; iexact Hrq
  wp_apply (hLease s E ρ ρ.rd (mvcc.api.mvccLeases E.γ)) $$ [] as %hl ⟨%Hlreg, #Hlh⟩
  · iframe #
  (try wp_auto)
  wp_apply (hHKV s rv.lg E.γ E.γlv γg nv Hk) $$ [Hlgr] as %hh ⟨Hlgr, %Hhreg, #Hhh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  wp_apply (hDg s rv.lg ρ.rd F) $$ [Hlgr] as %hd ⟨Hlgr, %Hdreg, #Hdh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  -- `newPeerHandler(lg, s, ...)` at the raft network and `Rs_peer`
  ihave #HLraft := etcdhttp.peerLend_raft γn τ
  ihave #HLlease := etcdhttp.peerLend_leaseL iprop(peerReqRes γn τ ∗ threadTok) s E ρ.rd γg nv $$ HLpool
  ihave #HLhkv := etcdhttp.peerLend_hkv iprop(peerReqRes γn τ ∗ threadTok) s E ρ.rd γg nv $$ HLpool
  ihave #HLdg := etcdhttp.peerLend_dgL iprop(peerReqRes γn τ ∗ threadTok) s E ρ.rd γg nv $$ HLpool
  ihave #HLver := etcdhttp.peerLend_verLive iprop(peerReqRes γn τ ∗ threadTok) s E ρ.rd γg nv $$ HLpool
  ihave #Hmemr := etcdhttp.membersRouteOk_of_spec hMem (raftHttpNet (netRh γn)) pa
    iprop(peerReqRes γn τ ∗ threadTok) lg v.cluster (etcdhttp.peerMembersProtoOk_raft (netRh γn))
    $$ [Hpkg Hzl Hrco]
  · iframe #
  ihave #Hpror := etcdhttp.promoteRouteOk_raft (netRh γn) pa iprop(peerReqRes γn τ ∗ threadTok)
    lg (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s) v.cluster
  ihave #Hverr := etcdhttp.verRouteOk_of_spec hVerH (raftHttpNet (netRh γn)) pa
    iprop(peerReqRes γn τ ∗ threadTok) s rv.lg γg E.γ E.γbe E.γlv nv
    (etcdhttp.verProtoOk_raft (netRh γn)) $$ [Hvs Hlga Hlgz HLver]
  · iframe #
    iunfold etcdhttp.verReqRes
    iexact HLver
  ihave #Hraftr := http.handlerOk_lend (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    (srvServeRes γn τ) hr $$ HLraft Hrh
  ihave #Hleaser := etcdhttp.routeOk_two (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(▷ (levelTok 0 ∗ srvReadReader s ρ.rd)) go!"/leases" go!"/leases/internal" hl $$ [HLlease Hlh]
  · iframe HLlease
    isplitr
    · ipureintro; exact Hlreg
    iintro !> %pats
    iapply Hlh $$ %(raftHttpNet (netRh γn)) %pa %pats %(leasehttp.raftProto_leaseProtoOk (netRh γn) hlans)
  ihave #Hhkvr := etcdhttp.routeOk_one (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(▷ (levelTok 0 ∗ srvAttachRes s γg E.γ E.γlv nv)) hkvPath hh $$ [HLhkv Hhh]
  · iframe HLhkv
    isplitr
    · ipureintro; exact Hhreg
    iintro !> %pats
    iapply Hhh $$ %(raftHttpNet (netRh γn)) %pa %pats %(hkvProtoOkC_raft (netRh γn) Hk Htie)
  ihave #Hdgr := etcdhttp.routeOk_one (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(▷ srvReadReader s ρ.rd) dgPath hd $$ [HLdg Hdh]
  · iframe HLdg
    isplitr
    · ipureintro; exact Hdreg
    iintro !> %pats
    iapply Hdh $$ %(raftHttpNet (netRh γn)) %pa %pats %(dgProtoOk_raft (netRh γn))
  wp_apply (hNPH hgo (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) lg s v.cluster
    hr hl hh hd (etcdhttp.peerMuxAnsOk_raft (netRh γn) hlans) Hrreg) $$ [] as %h #Hh
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Hlgr Hh

end proof

end etcd_dist

end EtcdGrove
end Perennial

end
