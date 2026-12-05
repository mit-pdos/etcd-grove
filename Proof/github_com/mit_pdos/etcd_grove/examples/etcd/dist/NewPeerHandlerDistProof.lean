/- Lean-first (no Rocq counterpart).

**`etcdhttp.NewPeerHandler(lg, s)` on a member machine, proved from its routes** (#85, h37, 2026-12-05;
`notes/newpeerhandler-assembly.md` §5 item 4; **not linked**): `NewPeerHandler_dist.wp_proofG`, the statement of
the interim axiom `NewPeerHandler_dist.wp_proof` under the premises the proof needs that the axiom's statement does
not have yet (`NewPeerHandler_dist.specG`), every callee a hypothesis. `NewPeerHandler`'s body (`peer.go:44-46`):
the four handler constructors on the `*EtcdServer` (through the `ServerPeerV2` interface), then
`newPeerHandler(lg, s, ...)` (`etcdhttp.newPeerHandler.spec`) at the raft network's protocol and the mux's common
per-request resource `Rs_peer = peerReqRes γn τ ∗ threadTok`, each route's need lent by `Rs_peer`
(`etcdhttp/PeerLend.lean`) and its protocol premise discharged at `raftProto`.

What separates it from replacing the axiom (the hypotheses beyond the callees' own specs):
* the premises `NewPeerHandler_dist.specG` adds to `NewPeerHandler_dist.spec`: the thread bound
  `[ThreadBoundLe GF (2 ^ 29)]` (`LeaseHandler.spec`'s, `HashKVHandler.spec`'s at `2 ^ 30`), `srvLevels`
  (level 3 of a request's goroutine token, for the run pool), `net.http.godebugHttpmuxgo121 ≠ go!"1"` (S4), and
  `dirHostsDistinct γn.dir` (`RaftHandler.spec` takes the address's owner, `netOwner_of_mem`);
* `hVer`: `srvPeerServeOk` gives the `/version` route's `etcdhttp.verSrvOk` (h36, `i85-pso`);
* `hDg`, `hVerH`: two callee triples in a stronger form than the specs/axiom state today
  (`PeerLend.lean`: the downgrade and version routes at their need under a later,
  since the run pool's item is not timeless and a request's contract gives no later credit);
* `hLease`: `EtcdServer.LeaseHandler.spec` as on `i85-lease-route/2026-12-05` (its proof rests on
  `leaseHandler.ServeHTTP`'s two `sorry`s).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RaftHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersRoute
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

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

/-- **The `/version` obligation from the route triple at the need under a later**
(`etcdhttp.versionHandler.specRaftLater`; as `verRouteOk_of_specRaft`). -/
theorem etcdhttp.verRouteOk_of_specRaftLater
    (hAx : etcdhttp.versionHandler.specRaftLater (GF := GF) (hG := hG))
    (γn : NetNames GF) (pa : GoString) (Rs : IProp GF) (sp lg : Loc) (γ : mvcc.api.MvccName) :
    □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗ etcdhttp.verStoreOk sp γ ∗
      http.rsLends Rs iprop(▷ (srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1)) ⊢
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
    iprop(▷ (srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1)) pats etcdhttp.verPath f) $$ HL
  iapply Hlend
  iexact Hh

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

/-- **`NewPeerHandler_dist.spec` under the premises its proof needs** (h37, 2026-12-05; see the file header): the
thread bound and the levels of a request's token (`[ThreadBoundLe GF (2 ^ 29)]`, `srvLevels`), the run's
`httpmuxgo121` setting (S4), and the directory's distinct hosts (the address's owner is the member). -/
abbrev NewPeerHandler_dist.specG : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)], srvLevels (GF := GF) → net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString),
  dirHostsDistinct γn.dir → go!"http://" ++ pa ∈ γn.dir id →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ ∗ srvPeerServeOk s E ρ ∗
      srvLgReader s }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h;
      http.handlerOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h ∗ srvLgReader s }}

/-- **`NewPeerHandler` on a started member, from its routes** (not linked; see the file header). -/
theorem NewPeerHandler_dist.wp_proofG
    (hMvccP : mvcc.api.persistent.law (GF := GF))
    (hNPH : etcdhttp.newPeerHandler.spec (GF := GF))
    (hRaft : EtcdServer.RaftHandler.spec (GF := GF) (hG := hG))
    (hLease : EtcdServer.LeaseHandler.spec (GF := GF) (hG := hG))
    (hHKV : EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG))
    (hDg : EtcdServer.DowngradeEnabledHandler.specLater (GF := GF) (hG := hG))
    (hMem : etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk)
    (hPro : etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft (GF := GF) (hG := hG))
    (hVerH : etcdhttp.versionHandler.specRaftLater (GF := GF) (hG := hG))
    (hVer : ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames), srvPeerServeOk (GF := GF) s E ρ ⊢
      etcdhttp.verSrvOk s) :
    NewPeerHandler_dist.specG (GF := GF) (hG := hG) := by
  intro _ HL hgo lg s γn id τ on E ρ pa hDd hdir
  have hown : (netRh γn).owner pa = id := by
    rw [netRh_owner]; exact netOwner_of_mem γn.dir hDd id pa hdir
  have hMR : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n) := hMvccP.2.2.2.2.2.2.2.1
  have HT : 4 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  wp_start as ⟨#Hzl, #Hm, #Hrq, #Hpso, Hlgr⟩
  ihave #Hpkgs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- the server's footprint
  ihave #Hpool := srvPeerServeOk_runPool s E ρ $$ Hpso
  ihave ⟨#Hlr, #Hlp⟩ := srvPeerServeOk_lessor s E ρ $$ Hpso
  ihave ⟨%on', #Hrd⟩ := srvPeerServeOk_read s E ρ $$ Hpso
  ihave #Hhkv := srvPeerServeOk_hkv s E ρ $$ Hpso
  ihave ⟨%F, #Hdgs⟩ := srvPeerServeOk_dg s E ρ $$ Hpso
  ihave #Hvs := hVer s E ρ $$ Hpso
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
    iexists v.cluster, membership.rcStatic, v.cid
    isplitr
    · ipureintro; rfl
    iframe Hcid
    iapply (membership.isRaftCluster_static v.cluster).1
    iexact Hrc
  ihave #Hvst : etcdhttp.verStoreOk (GF := GF) s E.γ $$ []
  · iunfold etcdhttp.verStoreOk
    iexists rv.kv
    iframe Hkva Hmvcc
  -- `NewPeerHandler`'s body
  wp_auto
  wp_apply (hRaft hgo s γn id τ pa hown) $$ [] as %hr ⟨%Hrreg, #Hrh⟩
  · iframe #
  (try wp_auto)
  wp_apply (hLease s on' E ρ.rd (mvcc.api.mvccLeases E.γ)) $$ [] as %hl ⟨%Hlreg, #Hlh⟩
  · iframe #
  (try wp_auto)
  wp_apply (hHKV s rv.lg E.γ) $$ [Hlgr] as %hh ⟨Hlgr, %Hhreg, #Hhh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  wp_apply (hDg s rv.lg ρ.rd F) $$ [Hlgr] as %hd ⟨Hlgr, %Hdreg, #Hdh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  -- `newPeerHandler(lg, s, ...)` at the raft network and `Rs_peer`
  ihave #HLreq := etcdhttp.peerLend_req γn τ
  ihave #HLraft := etcdhttp.peerLend_raft γn τ
  ihave #HLlease := etcdhttp.peerLend_lease (peerReqRes γn τ)
  ihave #HLhkv := etcdhttp.peerLend_hkv hMR HT (peerReqRes γn τ) s E ρ.rd $$ Hpool
  ihave #HLdg := etcdhttp.peerLend_dgL HT (peerReqRes γn τ) s E ρ.rd $$ Hpool
  ihave #HLver := etcdhttp.peerLend_verL HT (peerReqRes γn τ) s E ρ.rd $$ Hpool
  ihave #Hmemr := etcdhttp.membersRouteOk_of_spec hMem (raftHttpNet (netRh γn)) pa
    iprop(peerReqRes γn τ ∗ threadTok) lg v.cluster (etcdhttp.peerMembersProtoOk_raft (netRh γn))
    $$ [Hpkg Hzl Hrco]
  · iframe #
  ihave #Hpror := etcdhttp.promoteRouteOk_of_specRaft hPro γn id τ on E ρ pa
    iprop(peerReqRes γn τ ∗ threadTok) lg s v.cluster hdir $$ [Hpkg Hm Hrq Hcl Hzl HLreq]
  · iframe #
  ihave #Hverr := etcdhttp.verRouteOk_of_specRaftLater hVerH γn pa iprop(peerReqRes γn τ ∗ threadTok)
    s rv.lg E.γ $$ [Hvs Hlga Hlgz Hvst HLver]
  · iframe #
  ihave #Hraftr := http.handlerOk_lend (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    (srvServeRes γn τ) hr $$ HLraft Hrh
  ihave #Hleaser := etcdhttp.routeOk_two (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    (levelTok 0) go!"/leases" go!"/leases/internal" hl $$ [HLlease Hlh]
  · iframe HLlease
    isplitr
    · ipureintro; exact Hlreg
    iintro !> %pats
    iapply Hlh $$ %(raftHttpNet (netRh γn)) %pa %pats %(leasehttp.raftProto_leaseProtoOk (netRh γn))
  ihave #Hhkvr := etcdhttp.routeOk_one (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(levelTok 0 ∗ mvcc.api.mvccReaders E.γ 1) hkvPath hh $$ [HLhkv Hhh]
  · iframe HLhkv
    isplitr
    · ipureintro; exact Hhreg
    iintro !> %pats
    iapply Hhh $$ %(raftHttpNet (netRh γn)) %pa %pats %(hkvProtoOk_raft (netRh γn))
  ihave #Hdgr := etcdhttp.routeOk_one (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(▷ srvReadReader s ρ.rd) dgPath hd $$ [HLdg Hdh]
  · iframe HLdg
    isplitr
    · ipureintro; exact Hdreg
    iintro !> %pats
    iapply Hdh $$ %(raftHttpNet (netRh γn)) %pa %pats %(dgProtoOk_raft (netRh γn))
  wp_apply (hNPH hgo (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) lg s v.cluster
    hr hl hh hd (etcdhttp.peerMuxAnsOk_raft (netRh γn)) Hrreg) $$ [] as %h #Hh
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Hlgr Hh

end proof

end etcd_dist

end EtcdGrove
end Perennial

end
