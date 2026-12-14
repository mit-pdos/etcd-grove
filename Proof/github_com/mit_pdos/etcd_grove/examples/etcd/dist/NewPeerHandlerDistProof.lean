/- Lean-first (no Rocq counterpart).

**`etcdhttp.NewPeerHandler(lg, s)` on a member machine, proved from its routes** (#85, h37, 2026-12-05;
`notes/newpeerhandler-assembly.md` §5 item 4; linked by `NewPeerHandlerDistLinked.lean` since #90 R2, 2026-12-14): `NewPeerHandler_dist.wp_proofG`, the statement of
the interim axiom `NewPeerHandler_dist.wp_proof` (`NewPeerHandler_dist.spec`), every callee a hypothesis. `NewPeerHandler`'s body (`peer.go:44-46`):
the four handler constructors on the `*EtcdServer` (through the `ServerPeerV2` interface), then
`newPeerHandler(lg, s, ...)` (`etcdhttp.newPeerHandler.spec`) at the raft network's protocol and the mux's common
per-request resource `Rs_peer = peerReqRes γn τ ∗ threadTok`, each route's need lent by `Rs_peer`
(`etcdhttp/PeerLend.lean`) and its protocol premise discharged at `raftProto`.

What separates it from replacing the axiom (the hypotheses beyond the callees' own specs):
* None beyond the statement's premises: since S4 (2026-12-05, #85 7436961410) put `net.http.godebugHttpmuxgo121 ≠
  go!"1"` into it, and #90 R2 (2026-12-12, coordinator-E #84 7648678642) `γn.N = srvNet ρ.raft.raft`, which the lease
  route needs to turn the server's renewal promise (at `ρ.kv`) into the network's (`srvNet_renewP_intro` at the tie
  `isServerReqM_kvTie`); from 2026-12-12 (session 19) to session 20 it was a premise of a local `specG` only. (h39, 2026-12-05: the thread bound, `srvLevels` and `dirHostsDistinct γn.dir` are premises of
  `NewPeerHandler_dist.spec` itself now, coordinator-E #85 7432141209. h40: the `/version` route's
  `etcdhttp.verSrvOk` comes from `srvPeerServeOk_ver`, h36's `i85-pso`, no longer a hypothesis `hVer`.)
* `hLease`: `EtcdServer.LeaseHandler.spec` as on `i85-lease-route/2026-12-05` (its proof rests on
  `leaseHandler.ServeHTTP`'s two `sorry`s).
The downgrade and `/version` routes are lent at their need under a later (`PeerLend.lean`: the run pool's item is not
timeless and a request's contract gives no later credit); since h39 their specs (`DowngradeEnabledHandler.spec`, the
axiom's `versionHandler.specRaft`) are stated at that need.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RaftHandler
public import Proof.net.http.Axioms
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__DowngradeEnabledHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTP
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersRoute
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.MembersDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RenewForward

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

/-- **`NewPeerHandler` on a started member, from its routes** (not linked; see the file header). -/
theorem NewPeerHandler_dist.wp_proofG
    (hMvccP : mvcc.api.persistent.law (GF := GF))
    (hNPH : etcdhttp.newPeerHandler.spec (GF := GF))
    (hRaft : EtcdServer.RaftHandler.spec (GF := GF) (hG := hG))
    (hLease : EtcdServer.LeaseHandler.spec (GF := GF) (hG := hG))
    (hHKV : EtcdServer.HashKVHandler.spec (GF := GF) (hG := hG))
    (hDg : EtcdServer.DowngradeEnabledHandler.spec (GF := GF) (hG := hG))
    (hMem : etcdhttp.peerMembersHandler.ServeHTTP.spec (GF := GF) (hG := hG) etcdhttp.rcClusterOk)
    (hPro : etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft (GF := GF) (hG := hG))
    (hVerH : etcdhttp.versionHandler.specRaft (GF := GF) (hG := hG)) :
    NewPeerHandler_dist.spec (GF := GF) (hG := hG) := by
  intro _ HL lg s γn id τ on E ρ pa hDd hdir hgo hN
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
  ihave #Hvst : etcdhttp.verStoreOk (GF := GF) s E.γ $$ []
  · iunfold etcdhttp.verStoreOk
    iexists rv.kv
    iframe Hkva Hmvcc
  -- (#90 R2) the transport mux's own `404` is never at `/leases` (`lr`: `http.mux_handlerFor` under the peer mux),
  -- nor the peer mux's (`peerMuxAnsOk_raft`, the mux routes `/leases`)
  have hRT := hRaft hgo s γn id τ pa hown true (by intro h; cases h)
    (fun _ => http.mux_handlerFor _)
  simp only [cond_true] at hRT
  -- `NewPeerHandler`'s body
  wp_auto
  wp_apply hRT $$ [] as %hr ⟨%Hrreg, #Hrh⟩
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
  wp_apply (hHKV s rv.lg E.γ) $$ [Hlgr] as %hh ⟨Hlgr, %Hhreg, #Hhh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  wp_apply (hDg s rv.lg ρ.rd F) $$ [Hlgr] as %hd ⟨Hlgr, %Hdreg, #Hdh⟩
  · iframe Hlgr; iframe #
  (try wp_auto)
  -- `newPeerHandler(lg, s, ...)` at the raft network and `Rs_peer`
  ihave #HLreq := etcdhttp.peerLend_req γn τ
  ihave #HLraft := etcdhttp.peerLend_raft γn τ
  ihave #HLlease := etcdhttp.peerLend_leaseL HT (peerReqRes γn τ) s E ρ.rd $$ Hpool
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
  ihave #Hverr := etcdhttp.verRouteOk_of_specRaft hVerH γn pa iprop(peerReqRes γn τ ∗ threadTok)
    s rv.lg E.γ $$ [Hvs Hlga Hlgz Hvst HLver]
  · iframe #
  ihave #Hraftr0 := http.handlerFor_lend (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    (srvServeRes γn τ) [go!"/", go!"/leases"] go!"/" hr $$ HLraft Hrh
  ihave #Hraftr : etcdhttp.raftRouteOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) hr $$ []
  · iunfold etcdhttp.raftRouteOk
    iintro !> %pats
    isplitr
    · iapply (http.handlerFor_mono _ _ _ _ _ _ _ _ (http.muxRoute_root_of_raft pats)) $$ Hraftr0
    · iapply (http.handlerFor_mono _ _ _ _ _ _ _ _ (http.muxRoute_root_of_raftSl pats)) $$ Hraftr0
  -- (#90 R2) the server's renewal promise is the network's (`γn.N = srvNet ρ.raft.raft`, the server's tie)
  ihave #Htie := isServerReqM_kvTie on s E ρ $$ Hrq
  ihave #Hconv : (□ ∀ (i : w64) (τ0 : Rat) (ttl : w64), renewPromiseK ρ.rd.kv i τ0 ttl -∗
      (netRh γn).γn.N.renewP i τ0 ttl) $$ []
  · iintro !> %i %τ0 %ttl #Hp
    rw [show (netRh γn).γn.N = srvNet ρ.raft.raft from hN]
    iapply srvNet_renewP_intro ρ.raft.raft ρ.kv i τ0 ttl $$ Htie Hp
  -- (#90 lease-timing, r2 lease handler) the lease handler's `404` at `POST /leases` carries the network's
  -- not-found evidence (`nfP i`), from the server's `ErrLeaseNotFound` arm through its tie (`srvNet_nfP_intro`), at
  -- the grant witness the request carries (`grantW i`, unwrapped at the KV's names by `srvNet_grantW_elim`);
  -- raft's protocol admits it so (`raftProto_leaseProtoOkNF`). Was the `hnfD` `sorry`'s third site.
  ihave #Hnfc : (□ ∀ i : w64, (⌜ρ.rd.kv.lm = .revocable⌝ -∗ ⌜ρ.rd.kv.au = true⌝ ∨ revokedK ρ.rd.kv i) -∗
      (netRh γn).γn.N.nfP i) $$ []
  · iintro !> %i Hp
    rw [show (netRh γn).γn.N = srvNet ρ.raft.raft from hN]
    iapply srvNet_nfP_intro ρ.raft.raft ρ.kv i $$ Htie Hp
  ihave #Hgwc : (□ ∀ i : w64, (netRh γn).γn.N.grantW i -∗ ⌜ρ.rd.kv.lm = .revocable⌝ -∗ grantSeenK ρ.rd.kv i) $$ []
  · iintro !> %i
    rw [show (netRh γn).γn.N = srvNet ρ.raft.raft from hN]
    iintro Hg -
    iapply srvNet_grantW_elim ρ.raft.raft ρ.kv i $$ Htie Hg
  have hLpo : leasehttp.leaseProtoOkNF (raftProto (netRh γn)) (netRh γn).γn.N.renewP (netRh γn).γn.N.nfP
      (netRh γn).γn.N.grantW := leasehttp.raftProto_leaseProtoOkNF (netRh γn)
  ihave #Hleaser := etcdhttp.routeOk_two (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok)
    iprop(▷ (levelTok 0 ∗ srvReadReader s ρ.rd)) go!"/leases" go!"/leases/internal" hl $$ [HLlease Hlh]
  · iframe HLlease
    isplitr
    · ipureintro; exact Hlreg
    iintro !> %pats
    iapply Hlh $$ %(raftHttpNet (netRh γn)) %pa %pats %((netRh γn).γn.N.renewP) %((netRh γn).γn.N.nfP)
      %((netRh γn).γn.N.grantW) %hLpo Hconv Hnfc Hgwc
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
    hr hl hh hd (etcdhttp.peerMuxAnsOk_raft (netRh γn)) Hrreg Hlreg) $$ [] as %h #Hh
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Hlgr Hh

end proof

end etcd_dist

end EtcdGrove
end Perennial

end
