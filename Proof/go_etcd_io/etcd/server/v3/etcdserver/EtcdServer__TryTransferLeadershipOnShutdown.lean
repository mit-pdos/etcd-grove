/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__TryTransferLeadershipOnShutdown.lean`:
the two cases with nothing to transfer (a log line, `nil`), no connected voter (`ErrUnhealthy`), else
`MoveLeader` under a `ReqTimeout` child of `s.ctx`. Lean-first; #102 item 6 (2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__TryTransferLeadershipOnShutdown
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MoveLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Lead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__hasMultipleVotingMembers
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.longestConnected
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__VotingMemberIDs
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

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

set_option maxHeartbeats 1600000 in
theorem EtcdServer.TryTransferLeadershipOnShutdown.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hIsL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hIDS : types.ID.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Lead.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hMul : EtcdServer.hasMultipleVotingMembers.spec (GF := GF) (hG := hG))
    (hV : membership.RaftCluster.VotingMemberIDs.spec (GF := GF) (hG := hG))
    (hLC : longestConnected.spec (GF := GF) (hG := hG))
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hML : EtcdServer.MoveLeader.spec (GF := GF) (hG := hG)) :
    EtcdServer.TryTransferLeadershipOnShutdown.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr
  wp_start as ⟨#Hreq, #Hrd, Hlr, Htrr⟩
  ihave ⟨⟨%rv, #Hrf⟩, -⟩ := (isServerReqM_split _ _ _ _).1 $$ Hreq
  iunfold srvReqFieldsAtM at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, #Hmid, #Hlead, #Hcl, #Htrf,
    #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hrc, -⟩
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, -, -, #Hlgf, #Hlgok, -, -, -, -, -, -, -, -, -, -, -, -, -,
    #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctx, -⟩⟩
  ihave #HLI : srvLeadInv (GF := GF) s $$ []
  · iunfold srvAtomicU64 at Hlead; iunfold srvLeadInv; iexact Hlead
  ihave #Pmb : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  -- `ErrUnhealthy` (`etcdserver/errors`' package facts)
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herr
  icases Hei with ⟨-, #Hev, -⟩
  ihave #NUn := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrUnhealthy)
    (m := go!"etcdserver: unhealthy cluster")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #LUn := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NUn
  ihave ⟨%eUn, #HeUn, #HaUn⟩ := errVarLeaf_get _ $$ LUn
  wp_auto
  wp_apply hLg s v.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply hIsL s rv.memberID $$ [] as %bl -
  · iframe #
  cases bl
  · -- not the leader
    (try wp_auto)
    wp_apply hMID s rv.memberID $$ []
    · iframe #
    wp_apply hIDS as %ids1 -
    wp_apply hStr as %f0 -
    (try wp_auto)
    wp_apply hLead s $$ [] as %ld -
    · iframe #
    wp_apply hIDS as %ids2 -
    wp_apply hStr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    (try wp_auto)
    wp_apply hInfo _ _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlr Htrr
    ileft; ipureintro; rfl
  (try wp_auto)
  wp_apply (EtcdServer.hasMultipleVotingMembers.spec_static hMul s rv.cluster) $$ [] as %bm -
  · iframe #
  cases bm
  · -- a single voter
    (try wp_auto)
    wp_apply hMID s rv.memberID $$ []
    · iframe #
    wp_apply hIDS as %ids1 -
    wp_apply hStr as %f0 -
    (try wp_auto)
    wp_apply hLead s $$ [] as %ld -
    · iframe #
    wp_apply hIDS as %ids2 -
    wp_apply hStr as %f1 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    (try wp_auto)
    wp_apply hInfo _ _ _ $$ []
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Hlr Htrr
    ileft; ipureintro; rfl
  (try wp_auto)
  wp_apply (membership.RaftCluster.VotingMemberIDs.spec_static hV rv.cluster) $$ [] as %sl ⟨%ids, Hids⟩
  · iframe #
  (try wp_auto)
  -- the transport's reader slot, at the server's transport field's value
  iunfold srvTrReader at Htrr
  icases Htrr with ⟨%tr', %Rd, #Htrf', #Htri', HRd⟩
  icombine Htrf Htrf' gives %Htreq
  subst Htreq
  wp_apply hLC rv.tr Rd sl ids $$ [HRd Hids] as %tid %ok ⟨HRd, -⟩
  · iframe #; iframe HRd Hids
  ihave Htrr : srvTrReader (GF := GF) s $$ [HRd]
  · iunfold srvTrReader; iexists rv.tr, Rd; iframe HRd; iframe #
  cases ok
  · -- no voter connected
    (try wp_auto)
    iapply HΦ
    iframe Hlr Htrr
    iright
    isplitr
    · ipureintro; exact fun h => by cases h
    iframe HaUn
    ileft; iexact HeUn
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) rv.electionTicks rv.tickMs as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
  · iframe #
  (try wp_auto)
  wp_apply hLead s $$ [] as %ld -
  · iframe #
  (try wp_auto)
  wp_apply hML s E ρ γr cctx _ ld tid $$ [Hlr] as %err ⟨Hlr, Herrs⟩
  · iframe Hreq Hrd Hlr; iunfold mvcc.txnCtx; iright; iexact Hcctx
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  iapply HΦ
  iframe Hlr Htrr
  icases Herrs with (Hnil | ⟨Hne, Ha, He⟩)
  · ileft; iexact Hnil
  iright
  iframe Hne Ha
  iright; iexact He

end proof

end EtcdGrove
end Perennial
