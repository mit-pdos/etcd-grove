/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/maintenanceServer__MoveLeader.lean`
(`maintenance.go:307-318`). Lean-first; #101 item 10 (2026-12-21).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__MoveLeader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 1600000 in
theorem v3rpc.maintenanceServer.MoveLeader.wp_proof
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.MoveLeader.spec (GF := GF) := by
  intro ms s A cid mid sid ctx r c P
  wp_start as ⟨#Hrg, #Hlt, #Hsid, #Hhdr, #HNL, #Hq, HR, HP, Hcall⟩
  ihave #Hhdr' := Hhdr
  iunfold v3rpc.hdrIs at Hhdr'
  icases Hhdr' with ⟨%revf, -, -, -, -, -, #Hst⟩
  iunfold v3rpc.raftStatusOk at Hst
  icases Hst with ⟨-, #HLead⟩
  iunfold moveLeaderReqRoC at Hq
  icases Hq with ⟨%Hrn, #Hc, -, -⟩
  iunfold moveLeaderReqCells, moveLeaderReqFields at Hc
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HNL
  icases HNL with ⟨%eNL, #HeNL, #HsNL⟩
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hMID s sid $$ []
  · iframe #
  wp_apply HLead $$ [] as %l1 -
  (try wp_auto)
  wp_if_destruct
  rotate_left
  · -- not the leader: `ErrGRPCNotLeader`
    (try wp_auto)
    iapply HΦ
    iframe HP HR
    iright
    isplitr
    · ipureintro; exact ⟨rfl, fun h => by cases h⟩
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ HsNL
  wp_apply HLead $$ [] as %l2 -
  (try wp_auto)
  iunfold v3rpc.moveLeaderCallee at Hcall
  wp_apply Hcall $$ %l2 %c.targetID [HR HP] as %err ⟨⟨HR, HP⟩, #He⟩
  · iframe
  (try wp_auto)
  icases He with (%Hnil | ⟨%hne, #Ha⟩)
  · subst Hnil
    wp_auto
    ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$v0»
    iStructNamed «$v0»
    -- the header's hidden fields frozen now (its unknown fields nil), for its `hdrRoC` after `fill`
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.ResponseHeader «$v0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpbh
    · iframe
    ihave Hwh : v3rpc.hdrW «$v0_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
    · iunfold v3rpc.hdrW
      isplitr
      · ipureintro; exact Hvn
      iexists _, _, _, _
      iframe
    imod (v3rpc.hdrRev_in ⊤ A.revR «$v0_ptr» _) $$ [Revision HR] with ⟨Hin, Hkeep⟩
    · iframe
    wp_apply (hFill _ s A cid mid «$v0_ptr» _) $$ [Hwh Hin] as ⟨Hfl, %r', Hout⟩
    · iframe; iframe #
    ihave ⟨HR, %dqr, Hrev, -⟩ := v3rpc.hdrRev_out A.revR «$v0_ptr» _ r' $$ [Hkeep Hout]
    · iframe
    -- the header frozen: its filled fields read-only (`hdrRoC_of_frozen`)
    iunfold v3rpc.hdrFilled at Hfl
    icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
    ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Hrev
    ihave #Hhdr2 : EtcdPb.hdrRoC «$v0_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
    · iapply (EtcdPb.hdrRoC_of_frozen «$v0_ptr» _ rfl)
      isplitr
      · ipureintro; exact Hvn
      unfold EtcdPb.hdrFields
      iframe #
    ihave %Hrn2 := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    ipersist Header
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.MoveLeaderResponse «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpb
    · iframe
    (try wp_auto)
    iapply HΦ
    iframe HP HR
    ileft
    isplitr
    · ipureintro; rfl
    iexists (⟨some ⟨cid, mid, r', ht, hl, []⟩, []⟩ : MoveLeaderRespC)
    iunfold moveLeaderRespRoC
    isplitr
    · ipureintro; exact Hrn2
    isplitr
    · iunfold moveLeaderRespSubs
      iexists «$v0_ptr»
      iframe #
      iExactEq Hhdr2; rfl
    iframe Hpb
    ipureintro; exact ufWire_nil _
  · -- the server's error, through `togRPCError`
    rcases err with ei | _
    · ihave #Herr := v3rpc.srvErrIs_of_applyErrIs _ hne $$ Ha
      wp_auto
      wp_apply (v3rpc.togRPCError_plain hTog) $$ [] as %e ⟨%hne', #Hsafe⟩
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe HP HR
      iright; iframe Hsafe
      ipureintro; exact ⟨rfl, hne'⟩
    · exact (hne rfl).elim

end proof
end EtcdGrove
end Perennial
