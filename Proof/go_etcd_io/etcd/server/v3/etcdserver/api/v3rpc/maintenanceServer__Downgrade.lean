/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/maintenanceServer__Downgrade.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Downgrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill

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
theorem v3rpc.maintenanceServer.Downgrade.wp_proof
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.Downgrade.spec (GF := GF) := by
  intro ms s A cid mid ctx r ok P
  wp_start as ⟨#Hd, #Hhdr, HR, HP, Hcall⟩
  wp_auto
  iunfold v3rpc.downgradeCallee at Hcall
  wp_apply Hcall $$ [$HP] as %resp %err ⟨HP, H⟩
  (try wp_auto)
  iunfold srvDgOut at H
  icases H with (⟨%hok, %vs, %hvs, H⟩ | ⟨%he, #Ha⟩)
  · obtain ⟨hn, hok⟩ := hok
    subst hn
    iunfold downgradeRespOwnC, downgradeRespOwnP at H
    icases H with ⟨%sc, %ph, %w, Hl, %Hv, -, %du, HUs⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
    rcases w with ⟨st, ph', ver', us, sc'⟩
    simp only at Hv
    obtain ⟨h1, h2, h3, hu0⟩ := Hv
    subst h1 h2 h3
    iStructNamed Hl
    imod pbMsg_alloc_frac etcdserverpb.DowngradeResponse resp st _ us [] du ⊤
      (by show ufWire (pbSchemaOf etcdserverpb.DowngradeResponse.ty) []
          rw [pbSchemaOf_downgradeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs] with #Hpb
    · iframe
    wp_auto
    ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.ResponseHeader «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpbh
    · iframe
    ihave Hwh : v3rpc.hdrW «$r0_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
    · iunfold v3rpc.hdrW
      isplitr
      · ipureintro; exact Hvn
      iexists _, _, _, _
      iframe
    imod (v3rpc.hdrRev_in ⊤ A.revR «$r0_ptr» _) $$ [Revision HR] with ⟨Hin, Hkeep⟩
    · iframe
    wp_apply (hFill _ s A cid mid «$r0_ptr» _) $$ [Hwh Hin] as ⟨Hfl, %r', Hout⟩
    · iframe; iframe #
    ihave ⟨HR, %dqr, Hrev, -⟩ := v3rpc.hdrRev_out A.revR «$r0_ptr» _ r' $$ [Hkeep Hout]
    · iframe
    -- the header frozen, then the response's visible fields
    iunfold v3rpc.hdrFilled at Hfl
    icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
    ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Hrev
    ihave #Hhdr2 : EtcdPb.hdrRoC «$r0_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
    · iapply (EtcdPb.hdrRoC_of_frozen «$r0_ptr» _ rfl)
      isplitr
      · ipureintro; exact Hvn
      unfold EtcdPb.hdrFields
      iframe #
    ipersist Header
    ipersist Version
    (try wp_auto)
    iapply HΦ
    iframe HP HR
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, hok⟩
    iexists (⟨some ⟨cid, mid, r', ht, hl, []⟩, ver', []⟩ : DowngradeRespC)
    isplitl
    rotate_left
    · ipureintro; exact ⟨hvs, rfl⟩
    iunfold downgradeRespRoC
    isplitr
    · ipureintro; exact Hl0
    isplitr
    · iunfold downgradeRespSubs
      iexists «$r0_ptr»
      iframe #
      iExactEq Hhdr2; rfl
    iframe Hpb
    ipureintro; exact hu0
  · obtain ⟨rfl, hne⟩ := he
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
