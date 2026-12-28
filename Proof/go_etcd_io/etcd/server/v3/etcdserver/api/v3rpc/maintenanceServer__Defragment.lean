module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.healthNotifier__defragStarted
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.healthNotifier__defragFinished
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Defragment

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 1600000 in
theorem v3rpc.maintenanceServer.Defragment.wp_proof
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hStart : v3rpc.healthNotifier.defragStarted.spec (GF := GF) (hG := hG))
    (hEnd : v3rpc.healthNotifier.defragFinished.spec (GF := GF) (hG := hG))
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.specStorage (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.Defragment.spec (GF := GF) := by
  intro ms s A cid mid ctx r hn P
  wp_start as ⟨#Hms, #Hhn, #Hhdr, HR, HP, Hcall⟩
  iunfold v3rpc.maintFields at Hms
  icases Hms with ⟨%lg, #Hlg, #Hok, #Hdf, -, #Hnot, -, -, -⟩
  iunfold v3rpc.healthNotifierIs at Hhn
  icases Hhn with ⟨%hc, %hs, %lg', %b, %he, #Hhs, #Hh, #Hl, #HlOk, #Hb⟩
  subst hn
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (hInfo lg _ _)
  · iframe #
  try wp_auto
  wp_apply (hStart hc hs lg' b)
  · iframe #
  try wp_auto
  iunfold v3rpc.defragCallee at Hcall
  wp_apply Hcall $$ [$HR $HP] as %err ⟨⟨HR, HP⟩, #He⟩
  try wp_auto
  cases err with
  | ok ei =>
    wp_auto
    wp_apply (hError _) as %f -
    try wp_auto
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨-, -⟩
    try wp_auto
    wp_apply (hWarn lg _ _)
    · iframe #
    try wp_auto
    isimp only [storageErrOrNil] at He
    wp_apply hTog $$ [] as %e ⟨%hne, #Hsafe⟩
    · iframe #
    try wp_auto
    wp_apply (hEnd hc hs lg')
    · iframe #
    try wp_auto
    iapply HΦ
    iframe HP HR
    iright; iframe Hsafe
    ipureintro; exact ⟨rfl, hne⟩
  | nil =>
    wp_auto
    wp_apply (hInfo lg _ _)
    · iframe #
    try wp_auto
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
    ihave #Hhdr : EtcdPb.hdrRoC «$v0_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
    · iapply (EtcdPb.hdrRoC_of_frozen «$v0_ptr» _ rfl)
      isplitr
      · ipureintro; exact Hvn
      unfold EtcdPb.hdrFields
      iframe #
    ihave %Hrn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    ipersist Header
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.DefragmentResponse «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpb
    · iframe
    (try wp_auto)
    wp_apply (hEnd hc hs lg')
    · iframe #
    try wp_auto
    iapply HΦ
    iframe HP HR
    ileft
    isplitr
    · ipureintro; rfl
    iexists (⟨some ⟨cid, mid, r', ht, hl, []⟩, []⟩ : DefragRespC)
    iunfold defragRespRoC
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iunfold defragRespSubs
      iexists «$v0_ptr»
      iframe #
      iExactEq Hhdr; rfl
    iframe Hpb
    ipureintro; exact ufWire_nil _

end proof
end EtcdGrove
end Perennial
