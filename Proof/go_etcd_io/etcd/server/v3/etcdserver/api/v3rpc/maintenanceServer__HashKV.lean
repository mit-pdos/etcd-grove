/- The Maintenance HashKV handler. Its input contract at the actual
HashByRev call retains the client's success or error continuation. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__HashKV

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

private theorem hashKV_err (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      mvcc.hashErrOk err ⊢ v3rpc.srvErrIs err := by
  iintro ⟨#Hpkg, #He⟩
  ihave #Papply : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #HaInit : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Papply
  icases HaInit with ⟨-, -, ⟨-, -, -, -, #HFut, #HCmp, -⟩⟩
  iapply v3rpc.srvErrIs_of_applyErrIs err hne
  cases err with
  | nil => exact (hne rfl).elim
  | ok ei =>
    iunfold mvcc.hashErrOk at He
    icases He with (%h | #He | #He)
    · exact (hne h).elim
    · iapply errVar_applyErrIs _ _ $$ HCmp
      iexists ei; iframe He; ipureintro; rfl
    · iapply errVar_applyErrIs _ _ $$ HFut
      iexists ei; iframe He; ipureintro; rfl

set_option maxHeartbeats 1000000 in
theorem v3rpc.maintenanceServer.HashKV.wp_proof
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.HashKV.spec (GF := GF) := by
  intro ms s A cid mid ctx r q ty v L P F G
  wp_start as ⟨#Hhs, #Hhdr, #Hq, HR, Ht, HP, Hcall⟩
  iunfold hashKVReqCells at Hq
  iunfold hashKVReqFields at Hq
  iunfold v3rpc.hashKVCallee at Hcall
  (try wp_auto)
  wp_apply Hcall $$ [$HR $Ht $HP] as %kh %cur %err ⟨HR, Ht, #He, Hres⟩
  (try wp_auto)
  cases err with
  | ok ei =>
    wp_auto
    icases Hres with (⟨%hz, -⟩ | ⟨%he, #HG⟩)
    · cases hz
    ihave #Herr := hashKV_err _ he.1 $$ [$Hpkg $He]
    wp_apply (v3rpc.togRPCError_plain hTog) $$ [] as %e ⟨%hne, #Hsafe⟩
    · iframe #
    (try wp_auto)
    iapply HΦ
    iframe Ht HR
    iright; iframe Hsafe HG
    ipureintro; exact ⟨rfl, hne, he.2⟩
  | nil =>
    wp_auto
    icases Hres with (⟨-, HF⟩ | ⟨%he, -⟩)
    · ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$v0»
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
      ipersist Header; ipersist Hash; ipersist CompactRevision; ipersist HashRevision
      ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.HashKVResponse «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
        $$ [state sizeCache unknownFields Hnil] with #Hpb
      · iframe
      (try wp_auto)
      iapply HΦ
      iframe Ht HR
      ileft
      isplitr
      · ipureintro; rfl
      iexists (⟨some ⟨cid, mid, r', ht, hl, []⟩, kh.Hash', kh.CompactRevision', kh.Revision', []⟩ : HashKVRespC)
      isplitl []
      · iunfold hashKVRespRoC
        isplitr
        · ipureintro; exact Hrn
        isplitr
        · iunfold hashKVRespSubs
          iexists «$v0_ptr»
          iframe #
          iExactEq Hhdr; rfl
        iframe Hpb
        ipureintro; exact ufWire_nil _
      iapply HF
    · exact (he.1 rfl).elim

end proof
end EtcdGrove
end Perennial
