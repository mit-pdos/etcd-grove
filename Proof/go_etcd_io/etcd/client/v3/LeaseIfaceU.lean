/-
**`LeaseIface.lean`'s laws, proved for the Lease models restated over protobuf's instances** (#81 step S-B,
helper s8k, 2026-12-05): the same statements over the `pb*U` of `LeaseRequestCodec.lean`, `LeaseRespCodec.lean`,
`LeaseLeasesRespCodec.lean`, `etcdserverpb/LeaseKeepAlive{Req,Resp}Codec.lean`. At the switch these proofs
replace `LeaseIface.lean`'s (the `U` suffixes dropped). No proof here unfolds an old model's text: a producer
builds the instance's owned message (its intro law), the request comes back through the instance's `anyC`, a
reader applies the codec file's compatible direction (`*MsgU_msg`, `kaRespRecvU_recv`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.LeaseRespCodec
public import Proof.go_etcd_io.etcd.client.v3.LeaseLeasesRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRespCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbLeaseGrantRequestU_send_intro (inp : Loc) (req : etcdserverpb.LeaseGrantRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseGrantRequestU (GF := GF)).send inp (req.TTL', req.ID') := by
  rw [pbLeaseGrantRequestU_send]
  unfold leaseGrantReqSendU
  simp only [pbLeaseGrantReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨req.TTL', req.ID', []⟩ : LeaseGrantReqC)
  isplitl [Hl Hu]
  · iapply (leaseGrantReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

theorem pbLeaseGrantRequestU_send_own (inp : Loc) (m : w64 × w64) :
    (pbLeaseGrantRequestU (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseGrantRequest, inp ↦ v := by
  rw [pbLeaseGrantRequestU_send]
  unfold leaseGrantReqSendU
  simp only [pbLeaseGrantReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := leaseGrantReqOwnC_any inp c $$ Hc
  iunfold leaseGrantReqAny at H
  iexact H

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseGrantRequestU_wireLen (m : w64 × w64) : (pbLeaseGrantRequestU (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseRevokeRequestU_send_intro (inp : Loc) (req : etcdserverpb.LeaseRevokeRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseRevokeRequestU (GF := GF)).send inp req.ID' := by
  rw [pbLeaseRevokeRequestU_send]
  unfold leaseRevokeReqSendU
  simp only [pbLeaseRevokeReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨req.ID', []⟩ : LeaseRevokeReqC)
  isplitl [Hl Hu]
  · iapply (leaseRevokeReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

theorem pbLeaseRevokeRequestU_send_own (inp : Loc) (m : w64) :
    (pbLeaseRevokeRequestU (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseRevokeRequest, inp ↦ v := by
  rw [pbLeaseRevokeRequestU_send]
  unfold leaseRevokeReqSendU
  simp only [pbLeaseRevokeReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := leaseRevokeReqOwnC_any inp c $$ Hc
  iunfold leaseRevokeReqAny at H
  iexact H

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseRevokeRequestU_wireLen (m : w64) : (pbLeaseRevokeRequestU (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseTimeToLiveRequestU_send_intro (inp : Loc) (req : etcdserverpb.LeaseTimeToLiveRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseTimeToLiveRequestU (GF := GF)).send inp (req.ID', req.Keys') := by
  rw [pbLeaseTimeToLiveRequestU_send]
  unfold leaseTTLReqSendU
  simp only [pbLeaseTTLReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨req.ID', req.Keys', []⟩ : LeaseTTLReqC)
  isplitl [Hl Hu]
  · iapply (leaseTTLReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

theorem pbLeaseTimeToLiveRequestU_send_own (inp : Loc) (m : w64 × Bool) :
    (pbLeaseTimeToLiveRequestU (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseTimeToLiveRequest, inp ↦ v := by
  rw [pbLeaseTimeToLiveRequestU_send]
  unfold leaseTTLReqSendU
  simp only [pbLeaseTTLReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := leaseTTLReqOwnC_any inp c $$ Hc
  iunfold leaseTTLReqAny at H
  iexact H

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseTimeToLiveRequestU_wireLen (m : w64 × Bool) : (pbLeaseTimeToLiveRequestU (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseLeasesRequestU_send_intro (inp : Loc) (req : etcdserverpb.LeaseLeasesRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseLeasesRequestU (GF := GF)).send inp () := by
  rw [pbLeaseLeasesRequestU_send]
  unfold leaseLeasesReqSendU
  simp only [pbLeaseLeasesReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨[]⟩ : LeaseLeasesReqC)
  isplitl [Hl Hu]
  · iapply (leaseLeasesReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; rfl

theorem pbLeaseLeasesRequestU_send_own (inp : Loc) (m : Unit) :
    (pbLeaseLeasesRequestU (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseLeasesRequest, inp ↦ v := by
  rw [pbLeaseLeasesRequestU_send]
  unfold leaseLeasesReqSendU
  simp only [pbLeaseLeasesReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := leaseLeasesReqOwnC_any inp c $$ Hc
  iunfold leaseLeasesReqAny at H
  iexact H

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseLeasesRequestU_wireLen (m : Unit) : (pbLeaseLeasesRequestU (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseGrantResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseGrantResponse) ⊢ (pbLeaseGrantResponseU (GF := GF)).blank l := .rfl

theorem pbLeaseGrantResponseU_recv_view (l : Loc) (m : LeaseGrantRespM) :
    (pbLeaseGrantResponseU (GF := GF)).recv l m ∗ (pbLeaseGrantResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseGrantRespMsg l m := by
  simp only [pbLeaseGrantResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (leaseGrantRespMsgU_msg l m)
  iexact H

theorem pbLeaseRevokeResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseRevokeResponse) ⊢ (pbLeaseRevokeResponseU (GF := GF)).blank l := .rfl

theorem pbLeaseRevokeResponseU_recv_view (l : Loc) (m : LeaseRevokeRespM) :
    (pbLeaseRevokeResponseU (GF := GF)).recv l m ∗ (pbLeaseRevokeResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseRevokeRespMsg l m := by
  simp only [pbLeaseRevokeResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (leaseRevokeRespMsgU_msg l m)
  iexact H

theorem pbLeaseTimeToLiveResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse) ⊢ (pbLeaseTimeToLiveResponseU (GF := GF)).blank l := .rfl

theorem pbLeaseTimeToLiveResponseU_recv_view (l : Loc) (m : LeaseTTLRespM) :
    (pbLeaseTimeToLiveResponseU (GF := GF)).recv l m ∗ (pbLeaseTimeToLiveResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseTTLRespMsg l m := by
  simp only [pbLeaseTimeToLiveResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (leaseTTLRespMsgU_msg l m)
  iexact H

theorem pbLeaseLeasesResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseLeasesResponse) ⊢ (pbLeaseLeasesResponseU (GF := GF)).blank l := .rfl

theorem pbLeaseLeasesResponseU_recv_view (l : Loc) (m : LeaseLeasesRespM) :
    (pbLeaseLeasesResponseU (GF := GF)).recv l m ∗ (pbLeaseLeasesResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseLeasesRespMsg l m := by
  simp only [pbLeaseLeasesResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (leaseLeasesRespMsgU_msg l m)
  iexact H

/-! ## `LeaseKeepAlive` (stream models) -/

theorem pbLeaseKeepAliveRequestU_send_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveRequest) (q : KaReqM)
    (hid : q.id = v.ID') (hu : v.unknownFields' = slice.nil) :
    l ↦ v ⊢ |={⊤}=> (pbLeaseKeepAliveRequestU (GF := GF)).send l q := by
  rw [pbLeaseKeepAliveRequestU_send]
  unfold kaReqSendU
  simp only [pbLeaseKeepAliveReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨v.ID', []⟩ : LeaseKeepAliveReqC)
  isplitl [Hl Hu]
  · iapply (leaseKeepAliveReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨hid.symm, rfl⟩

theorem pbLeaseKeepAliveResponseU_recv_view (l : Loc) (m : w64 × w64) :
    (pbLeaseKeepAliveResponseU (GF := GF)).recv l m ⊢ |={⊤}=> keepAliveRespMsg l m := by
  show kaRespRecvU l m ⊢ _
  iintro H
  imod kaRespRecvU_recv l m $$ H with H
  imodintro
  iexact H

end defs

end EtcdGrove
end Perennial
