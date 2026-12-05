/-
**The interface of the Lease service's grpc message models on the client side** (#81 step S-B, helper s8k,
2026-12-05; as `KVIface.lean`): what the generated stubs (`etcdserverpb/leaseClient__Lease{Grant,Revoke,
TimeToLive,Leases}.lean`) and the lessor's keep-alive loops (`lessor__{send,recv}KeepAliveLoop.lean`) use of
`pbLeaseGrantRequest`, `pbLeaseRevokeRequest` (`InvLease.lean`), `pbLeaseTimeToLiveRequest`,
`pbLeaseLeasesRequest` (`InvLeaseRead.lean`), their replies' models, and the keep-alive stream models
(`etcdserverpb/LeaseKeepAliveMsg.lean`): producer laws (`*_send_intro`), return laws (`*_send_own`), blank
laws, reader laws (`*_recv_view`, to `leaseGrantRespMsg`, ..., `keepAliveRespMsg`) and the requests' bound
(`*_wireLen`). Proved again for the restated `pb*U` in `LeaseIfaceU.lean`; at the switch those proofs replace
these.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbLeaseGrantRequest_send_intro (inp : Loc) (req : etcdserverpb.LeaseGrantRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseGrantRequest (GF := GF)).send inp (req.TTL', req.ID') := by
  simp only [pbLeaseGrantRequest]
  iintro Hl
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨rfl, hu⟩

theorem pbLeaseGrantRequest_send_own (inp : Loc) (m : w64 × w64) :
    (pbLeaseGrantRequest (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseGrantRequest, inp ↦ v := by
  simp only [pbLeaseGrantRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseGrantRequest_wireLen (m : w64 × w64) : (pbLeaseGrantRequest (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseRevokeRequest_send_intro (inp : Loc) (req : etcdserverpb.LeaseRevokeRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseRevokeRequest (GF := GF)).send inp req.ID' := by
  simp only [pbLeaseRevokeRequest]
  iintro Hl
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨rfl, hu⟩

theorem pbLeaseRevokeRequest_send_own (inp : Loc) (m : w64) :
    (pbLeaseRevokeRequest (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseRevokeRequest, inp ↦ v := by
  simp only [pbLeaseRevokeRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseRevokeRequest_wireLen (m : w64) : (pbLeaseRevokeRequest (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseTimeToLiveRequest_send_intro (inp : Loc) (req : etcdserverpb.LeaseTimeToLiveRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseTimeToLiveRequest (GF := GF)).send inp (req.ID', req.Keys') := by
  simp only [pbLeaseTimeToLiveRequest]
  iintro Hl
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨rfl, hu⟩

theorem pbLeaseTimeToLiveRequest_send_own (inp : Loc) (m : w64 × Bool) :
    (pbLeaseTimeToLiveRequest (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseTimeToLiveRequest, inp ↦ v := by
  simp only [pbLeaseTimeToLiveRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseTimeToLiveRequest_wireLen (m : w64 × Bool) : (pbLeaseTimeToLiveRequest (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseLeasesRequest_send_intro (inp : Loc) (req : etcdserverpb.LeaseLeasesRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbLeaseLeasesRequest (GF := GF)).send inp () := by
  simp only [pbLeaseLeasesRequest]
  iintro Hl
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact hu

theorem pbLeaseLeasesRequest_send_own (inp : Loc) (m : Unit) :
    (pbLeaseLeasesRequest (GF := GF)).send inp m ⊢ ∃ v : etcdserverpb.LeaseLeasesRequest, inp ↦ v := by
  simp only [pbLeaseLeasesRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-- **The request's bound** (`wireSlack`). -/
theorem pbLeaseLeasesRequest_wireLen (m : Unit) : (pbLeaseLeasesRequest (GF := GF)).wireLen m = wireSlack := rfl

theorem pbLeaseGrantResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseGrantResponse) ⊢ (pbLeaseGrantResponse (GF := GF)).blank l := .rfl

theorem pbLeaseGrantResponse_recv_view (l : Loc) (m : LeaseGrantRespM) :
    (pbLeaseGrantResponse (GF := GF)).recv l m ∗ (pbLeaseGrantResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseGrantRespMsg l m := by
  simp only [pbLeaseGrantResponse]
  iintro ⟨H, -⟩; imodintro; iexact H

theorem pbLeaseRevokeResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseRevokeResponse) ⊢ (pbLeaseRevokeResponse (GF := GF)).blank l := .rfl

theorem pbLeaseRevokeResponse_recv_view (l : Loc) (m : LeaseRevokeRespM) :
    (pbLeaseRevokeResponse (GF := GF)).recv l m ∗ (pbLeaseRevokeResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseRevokeRespMsg l m := by
  simp only [pbLeaseRevokeResponse]
  iintro ⟨H, -⟩; imodintro; iexact H

theorem pbLeaseTimeToLiveResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse) ⊢ (pbLeaseTimeToLiveResponse (GF := GF)).blank l := .rfl

theorem pbLeaseTimeToLiveResponse_recv_view (l : Loc) (m : LeaseTTLRespM) :
    (pbLeaseTimeToLiveResponse (GF := GF)).recv l m ∗ (pbLeaseTimeToLiveResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseTTLRespMsg l m := by
  simp only [pbLeaseTimeToLiveResponse]
  iintro ⟨H, -⟩; imodintro; iexact H

theorem pbLeaseLeasesResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.LeaseLeasesResponse) ⊢ (pbLeaseLeasesResponse (GF := GF)).blank l := .rfl

theorem pbLeaseLeasesResponse_recv_view (l : Loc) (m : LeaseLeasesRespM) :
    (pbLeaseLeasesResponse (GF := GF)).recv l m ∗ (pbLeaseLeasesResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> leaseLeasesRespMsg l m := by
  simp only [pbLeaseLeasesResponse]
  iintro ⟨H, -⟩; imodintro; iexact H

/-! ## `LeaseKeepAlive` (stream models) -/

theorem pbLeaseKeepAliveRequest_send_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveRequest) (q : KaReqM)
    (hid : q.id = v.ID') (hu : v.unknownFields' = slice.nil) :
    l ↦ v ⊢ |={⊤}=> (pbLeaseKeepAliveRequest (GF := GF)).send l q := by
  iintro Hl
  imodintro
  iexists v
  iframe Hl
  ipureintro; exact ⟨hid, hu⟩

theorem pbLeaseKeepAliveResponse_recv_view (l : Loc) (m : w64 × w64) :
    (pbLeaseKeepAliveResponse (GF := GF)).recv l m ⊢ |={⊤}=> keepAliveRespMsg l m := by
  iintro H; imodintro; iexact H

end defs

end EtcdGrove
end Perennial
