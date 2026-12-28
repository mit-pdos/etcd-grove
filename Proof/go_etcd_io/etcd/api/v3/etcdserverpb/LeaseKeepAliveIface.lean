/-
**The interface of the lease keep-alive stream's message models, server side** (#81 switch step S-B for
KeepAlive's server, helper s9d of grpc lead 9, 2026-12-05; design `grpc/s9w/WATCH-SB.md` §2.4): what the
server's handler (`LeaseServer.leaseKeepAlive`) uses of `pbLeaseKeepAliveRequestU` and
`pbLeaseKeepAliveResponse` (`LeaseKeepAliveMsg.lean`; the client side's laws are `client/v3/LeaseIface.lean`'s):

- K1 `pbLeaseKeepAliveRequest_recv_view` (reader): a received request is the struct holding its id;
- K2 `pbLeaseKeepAliveResponse_send_intro` (producer): the handler's reply literal, owned, its header frozen
  (`EtcdPb.hdrRoC`), its unknown fields nil, is the model's message holding its `(ID, TTL)`; the literal is
  consumed, so no proof keeps its runtime cells (`state`, `sizeCache`, `unknownFields`) across `Send`
  (WATCH-SB §6, S2).

Proved here for the old texts (each unfolds the model it is about: the one place that does). Proved again for
the restated `pbLeaseKeepAlive*U` in `LeaseKeepAliveIfaceU.lean`; at the switch those proofs replace these. (#81
S6R, 2026-12-05: K2's proof is now the restated one's, the registered `send` being the frozen `kaRespSend`.)
The handler (`v3rpc/LeaseServer__leaseKeepAlive.lean`) uses these laws (step A', 2026-12-05).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **(K1) Reader**: a received keep-alive request, the struct holding its id. -/
theorem pbLeaseKeepAliveRequest_recv_view (l : Loc) (q : KaReqM) :
    (pbLeaseKeepAliveRequestU (GF := GF)).recv l q ⊢
      |={⊤}=> ∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜q.id = v.ID'⌝ := by
  iintro H; imodintro; iexact H

/-- **(K2) Producer**: the handler's reply literal, owned, its header frozen, its unknown fields nil, is the
model's message holding its `(ID, TTL)` (the literal consumed). -/
theorem pbLeaseKeepAliveResponse_send_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveResponse)
    (hc : EtcdPb.HdrC) (_hu : v.unknownFields' = slice.nil) :
    l ↦ v ∗ EtcdPb.hdrRoC v.Header' hc ⊢
      |={⊤}=> (pbLeaseKeepAliveResponse (GF := GF)).send l (v.ID', v.TTL') := by
  show _ ⊢ |={⊤}=> kaRespSend l (v.ID', v.TTL')
  rw [← kaRespSendU_eq]
  iintro ⟨Hl, Hh⟩
  ihave Hu : v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
  · rw [_hu]; iapply ownSlice_nil
  iapply (kaRespSendU_of_lit l v (some hc) (DFrac.own 1) [] (ufWire_nil _))
  rw [show EtcdPb.optHdr (GF := GF) v.Header' (some hc) = EtcdPb.hdrRoC v.Header' hc from rfl]
  iframe Hl Hu
  iexact Hh

end laws

end EtcdGrove
end Perennial
