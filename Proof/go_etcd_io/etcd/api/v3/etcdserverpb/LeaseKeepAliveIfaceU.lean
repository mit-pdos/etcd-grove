/-
**`LeaseKeepAliveIface.lean`'s laws, proved for the keep-alive models restated over protobuf's instances**
(#81 switch step S-B for KeepAlive's server, step D, helper s9d of grpc lead 9, 2026-12-05; design
`grpc/s9w/WATCH-SB.md` §2.4): the same statements over `pbLeaseKeepAliveRequestU`
(`LeaseKeepAliveReqCodec.lean`) and `pbLeaseKeepAliveResponseU` (`LeaseKeepAliveRespCodec.lean`). At the
switch these proofs replace `LeaseKeepAliveIface.lean`'s (the `U` suffixes dropped). No proof here unfolds a
model's text: the reader applies the codec file's compatible direction (`kaReqRecvU_recv`), the producer the
instance's intro and freeze laws (`kaRespSendU_of_lit`).
-/
module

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

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **(K1) Reader** (restated model): a received keep-alive request, the struct holding its id. -/
theorem pbLeaseKeepAliveRequestU_recv_view (l : Loc) (q : KaReqM) :
    (pbLeaseKeepAliveRequestU (GF := GF)).recv l q ⊢
      |={⊤}=> ∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜q.id = v.ID'⌝ := by
  show kaReqRecvU l q ⊢ _
  iintro H
  ihave H := kaReqRecvU_recv l q $$ H
  imodintro
  iexact H

/-- **(K2) Producer** (restated model): the handler's reply literal, owned, its header frozen, its unknown
fields nil, is the model's message holding its `(ID, TTL)` (the literal consumed: owned, then frozen). -/
theorem pbLeaseKeepAliveResponseU_send_intro (l : Loc) (v : etcdserverpb.LeaseKeepAliveResponse)
    (hc : HdrC) (hu : v.unknownFields' = slice.nil) :
    l ↦ v ∗ hdrRoC v.Header' hc ⊢
      |={⊤}=> (pbLeaseKeepAliveResponseU (GF := GF)).send l (v.ID', v.TTL') := by
  rw [pbLeaseKeepAliveResponseU_send]
  iintro ⟨Hl, Hh⟩
  ihave Hu : v.unknownFields' ↦*{DFrac.own 1} ([] : List w8) $$ []
  · rw [hu]; iapply ownSlice_nil
  iapply (kaRespSendU_of_lit l v (some hc) (DFrac.own 1) [] (ufWire_nil _))
  rw [show optHdr (GF := GF) v.Header' (some hc) = hdrRoC v.Header' hc from rfl]
  iframe Hl Hu
  iexact Hh

end laws

end EtcdGrove
end Perennial
