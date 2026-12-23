/- Keep the decoder's ownership of nested requests so the proxy can read
the entire RangeRequest struct when making its shallow cache copy. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDecoderLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

private theorem TxnRequest.PbModelUnmarshal.wp_proofDecSt
    (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (c : TxnReqC)
    (hd : txnReqDecodeC bs = some c) :
    {{ (l ↦ (zero_val etcdserverpb.TxnRequest) : IProp GF) ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelUnmarshal"))
        (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗ ⌜err = GoInterface.nil⌝ ∗ txnReqDecSt l c }} := by
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := txnReqDecSt_zero l $$ Hl
  wp_apply (TxnRequest.wp_PbModelDecode l txnReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb]
    as %ok ⟨Hb, %d, Hst, %hok⟩
  change txnReqDecodeD (uint.nat (W64 10000)) txnReqEmpty bs = some c at hd
  rw [hd] at hok
  obtain ⟨rfl, rfl⟩ := hok
  wp_auto
  iapply HΦ
  iframe Hb Hst
  ipureintro; rfl

variable [google_golang_org.protobuf.proto.Assumptions]

/-- Successful decoding through proto.Unmarshal retains ownership of the
entire decoded tree, including the nested requests used by txnToCache. -/
theorem proto.Unmarshal.wp_proofDecSt
    (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (c : TxnReqC)
    (hd : txnReqDecodeC bs = some c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
        l ↦ (zero_val etcdserverpb.TxnRequest) }}
      (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l)))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗ ⌜err = GoInterface.nil⌝ ∗ txnReqDecSt l c }} := by
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  have hm := modelOf.wp_proofPb (pbTxnReqC (GF := GF)) pbTxnReqC_codecOk_linked.1 l
  simp only [pbTxnReqC_ty] at hm
  wp_apply hm
  wp_apply (TxnRequest.PbModelUnmarshal.wp_proofDecSt l b dq bs c hd) $$ [$Hl $Hb] as %err H
  iapply HΦ
  iexact H

end Perennial.EtcdGrove.grpcproxy
