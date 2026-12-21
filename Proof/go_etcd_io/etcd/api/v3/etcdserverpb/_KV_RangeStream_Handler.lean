/- Lean-first (no Rocq counterpart).

# `etcdserverpb._KV_RangeStream_Handler`'s proof

As the grpc driver's `_Driver_ServerStream_Handler`: `RecvMsg` on the raw end into a fresh
`RangeRequest`; an error is returned (`io.EOF`'s value, `eof_srvErrOk`, or a status error); a request
`v` (the client's content `Up 0 v`, the receiver's token at `[v]`) goes, with the wrapped end
(`srvStreamIs_of_raw`), to the method's contract (`grpcSsMethodOk`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._KV_RangeStream_Handler

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem etcdserverpb._KV_RangeStream_Handler.wp_proof
    (wp_Recv : grpc.GenericServerStream.Recv.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericServerStream.Send.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericServerStream.Context.spec (GF := GF) (hG := hG)) :
    etcdserverpb._KV_RangeStream_Handler.spec (GF := GF) (hG := hG) := by
  intro Req Rep Up Spec srv S γ Dn ci cd st hReq hRep hsrv
  wp_start as ⟨#Hown, #Hh, HSpec, HS, #Hraw, HRt, HSt, HAux⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hraw' := Hraw
  iunfold srvRawStreamIsW at Hraw'
  icases Hraw' with ⟨%si, %Hst, #HRecv, -⟩
  subst Hst
  wp_auto
  ihave Hm : iprop(Req.own «$r0_ptr») $$ [«$r0»]
  · iapply Hown
    iexact «$r0»
  have hty : msgAny Req.ty «$r0_ptr» =
      interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #«$r0_ptr» := by
    rw [hReq]
  rw [← hty]
  wp_bind (App (Val #(methods si.ty go!"RecvMsg" si.v)) _)
  iapply HRecv $$ %([] : List Req.M) %«$r0_ptr» [HRt Hm]
  · iframe
  iintro !> %err Hres
  icases Hres with (⟨%Herr, %v, Hrv, HUp, HRt⟩ | ⟨#Heof, %Hne, HRt, -, -⟩ |
    ⟨%Hne, #Hse, #Hso, HRt, -, -⟩)
  · subst Herr
    wp_auto
    wp_alloc p as Hp
    wp_auto
    iStructNamed Hp
    ipersist ServerStream
    have hI : IntoValTyped (GF := GF) etcdserverpb.RangeRequest Req.ty := hReq ▸ inferInstance
    have hT : TypeRepr Req.ty etcdserverpb.RangeRequest := hReq ▸ inferInstance
    have hT' : TypeRepr Rep.ty etcdserverpb.RangeStreamResponse := hRep ▸ inferInstance
    have hw := srvStreamIs_of_raw (GF := GF) (Req := Req) (Rep := Rep) etcdserverpb.RangeRequest
      etcdserverpb.RangeStreamResponse wp_Recv wp_Send wp_Context p (GoInterface.ok si) γ Up Dn ci cd
    rw [hReq, hRep] at hw
    ihave #Hst := hw $$ [ServerStream]
    · iframe #
    simp only [hsrv, ↓reduceIte]
    wp_auto
    iunfold grpcSsMethodOk at Hh
    ihave HRt : iprop(srvRecvTok (Req := Req) γ [v]) $$ [HRt]
    · isimp only [List.nil_append] at HRt
      iexact HRt
    wp_bind (App (App (Val #(methods srv.ty go!"RangeStream" srv.v)) _) _)
    iapply Hh $$ %γ %Dn %ci %cd %_ %_ %v %_ HSpec HS Hst Hrv HUp HRt HSt HAux
    inext
    iintro %err #Herr HS
    wp_auto
    iapply HΦ
    iframe HS
    iexact Herr
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe HS
      iapply eof_srvErrOk
      iframe #
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe HS
      iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hso

end proof

end EtcdGrove
end Perennial
