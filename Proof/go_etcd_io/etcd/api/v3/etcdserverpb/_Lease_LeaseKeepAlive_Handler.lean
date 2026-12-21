/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/_Lease_LeaseKeepAlive_Handler.lean` (#90 E2, as
`_Watch_Watch_Handler`'s). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseKeepAlive_Handler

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

theorem etcdserverpb._Lease_LeaseKeepAlive_Handler.wp_proof
    (wp_Recv : grpc.GenericServerStream.Recv.spec (GF := GF) (hG := hG))
    (wp_Send : grpc.GenericServerStream.Send.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.GenericServerStream.Context.spec (GF := GF) (hG := hG)) :
    etcdserverpb._Lease_LeaseKeepAlive_Handler.spec (GF := GF) (hG := hG) := by
  intro Req Rep Up Spec srv S γ Dn ci cd st hReq hRep hsrv
  wp_start as ⟨#Hown, #Hh, HSpec, HS, #Hraw, HRt, HSt, HAux⟩
  wp_auto
  wp_alloc p as Hp
  wp_auto
  iStructNamed Hp
  ipersist ServerStream
  have hI : IntoValTyped (GF := GF) etcdserverpb.LeaseKeepAliveRequest Req.ty := hReq ▸ inferInstance
  have hT : TypeRepr Req.ty etcdserverpb.LeaseKeepAliveRequest := hReq ▸ inferInstance
  have hT' : TypeRepr Rep.ty etcdserverpb.LeaseKeepAliveResponse := hRep ▸ inferInstance
  have hw := srvStreamIs_of_raw (GF := GF) (Req := Req) (Rep := Rep) etcdserverpb.LeaseKeepAliveRequest
    etcdserverpb.LeaseKeepAliveResponse wp_Recv wp_Send wp_Context p st γ Up Dn ci cd
  rw [hReq, hRep] at hw
  ihave #Hst := hw $$ [ServerStream]
  · iframe #
  simp only [hsrv, ↓reduceIte]
  wp_auto
  iunfold grpcStreamHandlerOk at Hh
  wp_bind (App (Val #(methods srv.ty go!"LeaseKeepAlive" srv.v)) _)
  iapply Hh $$ %γ %Dn %ci %cd %_ %_ HSpec HS Hst HRt HSt HAux
  inext
  iintro %err #Herr HS
  wp_auto
  iapply HΦ
  iframe HS
  iexact Herr

end proof

end EtcdGrove
end Perennial
