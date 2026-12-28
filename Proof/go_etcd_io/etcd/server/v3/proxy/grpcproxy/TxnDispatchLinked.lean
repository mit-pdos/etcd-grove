/- Dispatch KV.Txn through the generated gRPC handler with no interceptors.
   The proxy method itself supplies the response pointer from KV.Do. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnReceiveLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._KV_Txn_Handler

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The outgoing client and cache calls must return the service resource,
plus either an encodable transaction response or an admissible gRPC error. -/
def txnServiceCalls (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) txnHandlerRequest pbTxnResponse) : IProp GF :=
  iprop(□ ∀ (m : TxnModel) (Φ : pbTxnResponse.M → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (q : Loc),
    S -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ txnHandlerRequest.recv q m -∗
    grpcSpecAt Spec ci m Φ Ψe -∗
    ∀ (c : TxnReqC) (n : Nat),
       ⌜txnReqToM c = m ∧ txnReqUfNil c ∧ txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit ∧
          txnWireLen m < grpcMsgMax ∧ txnReqDepth c = n + 1⌝ -∗
       txnCalls p (GoInterface.ok ci) q n (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps
         (fun resp err => iprop(S ∗
           (⌜err = GoInterface.nil⌝ -∗ ∃ m', pbTxnResponse.send resp.txn' m' ∗ Φ m') ∗
           handlerErrOut Ψe err ∗ srvOutOk (pbTxnResponse (GF := GF)).ty resp.txn' err)))

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

omit [GooseSemantics] in
theorem kvProxy_is_KVServer :
    go.typeSetContains (go.GoType.PointerType kvProxy.ty) etcdserverpb.KVServer.ty = true := by
  go_type_set

theorem txnHandler (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) txnHandlerRequest pbTxnResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ txnServiceCalls p S Spec ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Txn") S Spec := by
  unfold txnServiceCalls grpcHandlerOkMd
  iintro ⟨#Hpkg, #Hcalls⟩ %m %Φ %Ψe %ci %cd %q !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave Hdo := Hcalls $$ %m %Φ %Ψe %ci %cd %q HS Hctx Hrc Hr Hspec
  iapply (kvProxy.wp_Txn_recv p (GoInterface.ok ci) q m _) $$ [Hdo]
  · iframe Hpkg Hr Hdo
  inext
  iintro %out %err ⟨%resp, %hout, HS, Hsend, Herr, Hok⟩
  iapply HΨ
  iframe HS Herr
  isplitl [Hsend]
  · iintro %he
    have ho := (hout.resolve_right (fun h => h.1 he)).2
    subst out
    iapply Hsend $$ %he
  rcases hout with ho | ho
  · obtain ⟨-, rfl⟩ := ho
    iexact Hok
  · obtain ⟨-, rfl⟩ := ho
    iapply srvOutOk_null
    iapply srvOutOk_err $$ Hok

theorem txnMethod (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) txnHandlerRequest pbTxnResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      txnServiceCalls p S Spec ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Txn_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  iintro ⟨#Hpkg, Hcalls⟩
  ihave #Hh := txnHandler p _ Spec $$ [$Hpkg $Hcalls]
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HS, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.TxnRequest) -∗
      (txnHandlerRequest (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [txnHandlerRequest, pbTxnRequestU, pbTxnRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (txnHandlerRequest (GF := GF)).recv l m -∗ True) $$ []
  · iintro !> %l -; itrivial
  iapply (etcdserverpb._KV_Txn_Handler.wp_proof txnHandlerRequest pbTxnResponse Spec
    ⟨go.GoType.PointerType kvProxy.ty, #p⟩ S [] [] (fun _ => iprop(True))
    m Φ Ψe ci cd dec ui rfl rfl kvProxy_is_KVServer) $$ [HS HSpec Hdec]
  · simp
    iframe; iframe #
    simp only [srvInterceptorsOk]
    isplitr
    · unfold grpcHandlerOkMd
      iintro %x %φ %ψ %i %d %l !> %Φ ⟨⟨Hs, -⟩, Hctx1, Hrc1, Hr, Hspec⟩ HΦ
      iapply Hh $$ %x %φ %ψ %i %d %l [Hs Hctx1 Hrc1 Hr Hspec]
      · iframe
      inext
      iintro %ret %err ⟨Hs, Hout⟩
      iapply HΦ
      iframe Hs Hout
    itrivial
  inext
  iintro %resp %err ⟨HS, -, Hres, Hed⟩
  iapply HΨ
  iframe

end Perennial.EtcdGrove.grpcproxy
