/- Dispatch Compact through the generated handler. The ordinary wire codec
hands the handler ownership of the request, which the proxy can freeze. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDispatchLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._KV_Compact_Handler
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The outgoing calls take the decoded revision and physical flag.
They return the service resource with an encodable response on success
and the gRPC error guarantees on both paths. -/
def compactServiceCalls (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse) : IProp GF :=
  iprop(□ ∀ (m : CompactReqM) (Φ : pbCompactionResponse.M → IProp GF)
      (Ψe : GoString → IProp GF) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
      (q : Loc) (c : CompactReqC),
    S -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ compactReqRoC q c -∗
    ⌜compactReqToM c = m ∧ c.uf = [] ∧ compactReqSize c < grpcMsgMax⌝ -∗
    grpcSpecAt Spec ci m Φ Ψe -∗
    compactCalls p (GoInterface.ok ci) c
      (fun resp err => iprop(S ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ m', pbCompactionResponse.send resp m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem compactHandler (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ compactServiceCalls p S Spec ⊢
      grpcHandlerOwnOkMd (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Compact") S Spec := by
  unfold compactServiceCalls grpcHandlerOwnOkMd
  iintro ⟨#Hpkg, #Hcalls⟩ %m %Φ %Ψe %ci %cd %q !> %Ψ ⟨HS, #Hctx, #Hrc, -, Hown, Hspec⟩ HΨ
  ihave HΨ := srvOut_other4 _ (pbCompactionResponse_notKv (GF := GF)) $$ HΨ
  isimp only [pbCompactionRequestU, compactReqRecvOwnU] at Hown
  icases Hown with ⟨%c, Hown, %hc⟩
  iapply wp_fupd
  have hfreeze := compactReqOwnC_freeze (GF := GF) q c ⊤
  simp only [pbCompactReqC_roC] at hfreeze
  imod hfreeze $$ Hown with #Hr
  ihave Hdo := Hcalls $$ %m %Φ %Ψe %ci %cd %q %c HS Hctx Hrc Hr %hc Hspec
  wp_apply (kvProxy.wp_Compact p (GoInterface.ok ci) q c _) $$ [$Hpkg $Hr $Hdo] as %resp %err H
  imodintro
  iapply HΨ
  iExactEq H; rfl

/-- The generated KV.Compact method without interceptors. -/
theorem compactMethod (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      compactServiceCalls p S Spec ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Compact_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  iintro ⟨#Hpkg, Hcalls⟩
  ihave #Hh := compactHandler p _ Spec $$ [$Hpkg $Hcalls]
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  unfold grpcMethodOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HS, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.CompactionRequest) -∗
      (pbCompactionRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbCompactionRequestU, pbCompactionRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbCompactionRequestU (GF := GF)).recv l m -∗ True) $$ []
  · iintro !> %l -; itrivial
  iapply (etcdserverpb._KV_Compact_Handler.wp_proof pbCompactionRequestU pbCompactionResponse Spec
    ⟨go.GoType.PointerType kvProxy.ty, #p⟩ S [] [] (fun _ => iprop(True))
    m Φ Ψe ci cd dec ui rfl rfl kvProxy_is_KVServer) $$ [HS HSpec Hdec]
  · simp
    iframe; iframe #
    simp only [srvInterceptorsOk]
    isplitr
    · unfold grpcHandlerOwnOkMd
      iintro %x %φ %ψ %i %d %l !> %Φ ⟨⟨Hs, -⟩, Hctx1, Hrc1, Hr, Ho, Hspec⟩ HΦ
      iapply Hh $$ %x %φ %ψ %i %d %l [Hs Hctx1 Hrc1 Hr Ho Hspec]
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
