/- The generated KV handlers dispatch writes and linearizable reads directly to the proxy.
The same service obligation covers both write response projections. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnDispatchLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._KV_Put_Handler
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._KV_DeleteRange_Handler
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozenView

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
open go_etcd_io.etcd.client.v3 (OpResponse)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Invalidation, gauge update and KV.Do must restore S and provide the
response or error promised by the metadata-indexed service spec. -/
def writeServiceCalls {Req Rep : ProtoMsg GF} (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (op : Req.M → OpFull) (project : OpResponse → Loc) : IProp GF :=
  iprop(□ ∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (q : Loc),
    S -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ Req.recv q m -∗
    grpcSpecAt Spec ci m Φ Ψe -∗
    writeCalls p (GoInterface.ok ci) (op m)
      (fun resp err => iprop(S ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ m', Rep.send (project resp) m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

abbrev putServiceCalls (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) : IProp GF :=
  writeServiceCalls p S Spec id (·.put')

abbrev deleteRangeServiceCalls (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) : IProp GF :=
  writeServiceCalls p S Spec id (·.del')

private theorem writeHandler {Req Rep : ProtoMsg GF} (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (op : Req.M → OpFull) (project : OpResponse → Loc)
    (h : val) (view : Loc → OpFull → IProp GF)
    (read : ∀ q m, Req.recv q m ⊢ view q (op m))
    (wp : ∀ (ctx : GoInterface) (q : Loc) (o : OpFull) (Q : OpResponse → GoInterface → IProp GF),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
         view q o ∗ writeCalls p ctx o Q }}
        (App (App (Val h) (Val #ctx)) (Val #q))
      {{ (resp : OpResponse) (err : GoInterface), RET (PairV #(project resp) #err); Q resp err }}) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      writeServiceCalls p S Spec op project ⊢ grpcHandlerOkMd h S Spec := by
  unfold writeServiceCalls grpcHandlerOkMd
  iintro ⟨#Hpkg, #Hcalls⟩ %m %Φ %Ψe %ci %cd %q !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave Hview := read q m $$ Hr
  ihave Hdo := Hcalls $$ %m %Φ %Ψe %ci %cd %q HS Hctx Hrc Hr Hspec
  iapply (wp (GoInterface.ok ci) q (op m) _) $$ [Hview Hdo]
  · iframe Hpkg Hview Hdo
  inext
  iintro %resp %err Hout
  iapply HΨ
  iexact Hout

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem putHandler (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ putServiceCalls p S Spec ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Put") S Spec := by
  refine writeHandler p S Spec id (·.put') _ putReqAt ?_ (kvProxy.wp_Put p)
  intro q m
  change putReqRecvU (GF := GF) q m ⊢ putReqAt q m
  unfold putReqRecvU
  simp only [pbPutReqC_roC]
  iintro ⟨%c, Hro, %hc⟩
  rw [← hc.1]
  iapply putReqRoC_putReqAt; iexact Hro

theorem deleteRangeHandler (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ deleteRangeServiceCalls p S Spec ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType kvProxy.ty @!! go!"DeleteRange") S Spec := by
  refine writeHandler p S Spec id (·.del') _ deleteReqAt ?_ (kvProxy.wp_DeleteRange p)
  intro q m
  change delRangeReqRecvU (GF := GF) q m ⊢ deleteReqAt q m
  unfold delRangeReqRecvU
  simp only [pbDelRangeReqC_roC]
  iintro ⟨%c, Hro, -, %hc⟩
  rw [← hc.1]
  iapply delRangeReqRoC_deleteReqAt; iexact Hro

-- The generated handler specs differ only in their method and message types.
set_option hygiene false in
local macro "dispatchKV" service:ident handler:ident request:ident req:ident rep:ident : tactic =>
  `(tactic| (
    iintro ⟨#Hpkg, Hcalls⟩
    ihave #Hh := ($service p _ Spec) $$ [Hcalls]
    · iframe Hpkg Hcalls
    ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    unfold grpcMethodOkMd
    iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HS, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
    ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val $request) -∗
        ($req (GF := GF)).blank l) $$ []
    · iintro !> %l Hl; iExactEq Hl; rfl
    ihave #HQr : iprop(□ ∀ l : Loc, ($req (GF := GF)).recv l m -∗ True) $$ []
    · iintro !> %l -; itrivial
    iapply ($handler $req $rep Spec ⟨go.GoType.PointerType kvProxy.ty, #p⟩ S [] []
      (fun _ => iprop(True)) m Φ Ψe ci cd dec ui rfl rfl kvProxy_is_KVServer) $$ [HS HSpec Hdec]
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
    iframe))

theorem putMethod (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ putServiceCalls p S Spec ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Put_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  dispatchKV putHandler etcdserverpb._KV_Put_Handler.wp_proof
    etcdserverpb.PutRequest pbPutRequestU pbPutResponse

theorem deleteRangeMethod (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ deleteRangeServiceCalls p S Spec ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_DeleteRange_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  dispatchKV deleteRangeHandler etcdserverpb._KV_DeleteRange_Handler.wp_proof
    etcdserverpb.DeleteRangeRequest pbDeleteRangeRequestU pbDeleteRangeResponse

/-- The call contract restricts received requests to linearizable reads.
The downstream calls restore the service resource and supply a sendable
response on success or an admissible gRPC error on failure. -/
def rangeServiceCalls (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) : IProp GF :=
  iprop(□ ∀ (m : OpFull) (Φ : pbRangeResponse.M → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (q : Loc),
    S -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ pbRangeRequestU.recv q m -∗
    grpcSpecAt Spec ci m Φ Ψe -∗
    ⌜m.base.serializable = false⌝ ∗
    ∀ c : RangeReqC, ⌜rangeReqToM c = m ∧ opWireLen m < grpcMsgMax⌝ -∗
      rangeCalls p (GoInterface.ok ci) c
        (fun resp err => iprop(S ∗
          (⌜err = GoInterface.nil⌝ -∗ ∃ m', pbRangeResponse.send resp.get' m' ∗ Φ m') ∗
          handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)))

theorem rangeHandler (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗ rangeServiceCalls p S Spec ⊢
      grpcHandlerOkMd (p @!! go.GoType.PointerType kvProxy.ty @!! go!"Range") S Spec := by
  unfold rangeServiceCalls grpcHandlerOkMd
  iintro ⟨#Hpkg, #Hcalls⟩ %m %Φ %Ψe %ci %cd %q !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave ⟨%hlin, Hdo⟩ := Hcalls $$ %m %Φ %Ψe %ci %cd %q HS Hctx Hrc Hr Hspec
  iunfold pbRangeRequestU at Hr
  iunfold rangeReqRecvU at Hr
  icases Hr with ⟨%c, #Hro, %hc⟩
  ispecialize Hdo $$ %c %hc
  have hser : c.serializable = false := by rw [← hc.1] at hlin; exact hlin
  simp only [pbRangeReqC_roC]
  iapply (kvProxy.wp_Range p (GoInterface.ok ci) q c _ hser) $$ [Hdo]
  · iframe Hpkg Hro Hdo
  inext
  iintro %out %err ⟨%resp, %hout, HS, Hsend, Herr, Hok⟩
  iapply HΨ
  iframe HS Herr Hok
  iintro %he
  have ho := (hout.resolve_right (fun h => h.1 he)).2
  subst out
  iapply Hsend $$ %he

theorem rangeMethod (p : Loc) (S : IProp GF)
    (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      rangeServiceCalls p S Spec ⊢
      grpcMethodOkMd (@! etcdserverpb._KV_Range_Handler)
        (interface.mkOk (go.GoType.PointerType kvProxy.ty) #p) [] S Spec := by
  dispatchKV rangeHandler etcdserverpb._KV_Range_Handler.wp_proof
    etcdserverpb.RangeRequest pbRangeRequestU pbRangeResponse

end Perennial.EtcdGrove.grpcproxy
