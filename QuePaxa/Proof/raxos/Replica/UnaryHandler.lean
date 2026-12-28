/-
The generated unary gRPC handlers of QuePaxa's `Consensus` service (`_Consensus_*_Handler`,
`consensus_grpc.pb.go`): their body is etcd's `unaryHandlerImpl`
(`Proof/go_etcd_io/etcd/api/v3/etcdserverpb/UnaryHandlerLemmas.lean`) but for the method's full name, a
typed constant (`Consensus_*_FullMethodName`, translated as the string value) where etcd's generator
writes an untyped literal (translated with a `Convert`): `unaryHandlerImplC`, and the same proof
(`wp_unaryHandlerOwnMdC`, `wp_unaryHandlerOwnMd`'s script unchanged).
-/
module

public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

/-- **A generated unary handler's body** (`func _S_M_Handler(srv any, ctx context.Context,
dec func(any) error, interceptor grpc.UnaryServerInterceptor) (any, error)`, as Goose translates
it): decode a new `*Req` (`reqTy`) with `dec`; with no interceptor, call `srv.(S).M(ctx, in)`
(`srvTy`, `meth`); otherwise call the interceptor with an `info` naming `fullMethod` and a
closure making that call. The response is returned as `any` (from `*Rep`, `repTy`). -/
def unaryHandlerImplC [GooseExts] [GoGlobalContext] (srvTy reqTy repTy : go.GoType)
    (meth fullMethod : GoString) : val :=
    (LamV "srv"
    (Lam "ctx"
    (Lam "dec"
    (Lam "interceptor"
    (Let "$res0" (App (Val (GoInstruction (GoAlloc (go.GoType.InterfaceType [])))) (App (Val (GoInstruction (GoZeroVal (go.GoType.InterfaceType [])))) (Val #())))
    (Let "$res1" (App (Val (GoInstruction (GoAlloc go.error))) (App (Val (GoInstruction (GoZeroVal go.error))) (Val #())))
    (Seq (App (Val exceptionDo)
    (Let "interceptor" (App (Val (GoInstruction (GoAlloc _root_.Perennial.google_golang_org.grpc.UnaryServerInterceptor.ty))) (Var "interceptor"))
    (Let "dec" (App (Val (GoInstruction (GoAlloc (go.GoType.FunctionType (go.signature.Signature [(go.GoType.InterfaceType [])] false [go.error]))))) (Var "dec"))
    (Let "ctx" (App (Val (GoInstruction (GoAlloc _root_.Perennial.context.Context.ty))) (Var "ctx"))
    (Let "srv" (App (Val (GoInstruction (GoAlloc (go.GoType.InterfaceType [])))) (Var "srv"))
    (Let "$r0" (App (Val (GoInstruction (GoAlloc reqTy))) (App (Val (GoInstruction (GoZeroVal reqTy))) (Val #())))
    (Let "in" (App (Val (GoInstruction (GoAlloc (go.GoType.PointerType reqTy)))) (App (Val (GoInstruction (GoZeroVal (go.GoType.PointerType reqTy)))) (Val #())))
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (Let "$r0" (App (Val (GoInstruction (GoAlloc _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty))) (Let "$v0" (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "srv"))
    (Let "$v1" (Val #fullMethod)
    (App (Val (GoInstruction (CompositeLiteral _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty))) (LiteralValue [(KeyedElement (some (KeyField go!"Server")) (ElementExpression (go.GoType.InterfaceType []) (Var "$v0"))), (KeyedElement (some (KeyField go!"FullMethod")) (ElementExpression go.string (Var "$v1")))])))))
    (Let "info" (App (Val (GoInstruction (GoAlloc (go.GoType.PointerType _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty)))) (App (Val (GoInstruction (GoZeroVal (go.GoType.PointerType _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty)))) (Val #())))
    (App (App (Val exceptionSeq) (Lam BAnon
    (Let "$r0" (Lam "ctx"
    (Lam "req"
    (Let "$res0" (App (Val (GoInstruction (GoAlloc (go.GoType.InterfaceType [])))) (App (Val (GoInstruction (GoZeroVal (go.GoType.InterfaceType [])))) (Val #())))
    (Let "$res1" (App (Val (GoInstruction (GoAlloc go.error))) (App (Val (GoInstruction (GoZeroVal go.error))) (Val #())))
    (Seq (App (Val exceptionDo)
    (Let "req" (App (Val (GoInstruction (GoAlloc (go.GoType.InterfaceType [])))) (Var "req"))
    (Let "ctx" (App (Val (GoInstruction (GoAlloc _root_.Perennial.context.Context.ty))) (Var "ctx"))
    (Let "__p" (Let "$a0" (App (Val (GoInstruction (GoLoad _root_.Perennial.context.Context.ty))) (Var "ctx"))
    (Let "$a1" (App (Val (GoInstruction (TypeAssert (go.GoType.PointerType reqTy)))) (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "req")))
    (App (App (App (Val (GoInstruction (MethodResolve srvTy meth))) (App (Val (GoInstruction (TypeAssert srvTy))) (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "srv")))) (Var "$a0")) (Var "$a1"))))
    (Let "$ret0" (Fst (Var "__p"))
    (Let "$ret1" (Snd (Var "__p"))
    (Let "$r0" (App (Val (GoInstruction (Convert (go.GoType.PointerType repTy) (go.GoType.InterfaceType [])))) (Var "$ret0"))
    (Let "$r1" (Var "$ret1")
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (Val doReturn)
    (Val #()))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "$res1") (Var "$r1")))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.InterfaceType [])))) (Pair (Var "$res0") (Var "$r0")))))))))))))
    (Pair (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "$res0")) (App (Val (GoInstruction (GoLoad go.error))) (Var "$res1"))))))))
    (Let "handler" (App (Val (GoInstruction (GoAlloc (go.GoType.FunctionType (go.signature.Signature [_root_.Perennial.context.Context.ty, (go.GoType.InterfaceType [])] false [(go.GoType.InterfaceType []), go.error]))))) (App (Val (GoInstruction (GoZeroVal (go.GoType.FunctionType (go.signature.Signature [_root_.Perennial.context.Context.ty, (go.GoType.InterfaceType [])] false [(go.GoType.InterfaceType []), go.error]))))) (Val #())))
    (App (App (Val exceptionSeq) (Lam BAnon
    (Let "__p" (Let "$a0" (App (Val (GoInstruction (GoLoad _root_.Perennial.context.Context.ty))) (Var "ctx"))
    (Let "$a1" (App (Val (GoInstruction (Convert (go.GoType.PointerType reqTy) go.any))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType reqTy)))) (Var "in")))
    (Let "$a2" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty)))) (Var "info"))
    (Let "$a3" (App (Val (GoInstruction (GoLoad (go.GoType.FunctionType (go.signature.Signature [_root_.Perennial.context.Context.ty, (go.GoType.InterfaceType [])] false [(go.GoType.InterfaceType []), go.error]))))) (Var "handler"))
    (App (App (App (App (App (Val (GoInstruction (GoLoad _root_.Perennial.google_golang_org.grpc.UnaryServerInterceptor.ty))) (Var "interceptor")) (Var "$a0")) (Var "$a1")) (Var "$a2")) (Var "$a3"))))))
    (Let "$ret0" (Fst (Var "__p"))
    (Let "$ret1" (Snd (Var "__p"))
    (Let "$r0" (Var "$ret0")
    (Let "$r1" (Var "$ret1")
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (Val doReturn)
    (Val #()))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "$res1") (Var "$r1")))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.InterfaceType [])))) (Pair (Var "$res0") (Var "$r0"))))))))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.FunctionType (go.signature.Signature [_root_.Perennial.context.Context.ty, (go.GoType.InterfaceType [])] false [(go.GoType.InterfaceType []), go.error]))))) (Pair (Var "handler") (Var "$r0")))))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.PointerType _root_.Perennial.google_golang_org.grpc.UnaryServerInfo.ty)))) (Pair (Var "info") (Var "$r0")))))))))
    (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoEquals _root_.Perennial.google_golang_org.grpc.UnaryServerInterceptor.ty))) (Pair (App (Val (GoInstruction (GoLoad _root_.Perennial.google_golang_org.grpc.UnaryServerInterceptor.ty))) (Var "interceptor")) (App (Val (GoInstruction (Convert go.untypedNil _root_.Perennial.google_golang_org.grpc.UnaryServerInterceptor.ty))) (Val UntypedNil)))))
    (Let "__p" (Let "$a0" (App (Val (GoInstruction (GoLoad _root_.Perennial.context.Context.ty))) (Var "ctx"))
    (Let "$a1" (App (Val (GoInstruction (GoLoad (go.GoType.PointerType reqTy)))) (Var "in"))
    (App (App (App (Val (GoInstruction (MethodResolve srvTy meth))) (App (Val (GoInstruction (TypeAssert srvTy))) (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "srv")))) (Var "$a0")) (Var "$a1"))))
    (Let "$ret0" (Fst (Var "__p"))
    (Let "$ret1" (Snd (Var "__p"))
    (Let "$r0" (App (Val (GoInstruction (Convert (go.GoType.PointerType repTy) (go.GoType.InterfaceType [])))) (Var "$ret0"))
    (Let "$r1" (Var "$ret1")
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (Val doReturn)
    (Val #()))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "$res1") (Var "$r1")))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.InterfaceType [])))) (Pair (Var "$res0") (Var "$r0"))))))))))
    (App (Val doExecute)
    (Val #()))))))
    (Let "$r0" (Let "$a0" (App (Val (GoInstruction (Convert (go.GoType.PointerType reqTy) (go.GoType.InterfaceType [])))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType reqTy)))) (Var "in")))
    (App (App (Val (GoInstruction (GoLoad (go.GoType.FunctionType (go.signature.Signature [(go.GoType.InterfaceType [])] false [go.error]))))) (Var "dec")) (Var "$a0")))
    (Let "err" (App (Val (GoInstruction (GoAlloc go.error))) (App (Val (GoInstruction (GoZeroVal go.error))) (Val #())))
    (App (App (Val exceptionSeq) (Lam BAnon
    (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (App (Val (GoInstruction (GoOp GoEquals go.error))) (Pair (App (Val (GoInstruction (GoLoad go.error))) (Var "err")) (App (Val (GoInstruction (Convert go.untypedNil go.error))) (Val UntypedNil))))))
    (Let "$r0" (App (Val (GoInstruction (Convert go.untypedNil (go.GoType.InterfaceType [])))) (Val UntypedNil))
    (Let "$r1" (App (Val (GoInstruction (GoLoad go.error))) (Var "err"))
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (App (Val exceptionSeq) (Lam BAnon
    (App (Val doReturn)
    (Val #()))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "$res1") (Var "$r1")))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.InterfaceType [])))) (Pair (Var "$res0") (Var "$r0")))))))
    (App (Val doExecute)
    (Val #())))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore go.error))) (Pair (Var "err") (Var "$r0"))))))))))
    (App (Val doExecute)
    (App (Val (GoInstruction (GoStore (go.GoType.PointerType reqTy)))) (Pair (Var "in") (Var "$r0"))))))))))))
    (Pair (App (Val (GoInstruction (GoLoad (go.GoType.InterfaceType [])))) (Var "$res0")) (App (Val (GoInstruction (GoLoad go.error))) (Var "$res1"))))))))))



section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [grpc_sem : google_golang_org.grpc.Assumptions]


/-- **A generated unary handler `h` (body `unaryHandlerImpl srvTy reqTy repTy meth fullMethod`)
meets the metadata-indexed handler spec (`grpcHandlerOwnOkMd`; the auth plan's E3zb), for a method that may write its request** (`grpcHandlerOwnOk`; the auth
plan's E3za) (the statement of `_KV_Put_Handler.spec`, at any method): for a service
value whose type implements `srvTy` and whose method `meth` meets `Spec` with `S` and the interceptors' resources `Rs` (which the chain lends the call, per-type stage B3), it decodes a
new `*Req` (`V`, Go type `reqTy`; a zero one is the request's blank) and runs `srv.meth`, directly
or through the chain `ics` of transparent interceptors (with `info` naming its `FullMethod`); the
resources come back, and on success the response is at some `m'` with `Φ m'`.

The proof: `dec` gives the decoded request or an error (returned). With no interceptor
(`ui = nil`, so `ics = []`), the call of `srv.meth` is the result. Otherwise the chain
(`grpcSrvChain`) runs over the generated closure (`srvChainWP_of_ok`): it calls `srv.meth` and
returns its result, or the chain returns an error without calling it. The method name is valid UTF-8
(`hfm`, by `decide` at each handler: the interceptors' `srvInfoUtf8`, 2026-12-10). -/
theorem wp_unaryHandlerOwnMdC (h : GoString) (srvTy reqTy repTy : go.GoType) (meth fullMethod : GoString)
    {elems : List go.InterfaceElem} [go.UnderlyingDirectedEq srvTy (go.InterfaceType elems)]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V reqTy]
    [FuncUnfold h [] (unaryHandlerImplC srvTy reqTy repTy meth fullMethod)]
    {pkg : GoString} [IsPkgInit (IProp GF) pkg]
    (hfm : utf8Valid fullMethod) :
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = reqTy → Rep.ty = repTy →
  go.typeSetContains srv.ty srvTy = true →
  {{ isPkgInit (PROP := IProp GF) pkg ∗
      (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.blank l) ∗
      grpcHandlerOwnOkMd #(methods srv.ty meth srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ srvInterceptorsOk Q ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType reqTy) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! h) #(GoInterface.ok srv) #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  intro Req Rep Spec srv S ics Rs Q m Φ' Ψe ci cd dec ui hReq hRep hsrv
  wp_start as ⟨#Hblank, #Hh, #Hics, #HQ, HS, HRs, #Hctx, #Hrc, Hdec, #Hchain, HSpec⟩
  wp_auto
  ihave Hb := Hblank $$ %«$r0_ptr» «$r0»
  ihave Hdec' := grpcDecOk_ty dec Req m _ hReq $$ Hdec
  ihave Hd2 := Hdec' $$ %«$r0_ptr»
  wp_bind (App (Val #dec) _)
  iapply Hd2 $$ Hb
  inext
  iintro %err Herr
  icases Herr with (⟨%Herr, #Hr, Ho⟩ | ⟨-, #Hnh, #Hse0, -⟩)
  all_goals try ihave #Hse := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hse0
  · subst Herr
    wp_auto
    wp_if_destruct
    · simp only [hsrv]
      wp_auto
      iunfold grpcHandlerOwnOkMd at Hh
      wp_bind (App (App (Val _) (Val #(GoInterface.ok ci))) (Val #«$r0_ptr»))
      iapply Hh $$ %m %Φ' %Ψe %ci %cd %«$r0_ptr» [HS HRs HSpec Ho]
      · iframe; iframe #
      inext
      iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, Herrd, #Hso⟩
      ihave #Hse := srvOutOk_err _ _ _ $$ Hso
      wp_auto
      iapply HΦ
      iframe
      iframe Hse
      iintro %Hnil
      ihave ⟨%m', Hm', HΦ'⟩ := Hres $$ %Hnil
      iexists resp, m'
      iframe
      ipureintro; rw [hRep]
    · cases ics with
      | nil =>
        iunfold grpcSrvChainAll at Hchain
        ihave Hchain := Hchain $$ %iprop(True)
        iunfold grpcSrvChain at Hchain
        icases Hchain with %Hc
        exact absurd Hc Hif
      | cons ic ics' =>
        iunfold grpcSrvChainAll at Hchain
        ihave #Hchain := Hchain $$ %iprop(True)
        iunfold grpcSrvChain at Hchain
        icases Hchain with ⟨-, #Hchain⟩
        iStructNamed «$r0»
        ipersist FullMethod
        ipersist srv
        ihave #HQr := HQ $$ Hr
        ihave #Hinfo : srvInfoIs (GF := GF) «$r0_ptr» $$ []
        · iunfold srvInfoIs
          iexists _
          iexact FullMethod
        ihave #Hu : srvInfoUtf8 (GF := GF) «$r0_ptr» $$ []
        · iunfold srvInfoUtf8
          iexists _
          iframe FullMethod
          ipureintro; exact hfm
        wp_bind (App (App (App (App (Val #ui) _) _) _) _)
        iapply wp_true_sep
        iapply Hchain $$ [-] []
        rotate_left
        · itrivial
        iapply srvChainWP_of_ok (Rs := Rs)
        iframe #
        iframe
        isplit
        · iintro HRs
          iunfold srvHandlerCall
          wp_auto
          simp only [hsrv]
          wp_auto
          iunfold grpcHandlerOwnOkMd at Hh
          wp_bind (App (App (Val _) (Val #(GoInterface.ok ci))) (Val _))
          iapply Hh $$ %m %Φ' %Ψe %ci %cd %_ [HS HRs HSpec Ho]
          · iframe; iframe #
          inext
          iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, Herrd, #Hso⟩
          ihave #Hse := srvOutOk_err _ _ _ $$ Hso
          ihave #Hlr := srvOutOk_resp _ _ _ $$ Hso
          wp_auto
          iexists _, _
          isplitr
          · ipureintro; rfl
          iframe Hse
          isplitr
          · rw [hRep]; iexact Hlr
          isplitl [HRs]
          · iexact HRs
          iintro HRs
          wp_auto
          iapply HΦ
          iframe
          iframe Hse
          iintro %Hnil
          ihave ⟨%m', Hm', HΦ'⟩ := Hres $$ %Hnil
          iexists resp, m'
          iframe
          ipureintro; rw [hRep]
        · iintro HRs %err' #Hnh' #Hse
          ihave %Hne' := go_etcd_io.etcd.cache.v3.notDescIn_ne _ _ $$ Hnh'
          wp_auto
          iapply HΦ
          iframe
          iframe Hse
          isplitl
          · iintro %Hc
            exact absurd Hc Hne'
          · iapply handlerErrOut_not $$ Hnh'
  · ihave %Hne := go_etcd_io.etcd.cache.v3.notDescIn_ne _ _ $$ Hnh
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe
      iframe Hse
      isplitl
      · iintro %Hc
        cases Hc
      · iapply handlerErrOut_not $$ Hnh

end proof

end EtcdGrove
end Perennial
