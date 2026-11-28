/-
**The generated unary handlers over etcd's chain with request ids** (etcd#21401, pr-nocrash follow-up 3):
`wp_unaryHandlerOwnMd` (`UnaryHandlerLemmas.lean`) over the chain's contract with request ids
(`srvInterceptorsOkT`, `InvGrpcReqId.lean`): the service method is called on the handler's context the
chain hands it (`grpcHandlerOwnOkMdT`: a handler's context `grpcRunCtxW` with the handler-context
resource `T`), and lends the chain what it reads of the response (`respQr`: a persistent view of the
response, `nil` on an error, so the method's `Rep.send` must be persistent, as etcd's responses' are).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerLemmas
public import Proof.google_golang_org.grpc.InvGrpcReqId

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A service method `h` that writes its request meets the metadata-indexed `Spec` with `S`, on a
handler's context with `T`** (persistent): as `grpcHandlerOwnOkMd`, on a handler's context
(`grpcRunCtxW`, not a run's) with the handler-context resource `T`, and its response `nil` on an
error. -/
def grpcHandlerOwnOkMdT {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗
        grpcSpecAt Spec ci m Φ Ψe }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        ⌜err ≠ GoInterface.nil → resp = null⌝ ∗
        handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }})

instance grpcHandlerOwnOkMdT_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) :
    Persistent (grpcHandlerOwnOkMdT h S Spec T) := by
  unfold grpcHandlerOwnOkMdT; infer_instance

/-- **A service method `h` that does not write its request meets the metadata-indexed `Spec` with `S`,
on a handler's context with `T`** (persistent): `grpcHandlerOwnOkMdT` without the run's ownership of
the decoded request. -/
def grpcHandlerOkMdT {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗
        grpcSpecAt Spec ci m Φ Ψe }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        ⌜err ≠ GoInterface.nil → resp = null⌝ ∗
        handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }})

instance grpcHandlerOkMdT_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) :
    Persistent (grpcHandlerOkMdT h S Spec T) := by
  unfold grpcHandlerOkMdT; infer_instance

/-- A method that does not write its request meets the spec of one that may. -/
theorem grpcHandlerOkMdT_own {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) :
    grpcHandlerOkMdT h S Spec T ⊢ grpcHandlerOwnOkMdT h S Spec T := by
  iintro #Hh
  unfold grpcHandlerOwnOkMdT
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, HT, #Hr, -, HSpec⟩ HΨ
  iunfold grpcHandlerOkMdT at Hh
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS HSpec HT] HΨ
  iframe; iframe #

/-- **A service method `h` that writes its request meets the plain `Spec` with `S`, on a handler's
context with `T`** (persistent): `grpcHandlerOwnOk` over the chain with request ids. -/
def grpcHandlerOwnOkT {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF) (Spec : GrpcSpec Req Rep)
    (T : GoInterfaceOk → IProp GF) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗ Spec m Φ }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        ⌜err ≠ GoInterface.nil → resp = null⌝ ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }})

instance grpcHandlerOwnOkT_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) :
    Persistent (grpcHandlerOwnOkT h S Spec T) := by
  unfold grpcHandlerOwnOkT; infer_instance

/-- **A non-owning method at a plain spec, over the chain with request ids** (`grpcHandlerOwnOkT`'s,
without the request's owned fields). -/
def grpcHandlerOkT {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF) (Spec : GrpcSpec Req Rep)
    (T : GoInterfaceOk → IProp GF) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗ Spec m Φ }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        ⌜err ≠ GoInterface.nil → resp = null⌝ ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err }})

instance grpcHandlerOkT_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) :
    Persistent (grpcHandlerOkT h S Spec T) := by
  unfold grpcHandlerOkT; infer_instance

/-- A plain non-owning method meets its metadata-indexed form. -/
theorem grpcHandlerOkT_md [EtcdGrove.ErrorStringLeaf] {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) :
    grpcHandlerOkT h S Spec T ⊢ grpcHandlerOkMdT h S (GrpcSpec.md Spec) T := by
  iintro #Hh
  unfold grpcHandlerOkMdT
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, Hctx, Hrc, HT, Hr, HSpec⟩ HΨ
  ihave ⟨HSpec, #Hall⟩ := grpcSpecAt_md_elim _ _ _ _ _ $$ HSpec
  iunfold grpcHandlerOkT at Hh
  iapply Hh $$ %m %Φ %ci %cd %r [HS Hctx Hrc HT Hr HSpec]
  · iframe
  inext
  iintro %resp %err ⟨HS, Hok, %Hnull, #Hse⟩
  iapply HΨ
  iframe
  isplitr
  · ipureintro; exact Hnull
  isplitl
  · iapply (handlerErrOut_allSrv _ err) $$ Hall Hse
  · iexact Hse

/-- `grpcHandlerOwnOkT_slot`, for a non-owning method. -/
theorem grpcHandlerOkT_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerOkT h S Spec T ⊢ grpcHandlerOkT h S' Spec T := by
  iintro #Hh
  unfold grpcHandlerOkT
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, HT, #Hr, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %ci %cd %r [HS HSpec HT]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- A plain spec's method meets its metadata-indexed form. -/
theorem grpcHandlerOwnOkT_md [EtcdGrove.ErrorStringLeaf] {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) :
    grpcHandlerOwnOkT h S Spec T ⊢ grpcHandlerOwnOkMdT h S (GrpcSpec.md Spec) T := by
  iintro #Hh
  unfold grpcHandlerOwnOkMdT
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, Hctx, Hrc, HT, Hr, Hown, HSpec⟩ HΨ
  ihave ⟨HSpec, #Hall⟩ := grpcSpecAt_md_elim _ _ _ _ _ $$ HSpec
  iunfold grpcHandlerOwnOkT at Hh
  iapply Hh $$ %m %Φ %ci %cd %r [HS Hctx Hrc HT Hr Hown HSpec]
  · iframe
  inext
  iintro %resp %err ⟨HS, Hok, %Hnull, #Hse⟩
  iapply HΨ
  iframe
  isplitr
  · ipureintro; exact Hnull
  isplitl
  · iapply (handlerErrOut_allSrv _ err) $$ Hall Hse
  · iexact Hse

/-- A method's resource exchanged for one that splits into it and a frame (`grpcHandlerOkMd_slot`). -/
theorem grpcHandlerOkMdT_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerOkMdT h S Spec T ⊢ grpcHandlerOkMdT h S' Spec T := by
  iintro #Hh
  unfold grpcHandlerOkMdT
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, HT, #Hr, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS HSpec HT]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- `grpcHandlerOkMdT_slot`, for an owning method. -/
theorem grpcHandlerOwnOkMdT_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (T : GoInterfaceOk → IProp GF) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerOwnOkMdT h S Spec T ⊢ grpcHandlerOwnOkMdT h S' Spec T := by
  iintro #Hh
  unfold grpcHandlerOwnOkMdT
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, HT, #Hr, Ho, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS HSpec HT Ho]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- `grpcHandlerOkMdT_slot`, for an owning method at a plain spec. -/
theorem grpcHandlerOwnOkT_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpec Req Rep) (T : GoInterfaceOk → IProp GF) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerOwnOkT h S Spec T ⊢ grpcHandlerOwnOkT h S' Spec T := by
  iintro #Hh
  unfold grpcHandlerOwnOkT
  iintro %m %Φ %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, HT, #Hr, Ho, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %ci %cd %r [HS HSpec HT Ho]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- **What the chain reads of a method's response** (`Rep`'s): `nil`, or a `*T` of the method's
response type that is `nil` (an error's) or holds some message (`Rep.send`). -/
def respQr (Rep : ProtoMsg GF) (resp : GoInterface) : IProp GF :=
  iprop(⌜resp = GoInterface.nil⌝ ∨ ∃ l : Loc,
    ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗
    (⌜l = null⌝ ∨ ∃ m' : Rep.M, □ Rep.send l m'))

instance respQr_persistent (Rep : ProtoMsg GF) (resp : GoInterface) :
    Persistent (respQr Rep resp) := by
  unfold respQr; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [grpc_sem : google_golang_org.grpc.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

theorem wp_unaryHandlerOwnMdT (h : GoString) (srvTy reqTy repTy : go.GoType) (meth fullMethod : GoString)
    {elems : List go.InterfaceElem} [go.UnderlyingDirectedEq srvTy (go.InterfaceType elems)]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V reqTy]
    [FuncUnfold h [] (unaryHandlerImpl srvTy reqTy repTy meth fullMethod)]
    {pkg : GoString} [IsPkgInit (IProp GF) pkg] :
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF)
    (T : GoInterfaceOk → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = reqTy → Rep.ty = repTy →
  go.typeSetContains srv.ty srvTy = true →
  (∀ l m', Rep.send l m' ⊢ □ Rep.send l m') →
  {{ isPkgInit (PROP := IProp GF) pkg ∗
      (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.blank l) ∗
      grpcHandlerOwnOkMdT #(methods srv.ty meth srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec T ∗
      srvInterceptorsOkT Q (respQr Rep) T ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType reqTy) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! h) #(GoInterface.ok srv) #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  intro Req Rep Spec srv S ics Rs Q T m Φ' Ψe ci cd dec ui hReq hRep hsrv hsp
  wp_start as ⟨#Hblank, #Hh, #Hics, #HQ, HS, HRs, #Hctx, #Hrc, HT, #Hdec, #Hchain, HSpec⟩
  wp_auto
  ihave Hb := Hblank $$ %«$r0_ptr» «$r0»
  ihave #Hdec' := grpcDecOk_ty dec Req m _ hReq $$ Hdec
  ihave #Hd2 := Hdec' $$ %«$r0_ptr»
  wp_bind (App (Val #dec) _)
  iapply Hd2 $$ Hb
  inext
  iintro %err Herr
  icases Herr with (⟨%Herr, #Hr, Ho⟩ | ⟨#Hnh, #Hse0⟩)
  all_goals try ihave #Hse := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hse0
  · subst Herr
    wp_auto
    wp_if_destruct
    · simp only [hsrv]
      wp_auto
      iunfold grpcHandlerOwnOkMdT at Hh
      wp_bind (App (App (Val _) (Val #(GoInterface.ok ci))) (Val #«$r0_ptr»))
      iapply Hh $$ %m %Φ' %Ψe %ci %cd %«$r0_ptr» [HS HRs HSpec Ho HT]
      · iframe; iframe #
      inext
      iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, -, Herrd, #Hse⟩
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
        wp_bind (App (App (App (App (Val #ui) _) _) _) _)
        iapply wp_true_sep
        iapply Hchain $$ [-] []
        rotate_left
        · itrivial
        iapply (srvChainWP_of_okT (Q := Q) (Qr := respQr Rep) (T := T))
        iframe #
        iframe
        isplitr
        · iunfold respQr; ileft; ipureintro; rfl
        iunfold srvChainKT
        isplit
        · iintro %ci' %cd' HRs #Hctx' #Hrc' HT' #Hmd'
          iunfold srvHandlerCall
          wp_auto
          simp only [hsrv]
          wp_auto
          iunfold grpcHandlerOwnOkMdT at Hh
          ihave HSpec' : grpcSpecAt Spec ci' m Φ' Ψe $$ [HSpec]
          · iunfold grpcSpecAt at HSpec
            iunfold grpcSpecAt
            icases HSpec with ⟨%md, #Hmd, HSpec⟩
            iexists md
            iframe HSpec
            iapply Hmd' $$ Hmd
          wp_bind (App (App (Val _) (Val #(GoInterface.ok ci'))) (Val _))
          iapply Hh $$ %m %Φ' %Ψe %ci' %cd' %_ [HS HRs HSpec' Ho HT']
          · iframe; iframe #
          inext
          iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, %Hnull, Herrd, #Hse⟩
          wp_auto
          ihave ⟨#HQr, Hres⟩ : respQr (GF := GF) Rep
              (interface.mkOk (go.GoType.PointerType repTy) #resp) ∗
            (⌜err' = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ' m') $$ [Hres]
          · by_cases he : err' = GoInterface.nil
            · ihave ⟨%m', Hsd, HΦm⟩ := Hres $$ %he
              ihave #Hsd := hsp resp m' $$ Hsd
              iunfold respQr
              isplitl []
              · iright; iexists resp
                isplitr
                · ipureintro; rw [hRep]
                iright; iexists m'; iexact Hsd
              iintro -
              iexists m'; iframe HΦm; iexact Hsd
            · have hn := Hnull he
              subst hn
              iframe Hres
              iunfold respQr
              iright; iexists null
              isplitr
              · ipureintro; rw [hRep]
              ileft; ipureintro; rfl
          iexists _, _
          isplitr
          · ipureintro; rfl
          iframe Hse
          isplitl [HRs]
          · iexact HRs
          iframe HQr
          iintro ⟨HRs, -⟩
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
          dsimp only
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

/-- **A generated unary handler meets the metadata-indexed handler spec over the chain with request
ids**, for a method that does not write its request (from `wp_unaryHandlerOwnMdT`). -/
theorem wp_unaryHandlerMdT (h : GoString) (srvTy reqTy repTy : go.GoType) (meth fullMethod : GoString)
    {elems : List go.InterfaceElem} [go.UnderlyingDirectedEq srvTy (go.InterfaceType elems)]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V reqTy]
    [FuncUnfold h [] (unaryHandlerImpl srvTy reqTy repTy meth fullMethod)]
    {pkg : GoString} [IsPkgInit (IProp GF) pkg] :
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF)
    (T : GoInterfaceOk → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = reqTy → Rep.ty = repTy →
  go.typeSetContains srv.ty srvTy = true →
  (∀ l m', Rep.send l m' ⊢ □ Rep.send l m') →
  {{ isPkgInit (PROP := IProp GF) pkg ∗
      (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.blank l) ∗
      grpcHandlerOkMdT #(methods srv.ty meth srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec T ∗
      srvInterceptorsOkT Q (respQr Rep) T ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType reqTy) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! h) #(GoInterface.ok srv) #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  intro Req Rep Spec srv S ics Rs Q T m Φ' Ψe ci cd dec ui hReq hRep hsrv hsp
  iintro %Φ ⟨#Pk, #Hb, #Hh, #Hics, #HQ, HS, HRs, #Hctx, #Hrc, HT, #Hdec, #Hch, HSpec⟩ HΦ
  ihave #Hh' := grpcHandlerOkMdT_own _ iprop(S ∗ [∗list] R ∈ Rs, R) Spec T $$ Hh
  iapply (wp_unaryHandlerOwnMdT (V := V) (pkg := pkg) h srvTy reqTy repTy meth fullMethod Req Rep Spec srv S
    ics Rs Q T m Φ' Ψe ci cd dec ui hReq hRep hsrv hsp) $$ [HS HRs HSpec HT] HΦ
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
