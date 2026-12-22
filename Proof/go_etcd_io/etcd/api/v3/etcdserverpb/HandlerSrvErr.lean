/-
**A handler or an interceptor that says nothing of the response** (2026-12-22): since `v3rpc.logUnaryRequestStats` is
proved, a unary handler's contract also says what of its response an interceptor may read (`srvOutOk resp err` =
`srvErrOk err ∗ srvRespShow resp`, `InvGrpcBase.lean`), and so an interceptor may use it. The contracts before said only
`srvErrOk err`; here each is shown to give the present one:

* a **handler's** (`grpcHandler*_of_srvErr`), when its response is not one of the KV service's four (`kvRespTy`):
  no interceptor reads another type, so such a handler (maintenance, lease, auth, compaction) owes nothing more;
* an **interceptor's** (`srvInterceptor*_of_srvErr`), at any type: one that does not use the response meets the
  present contract, which gives it more.

Nothing here covers a handler of the KV service: `Range`, `Put`, `DeleteRange` and `Txn` owe that the response is nil or frozen,
on an error too.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerNR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## Handlers -/

theorem grpcHandlerOk_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ Spec m Φ }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          go_etcd_io.etcd.cache.v3.srvErrOk err }}) ⊢
      grpcHandlerOk h S Spec := by
  unfold grpcHandlerOk
  iintro #H %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, #Hse⟩
  iapply HΨ
  iframe HS Hok
  iapply (srvOutOk_other _ resp err hT) $$ Hse

theorem grpcHandlerOkMd_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ 
          grpcSpecAt Spec ci m Φ Ψe }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}) ⊢
      grpcHandlerOkMd h S Spec := by
  unfold grpcHandlerOkMd
  iintro #H %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, He, #Hse⟩
  iapply HΨ
  iframe HS Hok He
  iapply (srvOutOk_other _ resp err hT) $$ Hse

theorem grpcHandlerOwnOk_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpec Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗ Spec m Φ }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          go_etcd_io.etcd.cache.v3.srvErrOk err }}) ⊢
      grpcHandlerOwnOk h S Spec := by
  unfold grpcHandlerOwnOk
  iintro #H %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, #Hse⟩
  iapply HΨ
  iframe HS Hok
  iapply (srvOutOk_other _ resp err hT) $$ Hse

theorem grpcHandlerOwnOkMd_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗ 
          grpcSpecAt Spec ci m Φ Ψe }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}) ⊢
      grpcHandlerOwnOkMd h S Spec := by
  unfold grpcHandlerOwnOkMd
  iintro #H %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, He, #Hse⟩
  iapply HΨ
  iframe HS Hok He
  iapply (srvOutOk_other _ resp err hT) $$ Hse

theorem grpcHandlerNRMd_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ 
          grpcSpecAt Spec ci m Φ Ψe }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ errNR err }}) ⊢
      grpcHandlerNRMd h S Spec := by
  unfold grpcHandlerNRMd
  iintro #H %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, He, #Hse, Hn⟩
  iapply HΨ
  iframe HS Hok He Hn
  iapply (srvOutOk_other _ resp err hT) $$ Hse

theorem grpcHandlerOwnNRMd_of_srvErr {Req Rep : ProtoMsg GF} (hT : ¬ kvRespTy Rep.ty) (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) :
    iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
        (cd : context.ContextDesc (IProp GF)) (r : Loc),
      {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗ 
          grpcSpecAt Spec ci m Φ Ψe }}
        (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
          handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ errNR err }}) ⊢
      grpcHandlerOwnNRMd h S Spec := by
  unfold grpcHandlerOwnNRMd
  iintro #H %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  iapply H $$ Hpre
  inext
  iintro %resp %err ⟨HS, Hok, He, #Hse, Hn⟩
  iapply HΨ
  iframe HS Hok He Hn
  iapply (srvOutOk_other _ resp err hT) $$ Hse

/-! ## Interceptors -/

theorem srvInterceptorOk_of_srvErr (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (req : GoInterface)
        (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
      R -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ srvInfoIs info -∗ srvInfoUtf8 info -∗ □ Q req -∗
      ((R -∗ WP (srvHandlerCall h #(GoInterface.ok ci) #req)
          {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R ∗ (R -∗ Ψ v) }}) ∧
        (R -∗ ∀ err : GoInterface,
          notHandlerErr err -∗ go_etcd_io.etcd.cache.v3.srvErrOk err -∗
          Ψ (PairV #GoInterface.nil #err))) -∗
      WP (srvInterceptorCall ic #(GoInterface.ok ci) #req #info h) {{ Ψ }}) ⊢
      srvInterceptorOk (GF := GF) ic R Q := by
  unfold srvInterceptorOk
  iintro #H !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #Hu #HQ Hk
  iapply H $$ HR Hctx Hrc Hinfo Hu HQ
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro HR
    ispecialize Hk $$ HR
    iapply (wp_wand_r (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
      srvOutOk resp err ∗ R ∗ (R -∗ Ψ v))))
    isplitl [Hk]
    · iexact Hk
    iintro %v ⟨%resp, %err, %Hv, #Hse, HR, HΨ⟩
    iexists resp, err
    iframe HR HΨ
    isplitr
    · ipureintro; exact Hv
    · iapply srvOutOk_err $$ Hse
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

theorem srvInterceptorNR_of_srvErr (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (req : GoInterface)
        (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
      R -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ srvInfoIs info -∗ srvInfoUtf8 info -∗ □ Q req -∗
      ((R -∗ WP (srvHandlerCall h #(GoInterface.ok ci) #req)
          {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R ∗ (R -∗ Ψ v) }}) ∧
        (R -∗ ∀ err : GoInterface,
          notHandlerErr err -∗ go_etcd_io.etcd.cache.v3.srvErrOk err -∗
          go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err -∗
          Ψ (PairV #GoInterface.nil #err))) -∗
      WP (srvInterceptorCall ic #(GoInterface.ok ci) #req #info h) {{ Ψ }}) ⊢
      srvInterceptorNR (GF := GF) ic R Q := by
  unfold srvInterceptorNR
  iintro #H !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #Hu #HQ Hk
  iapply H $$ HR Hctx Hrc Hinfo Hu HQ
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro HR
    ispecialize Hk $$ HR
    iapply (wp_wand_r (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
      srvOutOk resp err ∗ R ∗ (R -∗ Ψ v))))
    isplitl [Hk]
    · iexact Hk
    iintro %v ⟨%resp, %err, %Hv, #Hse, HR, HΨ⟩
    iexists resp, err
    iframe HR HΨ
    isplitr
    · ipureintro; exact Hv
    · iapply srvOutOk_err $$ Hse
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

end defs

end EtcdGrove
end Perennial
