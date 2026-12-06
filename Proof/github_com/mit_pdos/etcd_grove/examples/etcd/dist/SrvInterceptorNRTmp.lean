/- Lean-first (no Rocq counterpart).

**TEMPORARY: `srvInterceptorNR`, a copy of #84 7442885421** (the (ii) lead's S9 statement, for
`InvGrpcBase.lean` beside `srvInterceptorOk`). It is replaced by `InvGrpcBase`'s when (ii) lands: delete
this module and drop its imports. It is here only so that `Serve_dist.kvNR.law` and
`Serve_dist.unaryNR.law` (`ServeOffLaws.lean`) can be stated now (#84 part 2, B; coordinator's brief;
ledger 2026-12-05). The text is S9's, its elided handler arm written out as `srvInterceptorOk`'s.
`notDescIn`/`refusalDescs` are `cache/v3/Base.lean`'s, as on `lean`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `srvInterceptorOk ic R Q`, whose own error (returned without calling the handler) has no refusal's
description: the own-error continuation is also given `notDescIn refusalDescs err`. (TEMPORARY copy of
#84 7442885421; see the file header.) -/
def srvInterceptorNR (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (req : GoInterface)
      (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
    R -∗ context.isContext ci cd -∗ grpcRunCtx ci -∗ srvInfoIs info -∗ □ Q req -∗
    ((R -∗ WP (srvHandlerCall h #(GoInterface.ok ci) #req)
        {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
          go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R ∗ (R -∗ Ψ v) }}) ∧
      (R -∗ ∀ err : GoInterface,
        notHandlerErr err -∗
        go_etcd_io.etcd.cache.v3.srvErrOk err -∗
        go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err -∗
        Ψ (PairV #GoInterface.nil #err))) -∗
    WP (srvInterceptorCall ic #(GoInterface.ok ci) #req #info h) {{ Ψ }})

instance srvInterceptorNR_persistent (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    Persistent (srvInterceptorNR (GF := GF) ic R Q) := by
  unfold srvInterceptorNR; infer_instance

/-- A no-refusal interceptor is an interceptor: its caller's own-error continuation, given less, ignores the
description. -/
theorem srvInterceptorNR_ok (ic : GoFunc) (R : IProp GF) (Q : GoInterface → IProp GF) :
    srvInterceptorNR ic R Q ⊢ srvInterceptorOk ic R Q := by
  iintro #H
  iunfold srvInterceptorNR at H
  unfold srvInterceptorOk
  iintro !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #HQ Hk
  ispecialize H $$ %ci %cd %req %info %h %Ψ HR Hctx Hrc Hinfo HQ
  iapply H
  isplit
  · icases Hk with ⟨Hk1, -⟩
    iexact Hk1
  · icases Hk with ⟨-, Hk2⟩
    iintro HR %err Hnh Hok -
    iapply Hk2 $$ HR %err Hnh Hok

end defs

end EtcdGrove
end Perennial
