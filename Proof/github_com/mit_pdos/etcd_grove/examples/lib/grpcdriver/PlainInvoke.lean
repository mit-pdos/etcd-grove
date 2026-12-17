/- Lean-first (no Rocq counterpart).

# `lib/grpcdriver`: `Invoke` on a connection dialed with no interceptor

On a connection with no unary interceptor and no default call options (`grpcConn conn addrs [] []
anyRes`: the driver's, `grpc.NewClient` over a `passthrough` target), `ClientConn.Invoke`'s
interceptor chain is the final invoker itself (`chainWP R conn []`), so a call is one attempt, under
the attempt contract (`grpcInvokerOk`). `plain_Invoke` states it at the trivial resource: the
attempt's outcome (`invokeOut`, `grpcInvokerOk`'s post without the resource and peer buffers), and
`plain_Invoke_done` the at-once failures (`grpcInvokerDone`: a cancelled context, a closed
connection).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__Invoke
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.ClientDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove

namespace github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An attempt's outcome** (`grpcInvokerOk`'s post, at the trivial resource and no peer buffer; #92,
2026-12-17: without its clause on the retired certificate `noRefusalAt`, the flag `isGrpcRpcsNR` its
no-refusal clause). -/
def invokeOut (method : GoString) (addrs : List GoString) (Rep : ProtoMsgT GF) (out : Loc)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
      go_etcd_io.etcd.cache.v3.errCellOk err ∗ Rep.own out ∗ notLearnerErr err ∗
      (⌜go_etcd_io.etcd.cache.v3.hasGRPCStatus err⌝ ∨ eofIs err) ∗
      ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
      (isGrpcRpcsNR addrs method -∗ ⌜d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝) ∗
      (⌜d ∈ handlerDescs⌝ -∗ Ψe d)))

/-- **`Invoke` on a connection with no interceptor** (see the file header). -/
theorem plain_Invoke (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (conn : Loc) (addrs : List GoString) (method : GoString) (Req Rep : ProtoMsgT GF)
    (hreq : grpcReqModelOf GF Req.ty = some Req) (hrep : grpcRepModelOf GF Rep.ty = some Rep)
    (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (m : Req.M) (Φ : Rep.M → IProp GF)
    (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (om : GrpcMd) (inp out : Loc) (opts : GoSlice) (vs : List GoInterface)
    (tq tp : go.GoType) (htq : Req.ty = tq) (htp : Rep.ty = tp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      grpcConn conn addrs [] [] anyRes ∗ isGrpcRpcsMd addrs method Spec ∗ metadata.outMD ctx om ∗
      ▷ (∀ md, grpcAttemptMd conn om md -∗ Spec md m Φ Ψe) ∗
      ctxOk ctx cd ∗ Req.send inp m ∗ ⌜Req.wireLen m < grpcMsgMax⌝ ∗
      Rep.own out ∗ opts ↦*□ vs ∗ ⌜∀ v ∈ vs, grpcOptOk [] v⌝ }}
    (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method))
      (Val #(interface.mkOk (go.GoType.PointerType tq) #inp : GoInterface)))
      (Val #(interface.mkOk (go.GoType.PointerType tp) #out : GoInterface))) (Val #opts))
    {{ (err : GoInterface), RET #err; Req.send inp m ∗
        invokeOut method addrs Rep out Φ Ψe err }} := by
  subst htq htp
  iintro %Φk ⟨#Hg, #Hc, #Hrpc, #Hom, Hspec, #Hctx, Hsend, %Hw, Hown, #Hopts, %Hvs⟩ HΦk
  iapply wp_true_sep
  iapply (wp_Invoke conn addrs [] [] anyRes (GoInterface.ok ctx) method
    (interface.mkOk (go.GoType.PointerType Req.ty) #inp)
    (interface.mkOk (go.GoType.PointerType Rep.ty) #out) opts vs iprop(True) Φk)
  iframe #
  isplitr
  · ipureintro; trivial
  isplitr
  · itrivial
  iintro %inv %opts' #Hinv #Hopts'
  simp only [List.nil_append, chainWP]
  iintro -
  iapply wp_true_sep_intro
  iunfold grpcInvokerOk at Hinv
  icases Hinv with ⟨#Htri, -⟩
  ihave Htri' := Htri $$ %method %Req %Rep %hreq %hrep %Spec %m %Φ %Ψe %ctx %cd %om %inp %out %opts'
    %vs %([] : List Loc) %(iprop(True) : IProp GF)
  iapply Htri' $$ [Hspec Hsend Hown]
  · iframe #
    iframe
    try (isplitr; · ipureintro; trivial)
    try (isplitr; · itrivial)
    try (isplitr; · ipureintro; exact Hw)
    try (isplitr; · ipureintro; exact Hvs)
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  inext
  iintro %err ⟨-, Hsend, -, Hout⟩
  iapply HΦk
  iframe Hsend
  unfold invokeOut
  icases Hout with (Hn | He)
  · ileft; iexact Hn
  · iright
    ihave He := grpcAttemptErr_arm _ _ _ _ _ err $$ He
    iunfold grpcAttemptErrArm at He
    icases He with ⟨Ha, Hb, Hc, Hd, He, Hf, %d, Hg, -, Hh, Hi⟩
    iframe Ha Hb Hc Hd He Hf
    iexists d
    iframe Hg Hh Hi

/-- **A call that fails at once** (`grpcInvokerDone`): with a context already cancelled, or on a closed
connection with a quiet context, the call fails with a status of code `Canceled`. -/
theorem plain_Invoke_done (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG))
    (conn : Loc) (addrs : List GoString) (method : GoString) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (req reply : GoInterface) (opts : GoSlice)
    (vs : List GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      grpcConn conn addrs [] [] anyRes ∗ metadata.outMD ctx none ∗
      (ctxCanceledIs ctx ∨ grpcConnClosed conn ∗ ctxQuiet ctx) ∗ ctxOk ctx cd ∗
      opts ↦*□ vs ∗ ⌜∀ v ∈ vs, grpcOptOk [] v⌝ }}
    (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method)) (Val #req)) (Val #reply)) (Val #opts))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ GoInterface.nil ∧ go_etcd_io.etcd.cache.v3.hasGRPCStatus err⌝ ∗
        go_etcd_io.etcd.cache.v3.statusErrOk err ∗ go_etcd_io.etcd.cache.v3.statusCodeIs err (W32 1) }} := by
  iintro %Φk ⟨#Hg, #Hc, #Hom, Hdone, #Hctx, #Hopts, %Hvs⟩ HΦk
  iapply wp_true_sep
  iapply (wp_Invoke conn addrs [] [] anyRes (GoInterface.ok ctx) method req reply opts vs iprop(True) Φk)
  iframe #
  isplitr
  · ipureintro; trivial
  isplitr
  · itrivial
  iintro %inv %opts' #Hinv #Hopts'
  simp only [List.nil_append, chainWP]
  iintro -
  iapply wp_true_sep_intro
  iunfold grpcInvokerOk at Hinv
  icases Hinv with ⟨-, #Hdn⟩
  iunfold grpcInvokerDone at Hdn
  ihave Hdn' := Hdn $$ %ctx %cd %method %req %reply %opts' %vs %([] : List Loc) %(iprop(True) : IProp GF)
  iapply Hdn' $$ [Hdone]
  · isplitr
    · ipureintro; trivial
    isplitr
    · itrivial
    iframe #
    iframe
    try (isplitr; · ipureintro; exact Hvs)
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  inext
  iintro %err ⟨-, -, Hd⟩
  ihave Hd := grpcCanceledErr_of_typed err $$ Hd
  iunfold grpcCanceledErr at Hd
  icases Hd with ⟨%Herr, #Hse, #Hcode⟩
  iapply HΦk
  iframe #
  ipureintro; exact Herr

end defs

end github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver

end Perennial
