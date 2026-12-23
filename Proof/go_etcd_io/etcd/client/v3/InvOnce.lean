/-
**A client whose unary calls make one attempt** (#101 item 6, option 2, 2026-12-21; `notes/decisions.md` D21i (A),
re-done over D29's attempt modes): the vocabulary of `clientv3.Config{MaxUnaryRetries: 1}`, under which the retry
interceptor (`retry_interceptor.go`'s loop, `attempt < callOpts.max`) sends a call once, so an ordinary precondition
is spent by that one attempt. Lean-first (no Rocq counterpart).

- `etcdInterceptorOk1 ic`: the retry interceptor's contract (`etcdInterceptorOk`'s) for the caller's ordinary
  `▷ attemptPre …`: what an interceptor built with a retry bound of at most one gives (the proof: the
  interceptor's `max ≤ 1` case, stage (C));
- `etcdConnOnce conn addr`: a connection whose one unary interceptor meets it (persistent);
- `adminPre conn addr P`: a call's precondition, persistent (any number of attempts), ordinary on such a connection, or
  ordinary and given back after a refusal on any connection (`refundPre`, S12);
- `adminReqPre conn addr vs P`: `adminPre`'s at the stub, with the call's options `vs`, scalars in the
  ordinary cases (`modePre .once`'s, `.refund`'s); `etcdConn_InvokeMdA`: `Invoke` under it (stage (C4));
- `onceClient cl`: the `*Client` `cl`'s connection is one (persistent): what `New` gives a client configured with
  `MaxUnaryRetries: 1` (stage (C)); until S12 (2026-12-22) what the `Auth_<M>_dist.specO` forms took with an update
  fired at most once (`histAu1`), which they now take on any client (`refundPre`).

Definitions, and `Invoke` on a one-attempt connection.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.EtcdInvoke

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode in
/-- **The interceptor's contracts from one over every mode** (the shape `unaryClientInterceptor`'s proof gives):
the gated contracts of `.any`, `.write` and `.refund` (`etcdInterceptorOkG`) and, under `P`, of `.once`. -/
theorem etcdInterceptorOk_combine (c : Loc) (f : GoFunc) (P : Prop) :
    (□ ∀ (cconn : Loc) (ceps : List GoString) (md : AttemptMode),
        clientReady c cconn ceps -∗ ▷ isEtcdConn cconn ceps -∗ ⌜md = .once → P⌝ -∗
        etcdInterceptorOkM (GF := GF) md f) ⊢
      etcdInterceptorOkG c f ∗ □ (⌜P⌝ -∗ etcdInterceptorOk1G c f) := by
  iintro #Hgen
  isplitl []
  · unfold etcdInterceptorOkG
    iintro !> %cconn %ceps #Hready #Hcg
    iapply etcdInterceptorOkM_split
    iintro !> %md %Hne
    iapply Hgen $$ Hready Hcg
    ipureintro; intro h; exact absurd h Hne
  · iintro !> %Hm1
    unfold etcdInterceptorOk1G etcdInterceptorOk1
    iintro !> %cconn %ceps #Hready #Hcg
    iapply Hgen $$ Hready Hcg
    ipureintro; intro _; exact Hm1

/-- **A connection whose calls make one attempt** (persistent): grpc's connection to `addr` with one unary
interceptor, which meets the one-attempt contract (`etcdInterceptorOk1`). -/
def etcdConnOnce (conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ ic : GoFunc, grpcConn conn addr [ic] [] clientRes ∗ etcdInterceptorOk1 ic)

instance etcdConnOnce_persistent (conn : Loc) (addr : List GoString) :
    Persistent (etcdConnOnce (GF := GF) conn addr) := by
  unfold etcdConnOnce; infer_instance

/-- **A call's precondition `P`, given back after a refusal** (#101 item 6, S12, 2026-12-22): an ordinary `▷ P Ψe` for
some error outcome `Ψe` of the caller's choice that gives it back at a refusal's description (`refusalDescs`: the answers
after which the retry interceptor may send the call again; the interceptor's mode `.refund`, `modePre`). -/
def refundPre (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ Ψe : GoString → IProp GF, ▷ P Ψe ∗
    □ (∀ d : GoString, ⌜d ∈ go_etcd_io.etcd.cache.v3.refusalDescs⌝ -∗ Ψe d ={⊤}=∗ ▷ P Ψe))

/-- **An admin call's precondition on the connection `conn`** (`P` at the error outcome its caller asks for): persistent
(any number of attempts), ordinary on a one-attempt connection (`etcdConnOnce`), or ordinary and given back after a
refusal (`refundPre`, on any connection). -/
def adminPre (conn : Loc) (addr : List GoString) (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(□ ▷ P (fun _ => iprop(True)) ∨ (▷ P (fun _ => iprop(True)) ∗ etcdConnOnce conn addr) ∨ refundPre P)

/-- A persistent precondition is one. -/
theorem adminPre_box (conn : Loc) (addr : List GoString) (P : (GoString → IProp GF) → IProp GF) :
    (□ ▷ P (fun _ => iprop(True)) : IProp GF) ⊢ adminPre conn addr P := by
  unfold adminPre
  exact BI.or_intro_l

/-- **An admin request's precondition at the stub, with the call options `vs`** (#101 item 6, C4):
`adminPre`'s, the ordinary cases with scalar call options (no retry option: the interceptor's `.once` and `.refund`
modes, `modePre`). -/
def adminReqPre (conn : Loc) (addr : List GoString) (vs : List GoInterface)
    (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(□ ▷ P (fun _ => iprop(True)) ∨ (▷ P (fun _ => iprop(True)) ∗ etcdConnOnce conn addr ∗ ⌜scalarOpts vs⌝) ∨
    (refundPre P ∗ ⌜scalarOpts vs⌝))

theorem adminReqPre_box (conn : Loc) (addr : List GoString) (vs : List GoInterface)
    (P : (GoString → IProp GF) → IProp GF) :
    (□ ▷ P (fun _ => iprop(True)) : IProp GF) ⊢ adminReqPre conn addr vs P := by
  unfold adminReqPre
  exact BI.or_intro_l

open Iris.ProofMode in
/-- An admin call's precondition, at scalar call options. -/
theorem adminReqPre_of (conn : Loc) (addr : List GoString) (vs : List GoInterface)
    (P : (GoString → IProp GF) → IProp GF)
    (h : scalarOpts vs) : adminPre (GF := GF) conn addr P ⊢ adminReqPre conn addr vs P := by
  unfold adminPre adminReqPre
  iintro (#H | ⟨H, #Hc⟩ | H)
  · ileft; iexact H
  · iright; ileft; iframe H Hc
    ipureintro; exact h
  · iright; iright; iframe H
    ipureintro; exact h

open Iris.ProofMode in
/-- Scalar options added to a call's options keep its precondition (the stubs' `StaticMethod`). -/
theorem adminReqPre_scalar_app (conn : Loc) (addr : List GoString) (ws vs : List GoInterface)
    (P : (GoString → IProp GF) → IProp GF) (h : scalarOpts ws) :
    adminReqPre (GF := GF) conn addr vs P ⊢ adminReqPre conn addr (ws ++ vs) P := by
  have happ : scalarOpts vs → scalarOpts (ws ++ vs) := by
    intro Hs v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h v hv
    · exact Hs v hv
  unfold adminReqPre
  iintro (#H | ⟨H, #Hc, %Hs⟩ | ⟨H, %Hs⟩)
  · ileft; iexact H
  · iright; ileft; iframe H Hc
    ipureintro; exact happ Hs
  · iright; iright; iframe H
    ipureintro; exact happ Hs

/-- **`conn.Invoke` on a one-attempt connection** (`etcdConn.InvokeMdE.spec`'s, #101 item 6, C4): the
caller's ordinary `▷ attemptPre`, with scalar call options, spent by the one attempt
(`etcdInterceptorOk1`, the interceptor's `.once` mode). -/
abbrev etcdConn.InvokeMdOnceE.spec : Prop :=
  ∀ (conn : Loc) (addr : List GoString) (method : GoString) (Req Rep : ProtoMsgT GF),
    grpcReqModelOf GF Req.ty = some Req → grpcRepModelOf GF Rep.ty = some Rep →
  ∀ (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (inp out : Loc) (opts : GoSlice)
    (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ levelTok 0 ∗ etcdConnOnce conn addr ∗
      isGrpcRpcsMd addr method Spec ∗ metadata.outMD ctx om ∗
      ▷ attemptPre conn om Spec m Φ Ψe ∗ ⌜scalarOpts vs⌝ ∗ ctxOk ctx cd ∗
      Req.send inp m ∗ Rep.blank out ∗ opts ↦*□ vs ∗ callOptsOk vs ∗ ⌜Req.wireLen m < grpcMsgMax⌝ }}
    (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method))
      (Val #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)))
      (Val #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface)))
      (Val #opts))
  {{ (err : GoInterface), RET #err;
      levelTok 0 ∗ Req.send inp m ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
        (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err ∗
          ifcErrOut method addr Ψe err)) }}

open Iris.ProofMode in
theorem etcdConn_InvokeMdOnceE (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    etcdConn.InvokeMdOnceE.spec (GF := GF) (hG := hG) := by
  intro conn addr method Req Rep hreq hrep Spec m Φ Ψe ctx om cd inp out opts vs
  iintro %Ψ ⟨#Hg, Htok, #Hconn0, #Hrpc, #Hom, Hpre, %Hsc, #Hctx, Hsend, Hblank, #Hopts, #Hok, #Hsz⟩ HΨ
  iunfold etcdConnOnce at Hconn0
  icases Hconn0 with ⟨%ic, #Hgc, #Hic⟩
  iapply wp_wand_r
  isplitl [Htok Hsend Hblank Hpre HΨ]
  · iapply (wp_Invoke conn addr [ic] [] clientRes (GoInterface.ok ctx) method
      (interface.mkOk (go.GoType.PointerType Req.ty) #inp)
      (interface.mkOk (go.GoType.PointerType Rep.ty) #out) opts vs (levelTok 0)
      (fun v => iprop(levelTok 0 -∗ Ψ v)))
    iframe #
    iframe Htok
    isplitr
    · ipureintro; rfl
    iintro %inv %opts' #Hinv #Hopts'
    simp only [List.nil_append, chainWP]
    iintro %inv' #Hinv' Htok
    ihave #Hinv'' := grpcInvokerOk_of_chainRes conn addr inv inv' $$ [Hinv Hinv']
    · iframe #
    iunfold etcdInterceptorOk1 at Hic
    iunfold etcdInterceptorOkM at Hic
    ihave Hic' := Hic $$ %conn %addr %([ic] : List GoFunc) %([] : List GoInterface) %inv' %method %Req
      %Rep %hreq %hrep %Spec %m %Φ %Ψe %ctx %cd %om %inp %out
    iapply Hic' $$ [Htok Hsend Hblank Hpre] [HΨ]
    · iframe #
      iframe
      simp only [modePre]
      iframe Hpre
      ipureintro; exact Hsc
    · inext
      iintro %err ⟨Htok, Hsend, Hr⟩
      iframe Htok
      iintro Htok
      iapply HΨ
      iframe Htok Hsend
      icases Hr with (H | ⟨%He, #Hse, #Hcl, Ho⟩)
      · ileft; iexact H
      · iright; iframe Hse Hcl
        isplitr
        · ipureintro; exact He
        iapply ifcErrOutA_out $$ Ho
  · iintro %v ⟨Htok, Hv⟩
    iapply Hv $$ Htok

/-- **`conn.Invoke` on an etcd client's connection, for an admin request** (`etcdConn.InvokeMd.spec`'s,
#101 item 6, C4): the caller's precondition persistent (any number of attempts), or with scalar call options ordinary,
on a one-attempt connection or given back after a refusal (`adminReqPre`). -/
abbrev etcdConn.InvokeMdA.spec : Prop :=
  ∀ (conn : Loc) (addr : List GoString) (method : GoString) (Req Rep : ProtoMsgT GF),
    grpcReqModelOf GF Req.ty = some Req → grpcRepModelOf GF Rep.ty = some Rep →
  ∀ (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (m : Req.M) (Φ : Rep.M → IProp GF) (ctx : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (inp out : Loc) (opts : GoSlice)
    (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ levelTok 0 ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr method Spec ∗ metadata.outMD ctx om ∗
      adminReqPre conn addr vs (fun Ψ => attemptPre conn om Spec m Φ Ψ) ∗ ctxOk ctx cd ∗
      Req.send inp m ∗ Rep.blank out ∗ opts ↦*□ vs ∗ callOptsOk vs ∗ ⌜Req.wireLen m < grpcMsgMax⌝ }}
    (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method))
      (Val #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)))
      (Val #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface)))
      (Val #opts))
  {{ (err : GoInterface), RET #err;
      levelTok 0 ∗ Req.send inp m ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
        (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err ∗ errCellOk err)) }}

open Iris.ProofMode in
theorem etcdConn_InvokeMdA (wp_Invoke : grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG)) :
    etcdConn.InvokeMdA.spec (GF := GF) (hG := hG) := by
  intro conn addr method Req Rep hreq hrep Spec m Φ ctx om cd inp out opts vs
  iintro %Ψ ⟨#Hg, Htok, #Hconn, #Hrpc, #Hom, Hpre, #Hctx, Hsend, Hblank, #Hopts, #Hok, #Hsz⟩ HΨ
  iunfold adminReqPre at Hpre
  icases Hpre with (#Hpre | ⟨Hpre, #Hc1, %Hsc⟩ | ⟨Hpre, %Hsc⟩)
  · iapply (etcdConn_InvokeMd wp_Invoke conn addr method Req Rep hreq hrep Spec m Φ ctx om cd inp out opts vs)
      $$ [Htok Hsend Hblank] HΨ
    iframe #
    iframe
    iapply reqPre_box
    iexact Hpre
  · iapply (etcdConn_InvokeMdOnceE wp_Invoke conn addr method Req Rep hreq hrep Spec m Φ (fun _ => iprop(True))
      ctx om cd inp out opts vs) $$ [Htok Hsend Hblank Hpre]
    · iframe #
      iframe
      ipureintro; exact Hsc
    iintro %err !> ⟨Htok, Hsend, Hr⟩
    iapply HΨ
    iframe Htok Hsend
    icases Hr with (H | ⟨%He, #Hse, #Hcl, -⟩)
    · ileft; iexact H
    · iright; iframe Hse Hcl; ipureintro; exact He
  · iunfold refundPre at Hpre
    icases Hpre with ⟨%Ψe, Hpre, #Hback⟩
    iapply (etcdConn_InvokeMdR wp_Invoke conn addr method Req Rep hreq hrep Spec m Φ Ψe
      ctx om cd inp out opts vs) $$ [Htok Hsend Hblank Hpre]
    · iframe #
      iframe
      simp only [modePre]
      iframe Hpre
      isplitl []
      · ipureintro; exact Hsc
      iexact Hback
    iintro %err !> ⟨Htok, Hsend, Hr⟩
    iapply HΨ
    iframe Htok Hsend
    icases Hr with (H | ⟨%He, #Hse, #Hcl, -⟩)
    · ileft; iexact H
    · iright; iframe Hse Hcl; ipureintro; exact He

/-- **The `*Client` `cl` makes one attempt per unary call** (persistent): its connection (the `conn` field,
`clientKVAt`'s) is a one-attempt connection to some endpoints. -/
def onceClient (cl : Loc) : IProp GF :=
  iprop(∃ (conn : Loc) (addr : List GoString),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" cl ↦□ conn ∗ etcdConnOnce conn addr)

instance onceClient_persistent (cl : Loc) : Persistent (onceClient (GF := GF) cl) := by
  unfold onceClient; infer_instance

open Iris.ProofMode in
/-- **A client configured for one attempt per call makes one attempt** (#101 item 6): its connection's gate
(`isEtcdConnG`'s one-attempt part, at its configuration) once it is ready. -/
theorem onceClient_of (cl conn : Loc) (eps : List GoString) (cfg : go_etcd_io.etcd.client.v3.Config)
    (h1 : cfg.MaxUnaryRetries' = W64 1) :
    clientKVAtS (GF := GF) cl conn ∗ isEtcdConnG cl conn eps ∗ clientReady cl conn eps ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"cfg" cl ↦□ cfg ⊢ onceClient cl := by
  iintro ⟨#HS, #HG, #Hr, #Hcfg⟩
  ihave #Hconn := isEtcdConnG_ready cl conn eps $$ [HG Hr]
  · iframe HG Hr
  ihave #Hconn' : iprop(▷ isEtcdConn (GF := GF) conn eps) $$ []
  · inext; iexact Hconn
  iunfold isEtcdConnG at HG
  icases HG with ⟨%ic, #Hg, -, -, #H1⟩
  ihave #H1' := H1 $$ %cfg Hcfg %h1
  iunfold etcdInterceptorOk1G at H1'
  ihave #Hok := H1' $$ %conn %eps Hr Hconn'
  iunfold clientKVAtS at HS
  icases HS with ⟨-, %sl, #Hc, -⟩
  unfold onceClient etcdConnOnce
  iexists conn, eps
  iframe Hc
  iexists ic
  iframe Hg Hok

end defs

end EtcdGrove
end Perennial
