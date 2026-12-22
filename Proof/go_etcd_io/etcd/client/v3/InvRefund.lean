/-
**An admin call's precondition, given back after a refusal** (#101 item 6, S12, 2026-12-22): the retry interceptor sends a
call with no retry option again only after a refusal (`refusalDescs`), so an ordinary precondition that each refusal gives
back serves every attempt. Lean-first (no Rocq counterpart).

- `refundPre P`: the ordinary precondition with the caller's way to get it back from its error outcome at a refusal;
- `adminPre P`: an admin call's precondition, persistent (any number of attempts) or `refundPre`;
- `adminReqPre vs P`: `adminPre`'s at the stub, with the call's options `vs`, scalars in the ordinary case
  (`modePre .refund`'s);
- `etcdConn_InvokeMdA`: `Invoke` under it.

(Until 2026-12-22 `InvOnce.lean`, with a third case for a client configured for one attempt per call.)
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

/-- **A call's precondition `P`, given back after a refusal** (#101 item 6, S12, 2026-12-22): an ordinary `▷ P Ψe` for
some error outcome `Ψe` of the caller's choice that gives it back at a refusal's description (`refusalDescs`: the answers
after which the retry interceptor may send the call again; the interceptor's mode `.refund`, `modePre`). -/
def refundPre (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ Ψe : GoString → IProp GF, ▷ P Ψe ∗
    □ (∀ d : GoString, ⌜d ∈ go_etcd_io.etcd.cache.v3.refusalDescs⌝ -∗ Ψe d ={⊤}=∗ ▷ P Ψe))

/-- **An admin call's precondition** (`P` at the error outcome its caller asks for): persistent (any number of attempts), or
ordinary and given back after a refusal (`refundPre`). -/
def adminPre (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(□ ▷ P (fun _ => iprop(True)) ∨ refundPre P)

/-- A persistent precondition is one. -/
theorem adminPre_box (P : (GoString → IProp GF) → IProp GF) :
    (□ ▷ P (fun _ => iprop(True)) : IProp GF) ⊢ adminPre P := by
  unfold adminPre
  exact BI.or_intro_l

/-- **An admin request's precondition at the stub, with the call options `vs`** (#101 item 6, C4):
`adminPre`'s, the ordinary case with scalar call options (no retry option: the interceptor's `.refund` mode, `modePre`). -/
def adminReqPre (vs : List GoInterface) (P : (GoString → IProp GF) → IProp GF) : IProp GF :=
  iprop(□ ▷ P (fun _ => iprop(True)) ∨ (refundPre P ∗ ⌜scalarOpts vs⌝))

theorem adminReqPre_box (vs : List GoInterface) (P : (GoString → IProp GF) → IProp GF) :
    (□ ▷ P (fun _ => iprop(True)) : IProp GF) ⊢ adminReqPre vs P := by
  unfold adminReqPre
  exact BI.or_intro_l

open Iris.ProofMode in
/-- An admin call's precondition, at scalar call options. -/
theorem adminReqPre_of (vs : List GoInterface) (P : (GoString → IProp GF) → IProp GF)
    (h : scalarOpts vs) : adminPre (GF := GF) P ⊢ adminReqPre vs P := by
  unfold adminPre adminReqPre
  iintro (#H | H)
  · ileft; iexact H
  · iright; iframe H
    ipureintro; exact h

open Iris.ProofMode in
/-- Scalar options added to a call's options keep its precondition (the stubs' `StaticMethod`). -/
theorem adminReqPre_scalar_app (ws vs : List GoInterface)
    (P : (GoString → IProp GF) → IProp GF) (h : scalarOpts ws) :
    adminReqPre (GF := GF) vs P ⊢ adminReqPre (ws ++ vs) P := by
  have happ : scalarOpts vs → scalarOpts (ws ++ vs) := by
    intro Hs v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h v hv
    · exact Hs v hv
  unfold adminReqPre
  iintro (#H | ⟨H, %Hs⟩)
  · ileft; iexact H
  · iright; iframe H
    ipureintro; exact happ Hs

/-- **`conn.Invoke` on an etcd client's connection, for an admin request** (`etcdConn.InvokeMd.spec`'s,
#101 item 6, C4): the caller's precondition persistent (any number of attempts), or with scalar call options ordinary and
given back after a refusal (`adminReqPre`). -/
abbrev etcdConn.InvokeMdA.spec : Prop :=
  ∀ (conn : Loc) (addr : List GoString) (method : GoString) (Req Rep : ProtoMsgT GF),
    grpcReqModelOf GF Req.ty = some Req → grpcRepModelOf GF Rep.ty = some Rep →
  ∀ (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (m : Req.M) (Φ : Rep.M → IProp GF) (ctx : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (inp out : Loc) (opts : GoSlice)
    (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ levelTok 0 ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr method Spec ∗ metadata.outMD ctx om ∗
      adminReqPre vs (fun Ψ => attemptPre conn om Spec m Φ Ψ) ∗ ctxOk ctx cd ∗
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
  icases Hpre with (#Hpre | ⟨Hpre, %Hsc⟩)
  · iapply (etcdConn_InvokeMd wp_Invoke conn addr method Req Rep hreq hrep Spec m Φ ctx om cd inp out opts vs)
      $$ [Htok Hsend Hblank] HΨ
    iframe #
    iframe
    iapply reqPre_box
    iexact Hpre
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

end defs

end EtcdGrove
end Perennial
