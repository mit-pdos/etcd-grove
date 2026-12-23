/- The Lean half of `notes/axiom-review/grpc-dec-reuse.md`: against the OLD `grpcDecOk` (persistent), a handler that
panics in Go is proved panic-free and meets the premise `grpc.Server.Serve`'s axiom asks of a registered handler.
Kept as text: no `lean_lib` builds it, and it does not go through on the present text (it stops at `try_ok`'s first
step, `grpcDecOk ... not persistent`). To check it: at `lean` `0a93fbe78e4`, put this file at
`Proof/github_com/mit_pdos/etcd_grove/examples/axiomcx/deccx/Main.lean`, translate `examples/axiomcx/deccx/deccx.go`
with a project of `etc/goose.py` like `grpcdriver`'s (`axiomcx-deccx`, `packages=["."]`), and build the module. -/
/- Counterexample to `grpcDecOk`'s "every successful `dec` yields the call's request" (see
`examples/axiomcx/deccx`). -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.axiomcx.deccx
public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.google_golang_org.grpc.Server__Serve
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.Svc
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.StringValueIface
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.String

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove

namespace github_com.mit_pdos.etcd_grove.examples.axiomcx.deccx

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- The one request. -/
abbrev msg : GoString := go!"xxx\x00\x00\x00\x00\x05\n\x03bad"

/-- `Handler`'s spec: the request is `msg`; the reply `"ok"` meets `Φ`; an error is grpc's. -/
def cxSpec : GrpcSpecMd (GF := GF) (pbStringValueT (GF := GF)).toProtoMsg
    (pbStringValueRT (GF := GF)).toProtoMsg :=
  fun _ (v : GoString) (Φ : GoString → IProp GF) _ => iprop(⌜v = msg⌝ ∗ Φ go!"ok")

theorem try_ok (dec : GoFunc) (m : (pbStringValueT (GF := GF)).toProtoMsg.M) (hm : m = msg) :
    {{ grpcDecOk dec (pbStringValueT (GF := GF)).toProtoMsg m }}
      (App (Val (@! «try»)) (Val #dec))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ notHandlerErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err) }} := by
  wp_start as #Hdec
  wp_auto
  ihave #Hdec' := grpcDecOk_ty dec (pbStringValueT (GF := GF)).toProtoMsg m
    google_golang_org.protobuf.types.known.wrapperspb.StringValue.ty rfl $$ Hdec
  ihave Hb := pbStringValueT_blank_intro _ $$ «$r0»
  ihave #Hd2 := Hdec' $$ %«$r0_ptr»
  wp_bind (App (Val #dec) _)
  iapply Hd2 $$ Hb
  inext
  iintro %err Herr
  icases Herr with (⟨%Herr, #Hr, -⟩ | ⟨-, #Hnh, #Hse, -⟩)
  · subst Herr
    have hv := pbStringValueT_recv_view (GF := GF) «$r0_ptr» m
    icases hv $$ Hr with ⟨-, -, #Hval⟩
    subst hm
    wp_auto
    iapply HΦ
    ileft
    ipureintro; rfl
  · ihave %Hne := go_etcd_io.etcd.cache.v3.notDescIn_ne _ _ $$ Hnh
    rcases err with i | _
    rotate_left
    · exact absurd rfl Hne
    wp_auto
    iapply HΦ
    iright
    iframe #
    ipureintro; exact Hne

/-- **The handler never panics, and meets the run contract `Server.Serve`'s axiom asks for.** -/
theorem Handler_runOk (srv : GoInterface) :
    ⊢ grpcRunOkMd (Req := (pbStringValueT (GF := GF)).toProtoMsg)
        (Rep := (pbStringValueRT (GF := GF)).toProtoMsg) #(functions Handler []) srv [] cxSpec := by
  unfold grpcRunOkMd
  iintro %m %Φ' %Ψe %ci %cd %dec %ui
  wp_start as ⟨HT, -, #Hctx, #Hrc, #Hdec, -, HSpec⟩
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, -, HSpec⟩
  isimp only [cxSpec] at HSpec
  icases HSpec with ⟨%Hm, HΦ'⟩
  subst Hm
  wp_auto
  wp_apply try_ok dec _ rfl $$ [$Hdec] as %e1 H1
  icases H1 with (%H1 | ⟨%H1, #Hn1, #Hs1⟩)
  · subst H1
    wp_auto
    wp_apply google_golang_org.protobuf.types.known.wrapperspb.String.wp_proof stringValueMax go!"ok"
      (by decide) as %l Hl
    try wp_auto
    ihave Hl := pbStringValueRT_send_intro _ _ $$ Hl
    iapply HΦ
    unfold callerSupplied
    iframe HT
    isplitl
    · iintro %_
      iexists l, (go!"ok" : GoString)
      iframe
      ipureintro; rfl
    isplitr
    · iapply handlerErrOut_nil
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
  rcases e1 with i1 | _
  rotate_left
  · exact absurd rfl H1
  wp_auto
  wp_apply try_ok dec _ rfl $$ [$Hdec] as %e2 H2
  icases H2 with (%H2 | ⟨%H2, #Hn2, #Hs2⟩)
  · subst H2
    wp_auto
    wp_apply google_golang_org.protobuf.types.known.wrapperspb.String.wp_proof stringValueMax go!"ok"
      (by decide) as %l Hl
    try wp_auto
    ihave Hl := pbStringValueRT_send_intro _ _ $$ Hl
    iapply HΦ
    unfold callerSupplied
    iframe HT
    isplitl
    · iintro %_
      iexists l, (go!"ok" : GoString)
      iframe
      ipureintro; rfl
    isplitr
    · iapply handlerErrOut_nil
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
  rcases e2 with i2 | _
  rotate_left
  · exact absurd rfl H2
  wp_auto
  wp_apply try_ok dec _ rfl $$ [$Hdec] as %e3 H3
  icases H3 with (%H3 | ⟨%H3, #Hn3, #Hs3⟩)
  · subst H3
    wp_auto
    wp_apply google_golang_org.protobuf.types.known.wrapperspb.String.wp_proof stringValueMax go!"ok"
      (by decide) as %l Hl
    try wp_auto
    ihave Hl := pbStringValueRT_send_intro _ _ $$ Hl
    iapply HΦ
    unfold callerSupplied
    iframe HT
    isplitl
    · iintro %_
      iexists l, (go!"ok" : GoString)
      iframe
      ipureintro; rfl
    isplitr
    · iapply handlerErrOut_nil
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
  rcases e3 with i3 | _
  rotate_left
  · exact absurd rfl H3
  wp_auto
  iapply HΦ
  unfold callerSupplied
  iframe HT
  isplitr
  · iintro %h
    exact absurd h H3
  isplitr
  · iapply handlerErrOut_not $$ Hn3
  · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hs3

/-- **The registered handler serves its entry of the service table**: what `Server.Serve`'s premise
`grpcServes` asks for of a unary entry. -/
theorem Handler_servesEnt (name : GoString) (srv0 : GoInterface) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (hsr : name ∉ sregs.map Prod.fst)
    (hreg : ∀ mh srv, (name, mh, srv) ∈ regs → (#mh : val) = (@! Handler) ∧ srv = srv0) :
    ⊢ grpcServesEnt (GF := GF) [] sics regs sregs name
        (.unary ⟨examples.lib.grpcdriver.reqWire (GF := GF), examples.lib.grpcdriver.repWire (GF := GF), cxSpec (GF := GF), false⟩) := by
  simp only [grpcServesEnt]
  isplitr
  · ipureintro; exact hsr
  iintro %mh %srv %hin
  obtain ⟨hmh, rfl⟩ := hreg mh srv hin
  rw [hmh]
  iexists (pbStringValueT (GF := GF)), (pbStringValueRT (GF := GF)), (cxSpec (GF := GF)), false
  isplitr
  · ipureintro
    exact ⟨pbStringValueT_reqReg, pbStringValueRT_repReg, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iapply Handler_runOk srv

end proof

#print axioms Handler_servesEnt
#print axioms Handler_runOk

end github_com.mit_pdos.etcd_grove.examples.axiomcx.deccx
end Perennial
