/- Lean-first (no Rocq counterpart).

# `axiomcx/sendweak`: a handler that keeps writing the reply it returned meets `Serve`'s contracts

The Go handler `Server.AuthEnable` returns a fresh reply while a goroutine overwrites it forever; grpc's codec then
panics (`examples/axiomcx/sendweak`). Here it meets everything `grpc.Server.Serve`'s precondition asks of a handler:
the service method (`authEnable_handlerOk`), the generated handler as a run (`authEnable_runOk`), and the table
(`serves`, `grpcServes` for a table with this one entry). The registered reply's `send` is `l ≠ null`, so the proof
gives the reply's cells to the goroutine and still sends it. `notes/axiom-review/send-weak.md`.
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Auth_AuthEnable_Handler
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.google_golang_org.grpc.Server__Serve

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove
open go_etcd_io.etcd.api.v3 Net

namespace github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak

section serves
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

/-- `Whole` overwrites a reply it owns, and never returns. -/
theorem wp_Whole (l : Loc) :
    {{ (∃ v : etcdserverpb.AuthEnableResponse, l ↦ v : IProp GF) }}
      (App (@! Whole) (Val #l))
    {{ RET #(); False }} := by
  wp_start as Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave IH : iprop(∃ v : etcdserverpb.AuthEnableResponse,
      "Hl" ∷ l ↦ v ∗ "resp" ∷ resp_ptr ↦ l) $$ [Hl resp]
  · iexists v; iframe
  wp_for IH
  wp_for_post
  iframe
  iexists _
  iframe

/-- **`AuthEnable` returns a reply that is not nil** and keeps none of it: its cells are the goroutine's. -/
theorem wp_AuthEnable (s : Loc) (ctx : GoInterfaceOk) (r : Loc) :
    {{ (True : IProp GF) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"AuthEnable")) (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (l : Loc), RET (PairV #l #GoInterface.nil); ⌜l ≠ null⌝ }} := by
  wp_start as -
  wp_auto
  ihave %Hnn := typedPointsto_not_null $$ «$r0»
  wp_apply wp_fork $$ [«$r0»]
  · try wp_auto
    wp_apply wp_Whole «$r0_ptr» $$ [«$r0»] as Hf
    · iexists _; iexact «$r0»
    icases Hf with %Hf
    exact Hf.elim
  iapply HΦ
  ipureintro; exact Hnn

/-- `*Server` implements `etcdserverpb.AuthServer` (a method-set fact). -/
theorem server_isAuthServer :
    go.typeSetContains (go.GoType.PointerType Server.ty) etcdserverpb.AuthServer.ty = true := by
  go_type_set

/-- The entry's spec: any call may be made, and nothing is promised (a run gives `Φ ()`). -/
def enSpec : GrpcSpecMd (GF := GF) (pbAuthEnableRequestT (GF := GF)).toProtoMsg
    (pbAuthEnableResponseT (GF := GF)).toProtoMsg :=
  fun _ _ Φ _ => Φ ()

/-- The method's full name. -/
def enName : GoString := go!"/etcdserverpb.Auth/AuthEnable"

/-- The table with this one entry. -/
def enSvc : GrpcSvc GF := fun n =>
  if n = enName then some (.unary ⟨(pbAuthEnableRequestT (GF := GF)).toProtoMsg.wire,
    (pbAuthEnableResponseT (GF := GF)).toProtoMsg.wire, enSpec, false⟩) else none

/-- **`AuthEnable` meets `enSpec`** as a service method. -/
theorem authEnable_handlerOk (s : Loc) (S : IProp GF) :
    ⊢ grpcHandlerOkMd (Req := (pbAuthEnableRequestT (GF := GF)).toProtoMsg)
        (Rep := (pbAuthEnableResponseT (GF := GF)).toProtoMsg)
        (s @!! go.GoType.PointerType Server.ty @!! go!"AuthEnable") S enSpec := by
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, -, HSpec⟩
  isimp only [enSpec] at HSpec
  iapply wp_AuthEnable s ci r $$ []
  · itrivial
  inext
  iintro %l %Hnn
  iapply HΨ
  iframe HS
  isplitl [HSpec]
  · iintro %_
    iexists ()
    iframe HSpec
    simp only [pbAuthEnableResponseT, pbAuthEnableResponse]
    ipureintro; exact Hnn
  isplitr
  · iapply handlerErrOut_nil
  · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil

/-- **The generated handler on the server `s` meets `enSpec` as a run** (no interceptors). -/
theorem authEnable_runOk (s : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      grpcRunOkMd (Req := (pbAuthEnableRequestT (GF := GF)).toProtoMsg)
        (Rep := (pbAuthEnableResponseT (GF := GF)).toProtoMsg)
        #(functions etcdserverpb._Auth_AuthEnable_Handler []) (interface.mkOk (go.GoType.PointerType Server.ty) #s)
        [] enSpec := by
  iintro #Hpb
  ihave #Hh := authEnable_handlerOk s iprop((True : IProp GF) ∗ [∗list] R ∈ ([] : List (IProp GF)), R)
  ihave #Hh' := grpcHandlerOkMd_own _ _ _ $$ Hh
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, #Hctx, #Hrc, #Hd, #Hch, HSpec⟩ HΨ
  iapply (etcdserverpb._Auth_AuthEnable_Handler.wp_proof (pbAuthEnableRequestT (GF := GF)).toProtoMsg
    (pbAuthEnableResponseT (GF := GF)).toProtoMsg enSpec ⟨go.GoType.PointerType Server.ty, #s⟩ iprop(True) [] []
    (fun _ => iprop(True)) m Φ Ψe ci cd dec ui rfl rfl server_isAuthServer) $$ [HSpec]
  · isplitr
    · iexact Hpb
    isplitr
    · iintro !> %l Hl
      simp only [pbAuthEnableRequestT, pbAuthEnableRequest]
      iexact Hl
    isplitr
    · iexact Hh'
    isplitr
    · simp only [srvInterceptorsOk]
      itrivial
    isplitr
    · iintro !> %l -
      itrivial
    isplitr
    · itrivial
    isplitr
    · iapply (BigSepL.bigSepL_nil_intro (PROP := IProp GF) (P := iprop(True)))
      itrivial
    iframe; iframe #
  inext
  iintro %resp %err ⟨-, -, Hres, Herr, #Hse⟩
  iapply HΨ
  unfold callerSupplied
  iframe Hse
  iframe

/-- **The server's registrations serve the table** (`grpcServes`, `Serve`'s premise on the handlers), given that they
put under `enName` the generated handler on `s` alone, and no stream. -/
theorem serves (s : Loc) (sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (hsr : enName ∉ sregs.map Prod.fst)
    (hreg : ∀ mh srv, (enName, mh, srv) ∈ regs →
      mh = functions etcdserverpb._Auth_AuthEnable_Handler [] ∧
        srv = interface.mkOk (go.GoType.PointerType Server.ty) #s) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢
      grpcServes (enSvc (GF := GF)) [] sics regs sregs := by
  iintro #Hpb
  unfold grpcServes
  iintro !> %name %ent %Hent
  unfold enSvc at Hent
  split at Hent
  · rename_i hn
    subst hn
    obtain rfl := Option.some.inj Hent
    simp only [grpcServesEnt]
    isplitr
    · ipureintro; exact hsr
    iintro %mh %srv %hin
    obtain ⟨rfl, rfl⟩ := hreg mh srv hin
    iexists (pbAuthEnableRequestT (GF := GF)), (pbAuthEnableResponseT (GF := GF)), enSpec, false
    isplitr
    · ipureintro
      exact ⟨pbAuthEnableRequestT_reg, pbAuthEnableResponseT_reg, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply authEnable_runOk s
    iexact Hpb
  · cases Hent

/-- **`gs.Serve(lis)` runs without a panic** by `Serve`'s axiom, for a server `gs` whose registrations are the
handler's: every premise about the handler is met (`serves`). What is left is about no handler: `gs`'s
configuration, the listener, the workload premise `grpcRepliesFit` (the reply's encoding is not too long), and the
address's table. In Go the server panics. -/
theorem serve_no_panic [ThreadBoundLe GF (2 ^ 30)] (s gs : Loc) (lis : GoInterface) (a : GoString)
    (c : GrpcSrvCfg GF) (svcs : List GoString) (hics : c.ics = []) (hnd : grpcSrvNodup c) (hfit : grpcRepliesFit)
    (hsr : enName ∉ c.sregs.map Prod.fst)
    (hreg : ∀ mh srv, (enName, mh, srv) ∈ c.regs →
      mh = functions etcdserverpb._Auth_AuthEnable_Handler [] ∧
        srv = interface.mkOk (go.GoType.PointerType Server.ty) #s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗
        (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a (enSvc (GF := GF))) }}
      (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
    {{ (err : GoInterface), RET #err; True }} := by
  iintro %Ψ ⟨#Hpb, Hnew, Hl, Ha⟩ HΨ
  ihave #Hs := serves s c.sics c.regs c.sregs hsr hreg $$ Hpb
  iapply grpc.Server.Serve.wp_proof gs lis a (enSvc (GF := GF)) $$ [Hnew Hl Ha]
  · iapply grpcServeTok_at
    unfold grpcServeTokAt
    iexists c, svcs
    iframe Hnew Hl Ha
    isplitr
    · ipureintro; exact hnd
    isplitr
    · ileft
      ipureintro; exact hfit
    rw [hics]
    iexact Hs
  iexact HΨ

end serves

end github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak
end Perennial

#print axioms Perennial.github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak.wp_AuthEnable
#print axioms Perennial.github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak.authEnable_runOk
#print axioms Perennial.github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak.serves
#print axioms Perennial.github_com.mit_pdos.etcd_grove.examples.axiomcx.sendweak.serve_no_panic
