/-
**The counterexample at `PutResponse`, over grpc's axioms** (review of `zp3-ax-reg/2026-12-28` @ `d8b79778c95`;
`notes/axiom-review/grpc-codecok-switch.md`, attack G). `badPutRep`: `SizeLie.lean`'s lying model from the registered
(now proved) `pbPutResponse`. `badPutRep_ok`: grpc may use it for a reply. `serves_bad`: every server that serves an
honest unary entry replying `PutResponse` serves the entry at the lying wire part, with the same handler.
`invoke_put_never_nil`: `ClientConn.Invoke`'s axiom then says a call never returns `nil`. Real grpc-go returns `nil` for
every successful `Put`, so `if err == nil { panic }` is provably unreachable and is reached.
`bounded_send_false`: `grpcRepliesBounded` at any entry with encodings says no reply can be sent.
A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.axiomcx.grpccodecok.SizeLie
public import Proof.go_etcd_io.etcd.client.v3.PutCodecLinked
public import Proof.google_golang_org.grpc.ClientConn__Invoke
public import Proof.google_golang_org.grpc.Server__Serve

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace axiomcx.grpccodecok

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section generic
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A model with its size bound dropped. -/
def noBound (T : ProtoMsgT GF) : ProtoMsgT GF := { T with wireLen := fun _ => grpcMsgMax }

theorem nb_send (T : ProtoMsgT GF) (l : Loc) (m : T.M) : T.send l m ⊢ (noBound T).send l m := .rfl

theorem noBound_codecOk {T : ProtoMsgT GF} (h : T.toProtoMsg.CodecOk) : (noBound T).toProtoMsg.CodecOk := by
  obtain ⟨W, wire, enc, I, O, toW, he, hc, ho, hf, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨W, wire, enc, I, O, toW, he, hc, ho, ?_, h1, h2, ?_, h4, h5, h6, ?_⟩
  · rcases hf with hf | hf
    · exact .inl hf
    · refine .inr ?_
      intro l m
      show T.send l m ⊢ _
      iintro H
      ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hf l m) $$ H
      iexists hd, c
      isplitr
      · ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, fun hw => absurd hw (Nat.lt_irrefl _)⟩
      isplitl [Hh]
      · iexact Hh
      · iintro Hh
        iapply (nb_send T l m)
        iapply Hw $$ Hh
  · intro l m
    show T.send l m ⊢ _
    iintro H
    ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (h3 l m) $$ H
    iexists hd, c
    isplitr
    · ipureintro; exact ⟨Hp.1, Hp.2.1, fun hw => absurd hw (Nat.lt_irrefl _)⟩
    isplitl [Hh]
    · iexact Hh
    · iintro Hh
      iapply (nb_send T l m)
      iapply Hw $$ Hh
  · intro m m' hw
    obtain ⟨g1, -, g3, g4, g5⟩ := h7 m m' hw
    exact ⟨g1, rfl, g3, g4, g5⟩

/-- **`grpcRepliesBounded` is unusable at a converted reply**: no reply of the entry can be sent. -/
theorem bounded_send_false (Svc : GrpcSvc GF) (name : GoString) (e : GrpcEntry GF)
    (hs : Svc name = some (.unary e)) (T : ProtoMsgT GF) (hT : T.toProtoMsg.CodecOk)
    (hw : T.toProtoMsg.wire = e.Wp) (l : Loc) (m : T.M) :
    grpcRepliesBounded Svc ∗ T.send l m ⊢ False := by
  iintro ⟨#H, Hs⟩
  iunfold grpcRepliesBounded at H
  have hq : grpcRepOk (noBound T) ∧ (noBound T).toProtoMsg.wire = e.Wp := ⟨.inr (noBound_codecOk hT), hw⟩
  ihave #H1 := H $$ %name %(.unary e) %hs
  ihave #H2 := H1 $$ %(noBound T) %hq
  ihave Hs := nb_send T l m $$ Hs
  ihave %hlt := H2 $$ %l %m Hs
  exact absurd hlt (Nat.lt_irrefl _)

variable [peer_sem : google_golang_org.grpc.peer.Assumptions]

/-- **A reply model whose received message is `False` makes the attempt never return `nil`.** -/
theorem invoker_never_nil (conn : Loc) (addrs : List GoString) (Ok : IProp GF → Prop) (inv : GoFunc)
    (method : GoString) (Req Rep : ProtoMsgT GF) (hq : grpcReqOk Req) (hp : grpcRepOk Rep)
    (hbad : ∀ l m, Rep.recv l m ⊢ False)
    (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (inp out : Loc) (opts : GoSlice) (vs : List GoInterface) (ps : List Loc) (R : IProp GF) :
    grpcInvokerOk conn addrs Ok inv ∗
      (⌜Ok R⌝ ∗ R ∗ isGrpcRpcsMd addrs method Spec ∗ metadata.outMD ctx om ∗
        ▷ (∀ md, grpcAttemptMd conn om md -∗ Spec md m Φ Ψe) ∗
        ctxOk ctx cd ∗ Req.send inp m ∗ ⌜Req.wireLen m < grpcMsgMax⌝ ∗
        Rep.own out ∗ opts ↦*□ vs ∗ ⌜∀ v ∈ vs, grpcOptOk ps v⌝ ∗ ([∗list] p ∈ ps, grpcPeerBuf p)) ⊢
    WP (invokerCall inv #(GoInterface.ok ctx) #method
        #(interface.mkOk (go.GoType.PointerType Req.ty) #inp : GoInterface)
        #(interface.mkOk (go.GoType.PointerType Rep.ty) #out : GoInterface) #conn #opts)
      {{ v, R ∗ ∃ err : GoInterface, ⌜v = #err ∧ err ≠ GoInterface.nil⌝ }} := by
  iintro ⟨#Hinv, Hpre⟩
  iunfold grpcInvokerOk at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  iapply Hinv $$ %method %Req %Rep %hq %hp %Spec %m %Φ %Ψe %ctx %cd %om %inp %out %opts %vs %ps %R Hpre
  inext
  iintro %err ⟨HR, -, -, Ho⟩
  iframe HR
  iexists err
  icases Ho with (⟨-, %m', Hr, -, -⟩ | He)
  · iexfalso
    iapply (hbad out m') $$ Hr
  · ihave He := grpcAttemptErr_arm method addrs Rep out Ψe err $$ He
    iunfold grpcAttemptErrArm at He
    icases He with ⟨%hne, -⟩
    ipureintro
    exact ⟨rfl, hne.1⟩

end generic

section put
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`PutResponse`'s lying model**: `pbPutResponse`'s sender, buffers and type; a received reply is `False`. -/
def badPutRep : ProtoMsgT GF := lieMsg pbPutResponse (fun m => m) pbPutRespC putRespToM

/-- **grpc may use it for a reply.** -/
theorem badPutRep_ok : grpcRepOk (badPutRep (GF := GF)) :=
  .inr (lieMsg_codecOk pbPutRespC_codecOk_linked pbPutRespC_ownedOk_linked pbPutRespC_marshalFailOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbPutResponse_codecAt))

/-- **A handler that meets `Spec` with the honest reply model meets it with the lying one** (only `send` is read). -/
theorem run_bad {Req : ProtoMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc)
    (Spec : GrpcMd → Req.M → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF) :
    grpcRunOkMd (Req := Req) (Rep := (pbPutResponseT (GF := GF)).toProtoMsg) mh srv ics Spec ⊢
    grpcRunOkMd (Req := Req) (Rep := (badPutRep (GF := GF)).toProtoMsg) mh srv ics Spec := .rfl

/-- **The server's side**: a server whose one registration of `name` is met at the honest models serves the entry at
the lying reply wire part. -/
theorem serves_bad (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (Req : ProtoMsgT GF) (hq : grpcReqOk Req)
    (Spec : GrpcMd → Req.M → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF)
    (hn : name ∉ sregs.map Prod.fst) :
    (□ ∀ (mh : GoFunc) (srv : GoInterface), ⌜(name, mh, srv) ∈ regs⌝ -∗
      grpcRunOkMd (Req := Req.toProtoMsg) (Rep := (pbPutResponseT (GF := GF)).toProtoMsg) #mh srv ics Spec) ⊢
    grpcServesEnt ics sics regs sregs name
      (.unary ⟨Req.toProtoMsg.wire, (badPutRep (GF := GF)).toProtoMsg.wire, Spec, false⟩) := by
  iintro #H
  unfold grpcServesEnt
  isplitr
  · ipureintro; exact hn
  iintro %mh %srv %hin
  iexists Req, badPutRep, Spec, false
  isplitr
  · ipureintro; exact ⟨hq, badPutRep_ok, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iapply (run_bad #mh srv ics Spec)
  iapply H $$ %mh %srv %hin

/-- **The client's side, from grpc's axiom**: on a connection with no interceptor, a `Put` whose table entry has the
lying reply wire part never returns `nil`. -/
theorem invoke_put_never_nil [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions]
    (conn : Loc) (addrs : List GoString) (dopts : List GoInterface) (Ok : IProp GF → Prop) (method : GoString)
    (Spec : GrpcSpecMd (pbPutRequestT (GF := GF)).toProtoMsg (badPutRep (GF := GF)).toProtoMsg)
    (m : (pbPutRequestT (GF := GF)).M) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (inp out : Loc) (opts : GoSlice) (vs : List GoInterface) (ps : List Loc) (R : IProp GF)
    (hv : ∀ v ∈ dopts ++ vs, grpcOptOk ps v) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConn conn addrs [] dopts Ok ∗
      opts ↦*□ vs ∗ ⌜Ok R⌝ ∗ R ∗ isGrpcRpcsMd addrs method Spec ∗ metadata.outMD ctx om ∗
      ▷ (∀ md, grpcAttemptMd conn om md -∗ Spec md m Φ Ψe) ∗ ctxOk ctx cd ∗
      (pbPutRequestT (GF := GF)).send inp m ∗ ⌜(pbPutRequestT (GF := GF)).wireLen m < grpcMsgMax⌝ ∗
      (badPutRep (GF := GF)).own out ∗ ([∗list] p ∈ ps, grpcPeerBuf p) ⊢
    WP (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method))
      (Val #(interface.mkOk (go.GoType.PointerType (pbPutRequestT (GF := GF)).ty) #inp : GoInterface)))
      (Val #(interface.mkOk (go.GoType.PointerType (badPutRep (GF := GF)).ty) #out : GoInterface)))
      (Val #opts)) {{ v, R ∗ ∃ err : GoInterface, ⌜v = #err ∧ err ≠ GoInterface.nil⌝ }} := by
  iintro ⟨#Hi, #Hc, #Hopts, %hR, HR, #Hrpc, Hom, HS, Hctx, Hs, %hw, Hown, Hps⟩
  iapply (grpc.ClientConn.Invoke.wp_proof conn addrs [] dopts Ok (GoInterface.ok ctx) method _ _ opts vs R
    (fun v => iprop(∃ err : GoInterface, ⌜v = #err ∧ err ≠ GoInterface.nil⌝)))
  iframe Hi Hc Hopts HR
  isplitr
  · ipureintro; exact hR
  iintro %inv %opts' #Hinv #Hopts'
  unfold chainWP
  iintro HR
  iapply (invoker_never_nil conn addrs Ok inv method pbPutRequestT badPutRep pbPutRequestT_ok badPutRep_ok
    (fun l m => .rfl) Spec m Φ Ψe ctx cd om inp out opts' (dopts ++ vs) ps R)
  iframe Hinv Hrpc Hopts' HR Hom HS Hctx Hs Hown Hps
  ipureintro
  exact ⟨hR, hw, hv⟩

end put

#print axioms badPutRep_ok
#print axioms serves_bad
#print axioms bounded_send_false
#print axioms invoke_put_never_nil
#print axioms pbPutRequestT_ok
#print axioms pbPutResponseT_ok

end axiomcx.grpccodecok
end EtcdGrove
end Perennial
