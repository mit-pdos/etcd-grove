/-
Package `replica`: the recorder's `Consensus` methods and their generated handlers over the main
tree's gRPC (quepaxa-plain plan §8 step 5, "handlers"; unused until the switch, which retires
`Handlers.lean`'s and `Fetch.lean`'s `handlerOk`s over `Hyp.lean`'s vocabulary):

* each method of the recorder's `GRPCConnection` meets its table spec (`espSpecH`, `fetchSpecH`,
  `informSpecH`, `Proto.lean`) as a service method (`grpcHandlerOkMd`): it reads the decoded
  request (`Req.recv`, shared: the methods never write it), and replies with a shared message
  (`Rep.send`);
* each generated handler `_Consensus_*_Handler` on the connection meets it as a run (`grpcRunOkMd`,
  no interceptor: `grpc.NewServer()` with no options), by `wp_unaryHandlerOwnMdC`
  (`UnaryHandler.lean`).
-/
module

public import QuePaxa.Proof.raxos.Replica.Serve
public import QuePaxa.Proof.raxos.Proto
public import QuePaxa.Proof.raxos.Replica.UnaryHandler
public import QuePaxa.Proof.raxos.Replica.ReplySize
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

set_option goose.wp.extras true

theorem rrIn_of_rrOk (rr : RR) (h : rrOk rr) : rrIn rr :=
  ⟨h.1, fun p hp => ⟨(h.2.1 p hp).1, (h.2.1 p hp).2.1, (h.2.1 p hp).2.2.1⟩,
    fun p hp => ⟨(h.2.2 p hp).1, (h.2.2 p hp).2.1, (h.2.2 p hp).2.2.1⟩⟩

/-! None of the three replies is a KV response (`srvOutOk_other`). -/

theorem pbRecorderResponseT_notKv : ¬ kvRespTy (pbRecorderResponseT (GF := GF)).ty := by
  simp [kvRespTy, pbRecorderResponseT, RecorderResponse.ty, go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty, go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty]

theorem pbDecideResponseT_notKv : ¬ kvRespTy (pbDecideResponseT (GF := GF)).ty := by
  simp [kvRespTy, pbDecideResponseT, DecideResponse.ty, go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty, go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty]

theorem pbEmptyT_notKv : ¬ kvRespTy (pbEmptyT (GF := GF)).ty := by
  simp [kvRespTy, pbEmptyT, Empty.ty, go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty, go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse.ty,
    go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse.ty]

/-- **`GRPCConnection.ESP` meets `/Consensus/ESP`'s spec at recorder `k`** (any resource `S`). -/
theorem esp_handlerOkG (γ : QNames) (k : Nat) (gc re : Loc) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcHandlerOkMd (Req := (pbProposerMessageT (GF := GF)).toProtoMsg)
      (Rep := (pbRecorderResponseT (GF := GF)).toProtoMsg)
      (gc @!! go.GoType.PointerType GRPCConnection.ty @!! go!"ESP") S (espSpecH γ k) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, -, HSpec⟩
  iunfold espSpecH at HSpec
  iunfold espSpecT at HSpec
  icases HSpec with ⟨%Hok, Hfacts, HΦ⟩
  ihave #Hre' := Hre
  iunfold isRecorder at Hre'
  icases Hre' with ⟨%cb, %γs, %ch, %γc, %mu, -, -, -, -, -, -, -, #Hinv, -⟩
  ihave Hr' := pbProposerMessageT_recv_view r m $$ Hr
  iapply wp_fupd
  iapply GRPCConnection.ESP.wp_proof γ k gc re r m (GoInterface.ok ci) $$ [$Hpkg $Hgc $Hre $Hr' $Hfacts]
  · ipureintro; exact Hok
  inext
  iintro %resp %err ⟨%Herr, %rr, Hrr, Hrep⟩
  subst Herr
  iunfold espReply at Hrep
  icases Hrep with ⟨%Hrok, #Hcase⟩
  imodintro
  iapply HΨ
  iframe HS
  isplitl [HΦ Hrr]
  · iintro -
    iexists rr
    isplitl [Hrr]
    · iexact Hrr
    ispecialize HΦ $$ %rr
    iapply HΦ
    isplitr
    · ipureintro; exact Hrok
    iexact Hcase
  isplitr
  · iapply handlerErrOut_nil
  · iapply (srvOutOk_other (pbRecorderResponseT (GF := GF)).ty _ _ pbRecorderResponseT_notKv)
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil

/-- **`GRPCConnection.FetchBatches` meets `/Consensus/FetchBatches`' spec** (any resource `S`). -/
theorem fetch_handlerOkG (γ : QNames) (k : Nat) (gc re : Loc) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcHandlerOkMd (Req := (pbDecideRequestT (GF := GF)).toProtoMsg)
      (Rep := (pbDecideResponseT (GF := GF)).toProtoMsg)
      (gc @!! go.GoType.PointerType GRPCConnection.ty @!! go!"FetchBatches") S (fetchSpecH γ) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, -, HSpec⟩
  iunfold fetchSpecH at HSpec
  iunfold fetchSpecT at HSpec
  icases HSpec with ⟨%Hok, %Hidl, HΦ⟩
  ihave Hr' := pbDecideRequestT_recv_view r m $$ Hr
  iapply wp_fupd
  iapply GRPCConnection.FetchBatches.wp_proof γ k gc re r m (GoInterface.ok ci) $$ [$Hpkg $Hgc $Hre $Hr']
  inext
  iintro %resp %err ⟨%Herr, %x, %qs, %bs, Hx, %Hlit, #Hqs, #Hbs, %Hfit, %Hbl, #Hregs⟩
  subst Herr
  ihave %Hsz := fetchReply_wire γ bs (by omega) $$ Hregs
  imod pbDecideResponseT_send_intro resp x qs bs Hlit Hsz $$ [$Hpkg $Hx $Hqs $Hbs] with #Hsend
  imodintro
  iapply HΨ
  iframe HS
  isplitl [HΦ]
  · iintro -
    iexists bs
    isplitr
    · iexact Hsend
    iapply HΦ
    iframe #
    ipureintro; exact Hfit
  isplitr
  · iapply handlerErrOut_nil
  · iapply (srvOutOk_other (pbDecideResponseT (GF := GF)).ty _ _ pbDecideResponseT_notKv)
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil

/-- **`GRPCConnection.InformDecision` meets `/Consensus/InformDecision`'s spec** (any resource
`S`). -/
theorem inform_handlerOkG (γ : QNames) (k : Nat) (gc re : Loc) (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcHandlerOkMd (Req := (pbDecisionsT (GF := GF)).toProtoMsg)
      (Rep := (pbEmptyT (GF := GF)).toProtoMsg)
      (gc @!! go.GoType.PointerType GRPCConnection.ty @!! go!"InformDecision") S (informSpecH γ) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, -, HSpec⟩
  iunfold informSpecH at HSpec
  iunfold informSpecT at HSpec
  icases HSpec with ⟨%Hok, %Hdlen, Hds, HΦ⟩
  ihave Hr' := pbDecisionsT_recv_view r m $$ Hr
  iapply GRPCConnection.InformDecision.wp_proof γ k gc re r m (GoInterface.ok ci)
    $$ [$Hpkg $Hgc $Hre $Hr' $Hds]
  · ipureintro; exact ⟨Hok, Hdlen⟩
  inext
  iintro %resp %err ⟨%Herr, #He⟩
  subst Herr
  iapply HΨ
  iframe HS
  isplitl [HΦ]
  · iintro -
    iexists ()
    iframe #
    iexact HΦ
  isplitr
  · iapply handlerErrOut_nil
  · iapply (srvOutOk_other (pbEmptyT (GF := GF)).ty _ _ pbEmptyT_notKv)
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil

/-- **Every reply `Consensus`' table lets a handler send fits** (`grpcRepliesBounded`, what `Serve`'s
token asks: plan §8 F8): the registered reply models' `send` carry the size (the interface laws
`pbRecorderResponseT_send_wire`, `pbDecideResponseT_send_wire`; `Empty` encodes to nothing). -/
theorem consensusSvc_repliesBounded (γ : QNames) (r : Int) :
    ⊢ grpcRepliesBounded (consensusSvc (G := hG.goose_globalGS) γ r) := by
  unfold grpcRepliesBounded
  iintro !> %name %ent %he
  by_cases h1 : name = espName
  · subst h1; rw [consensusSvc_esp] at he; cases he
    iintro %Rep %hRt
    obtain ⟨hR, hty⟩ := hRt
    rw [hty] at hR
    obtain rfl : Rep = pbRecorderResponseT (GF := GF) :=
      (Option.some.inj ((pbRecorderResponseT_repReg (GF := GF)).symm.trans hR)).symm
    iintro !> %l %m Hs
    ihave %h := pbRecorderResponseT_send_wire l m $$ Hs
    ipureintro; simpa [pbRecorderResponseT, grpcMsgMax] using h
  by_cases h2 : name = fetchName
  · subst h2; rw [consensusSvc_fetch] at he; cases he
    iintro %Rep %hRt
    obtain ⟨hR, hty⟩ := hRt
    rw [hty] at hR
    obtain rfl : Rep = pbDecideResponseT (GF := GF) :=
      (Option.some.inj ((pbDecideResponseT_repReg (GF := GF)).symm.trans hR)).symm
    iintro !> %l %m Hs
    ihave %h := pbDecideResponseT_send_wire l m $$ Hs
    ipureintro; simpa [pbDecideResponseT, grpcMsgMax] using h
  by_cases h3 : name = informName
  · subst h3; rw [consensusSvc_inform] at he; cases he
    iintro %Rep %hRt
    obtain ⟨hR, hty⟩ := hRt
    rw [hty] at hR
    obtain rfl : Rep = pbEmptyT (GF := GF) :=
      (Option.some.inj ((pbEmptyT_repReg (GF := GF)).symm.trans hR)).symm
    iintro !> %l %m -
    ipureintro; simp [pbEmptyT, encEmpty, grpcMsgMax]
  exfalso
  unfold consensusSvc at he
  simp [h1, h2, h3] at he

/-- `*GRPCConnection` implements `ConsensusServer` (a method-set fact). -/
theorem conn_isConsensusServer :
    go.typeSetContains (go.GoType.PointerType GRPCConnection.ty) ConsensusServer.ty = true := by
  go_type_set

/-- **The generated `ESP` handler on recorder `k`'s connection meets `/Consensus/ESP`'s spec as a run**
(no interceptors). -/
theorem esp_runOkG (γ : QNames) (k : Nat) (gc re : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcRunOkMd (Req := (pbProposerMessageT (GF := GF)).toProtoMsg)
      (Rep := (pbRecorderResponseT (GF := GF)).toProtoMsg)
      #(functions _Consensus_ESP_Handler []) (connIface gc) [] (espSpecH γ k) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  ihave #Hh := esp_handlerOkG γ k gc re iprop((True : IProp GF) ∗ [∗list] R ∈ ([] : List (IProp GF)), R)
    $$ [$Hpkg $Hgc $Hre]
  ihave #Hh' := grpcHandlerOkMd_own _ _ _ $$ Hh
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, #Hctx, #Hrc, Hd, #Hch, HSpec⟩ HΨ
  iapply (wp_unaryHandlerOwnMdC (V := ProposerMessage) (pkg := pkg_id.raxos.replica.src)
    _Consensus_ESP_Handler ConsensusServer.ty ProposerMessage.ty RecorderResponse.ty go!"ESP"
    go!"/Consensus/ESP" (by decide) (pbProposerMessageT (GF := GF)).toProtoMsg
    (pbRecorderResponseT (GF := GF)).toProtoMsg (espSpecH γ k)
    ⟨go.GoType.PointerType GRPCConnection.ty, #gc⟩ iprop(True) [] [] (fun _ => iprop(True))
    m Φ Ψe ci cd dec ui rfl rfl conn_isConsensusServer) $$ [HSpec Hd]
  · isplitr
    · iexact Hpkg
    isplitr
    · iintro !> %l Hl
      simp only [pbProposerMessageT]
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

/-- **The generated `FetchBatches` handler meets its spec as a run** (no interceptors). -/
theorem fetch_runOkG (γ : QNames) (k : Nat) (gc re : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcRunOkMd (Req := (pbDecideRequestT (GF := GF)).toProtoMsg)
      (Rep := (pbDecideResponseT (GF := GF)).toProtoMsg)
      #(functions _Consensus_FetchBatches_Handler []) (connIface gc) [] (fetchSpecH γ) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  ihave #Hh := fetch_handlerOkG γ k gc re iprop((True : IProp GF) ∗ [∗list] R ∈ ([] : List (IProp GF)), R)
    $$ [$Hpkg $Hgc $Hre]
  ihave #Hh' := grpcHandlerOkMd_own _ _ _ $$ Hh
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, #Hctx, #Hrc, Hd, #Hch, HSpec⟩ HΨ
  iapply (wp_unaryHandlerOwnMdC (V := DecideRequest) (pkg := pkg_id.raxos.replica.src)
    _Consensus_FetchBatches_Handler ConsensusServer.ty DecideRequest.ty DecideResponse.ty
    go!"FetchBatches" go!"/Consensus/FetchBatches" (by decide) (pbDecideRequestT (GF := GF)).toProtoMsg
    (pbDecideResponseT (GF := GF)).toProtoMsg (fetchSpecH γ)
    ⟨go.GoType.PointerType GRPCConnection.ty, #gc⟩ iprop(True) [] [] (fun _ => iprop(True))
    m Φ Ψe ci cd dec ui rfl rfl conn_isConsensusServer) $$ [HSpec Hd]
  · isplitr
    · iexact Hpkg
    isplitr
    · iintro !> %l Hl
      simp only [pbDecideRequestT]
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

/-- **The generated `InformDecision` handler meets its spec as a run** (no interceptors). -/
theorem inform_runOkG (γ : QNames) (k : Nat) (gc re : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcRunOkMd (Req := (pbDecisionsT (GF := GF)).toProtoMsg)
      (Rep := (pbEmptyT (GF := GF)).toProtoMsg)
      #(functions _Consensus_InformDecision_Handler []) (connIface gc) [] (informSpecH γ) := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  ihave #Hh := inform_handlerOkG γ k gc re iprop((True : IProp GF) ∗ [∗list] R ∈ ([] : List (IProp GF)), R)
    $$ [$Hpkg $Hgc $Hre]
  ihave #Hh' := grpcHandlerOkMd_own _ _ _ $$ Hh
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, #Hctx, #Hrc, Hd, #Hch, HSpec⟩ HΨ
  iapply (wp_unaryHandlerOwnMdC (V := Decisions) (pkg := pkg_id.raxos.replica.src)
    _Consensus_InformDecision_Handler ConsensusServer.ty Decisions.ty raxos.replica.src.Empty.ty
    go!"InformDecision" go!"/Consensus/InformDecision" (by decide) (pbDecisionsT (GF := GF)).toProtoMsg
    (pbEmptyT (GF := GF)).toProtoMsg (informSpecH γ)
    ⟨go.GoType.PointerType GRPCConnection.ty, #gc⟩ iprop(True) [] [] (fun _ => iprop(True))
    m Φ Ψe ci cd dec ui rfl rfl conn_isConsensusServer) $$ [HSpec Hd]
  · isplitr
    · iexact Hpkg
    isplitr
    · iintro !> %l Hl
      simp only [pbDecisionsT]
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

end proof

end Perennial.raxos
