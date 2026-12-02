/-
Package `proposer`: the recorders' gRPC client stubs over the main tree's gRPC (`consensus_grpc.pb.go`'s
`consensusClient.ESP`, `.FetchBatches`, `.InformDecision`), each one `cc.Invoke` on a connection to
recorder `r` (`recConn`, `Proto.lean`) with no interceptor, over the main tree's `ClientConn.Invoke`
(`hyp.GrpcSpecs`) and the registered message models (`replica/src/PerTypeConsensus.lean`): one attempt
under `grpcInvokerOk` (quepaxa-plain plan §8 step 5, "client stubs").

The request is the caller's shared message (`*Send`: the proposer builds it as a literal and never
writes it after), with its encoding below `grpcMsgMax`; the reply is the decoded message, shared
(`Rep.recv`; `ESP`'s with its runtime fields owned, `Rep.recvOwn`, made a read-only whole struct for the
proposer's copy). Any error is returned as is, the reply `nil`.
-/
module

public import Dsverify.Proof.raxos.Wire
public import Dsverify.Proof.raxos.Proposer.Strings
public import Dsverify.Proof.raxos.Cons.Short
public import Proof.context.LibKeysChain
public import Dsverify.Proof.raxos.Proto

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove
open Perennial.raxos.pure Perennial.raxos.msg
open models_lab.pbcodec (PbCodec)
open raxos.replica.src

namespace prop

section short
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

attribute [local instance] HeapGS.goose_globalGS

/-- `init_short` at the heap's invariants. -/
theorem prop_init_len (γ : QNames) (i me : Int) (ids : List GoString) (lead : Bool) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ (.init i me ids lead) ={⊤}=∗ ⌜ids.length ≤ 50⌝ := by
  iintro #Hinv H
  imod (init_short γ ⊤ CoPset.subseteq_top i me ids lead) $$ Hinv H with ⟨%h, -⟩
  imodintro; ipureintro; exact h

/-- `decideds_idsShort` at the heap's invariants. -/
theorem prop_decideds_idsShort (γ : QNames) (ds : List DSlot) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗
      ([∗list] d ∈ ds, decided γ d.index d.ids) ={⊤}=∗ ⌜∀ d ∈ ds, idsShort d.ids⌝ := by
  iintro #Hinv H
  iapply (decideds_idsShort γ ⊤ CoPset.subseteq_top ds) $$ Hinv H

/-- **F7: an ESP request fits** (`grpcMsgMax`): its proposal's value was sent (short ids, F4/F2),
its batches (at most 50) are registered (F3), its decided slots decided (F4/F2), at most as many as
there are tickets (F6). -/
theorem prop_pm_wire (γ : QNames) (sender index s me prio pid tid : Int) (ids : List GoString)
    (bs : List Batch) (ds : List DSlot) (hb : bs.length ≤ 50) (hd : ds.length ≤ tickets.length) :
    ⊢@{IProp GF} inv consN (consInv γ) -∗ evIn γ (.send index me s ⟨prio, pid, tid, ids⟩) -∗
      ([∗list] b ∈ bs, batchReg γ b.id b) -∗ ([∗list] d ∈ ds, decided γ d.index d.ids) ={⊤}=∗
      ⌜(encPM ⟨sender, index, some ⟨prio, pid, tid, ids, bs⟩, s, ds⟩).length < 2 ^ 32 ∧
        ∀ x ∈ ids, strOk x⌝ := by
  iintro #Hinv Hs Hb Hd
  imod (sent_short γ ⊤ CoPset.subseteq_top index me s ⟨prio, pid, tid, ids⟩) $$ Hinv Hs
    with ⟨%h1, Hr⟩
  ihave %h2 := regs_short γ ids $$ Hr
  ihave %h5 := regs_strOk γ ids $$ Hr
  ihave %h3 := bregs_short γ bs $$ Hb
  imod (decideds_idsShort γ ⊤ CoPset.subseteq_top ds) $$ Hinv Hd with %h4
  imodintro; ipureintro
  have ht := consLemmas.tickets_length_lt
  refine ⟨encPM_len _ ?_ (by simp only; omega) h4, h5⟩
  intro p hp
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨⟨h1, h2⟩, hb, h3⟩

end short

section esp
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

attribute [local instance] hyp.qpCodec

variable [gsp : hyp.GrpcSpecs GF]

/-- What an ESP call to recorder `r` for the request `m` returns on success. -/
def espPost (γ : QNames) (r : Nat) (m : PM) (rr : RR) : IProp GF :=
  iprop(⌜rrOk rr⌝ ∗ (⌜rr = rrNotFound⌝ ∨
    ∃ p st, ⌜m.p = some p ∧ rr = rrOf st⌝ ∗ evIn γ (.record (r : Int) m.index m.s p.val st)))

/-- **An attempt's outcome** (`grpcInvokerOk`'s post, at the trivial resource and no peer buffer). -/
def invokeOut (method : GoString) (addrs : List GoString) (Rep : ProtoMsgT GF) (out : Loc)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m' : Rep.M, Rep.recv out m' ∗ Rep.recvOwn out m' ∗ Φ m') ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
      go_etcd_io.etcd.cache.v3.errCellOk err ∗ Rep.own out ∗ notLearnerErr err ∗
      (⌜go_etcd_io.etcd.cache.v3.hasGRPCStatus err⌝ ∨ eofIs err) ∗
      ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
      ⌜(kvMethod method ∧ ∀ a ∈ addrs, noRefusalAt a) →
        d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝ ∗
      (isGrpcRpcsNR addrs method -∗ ⌜d ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝) ∗
      (⌜d ∈ handlerDescs⌝ -∗ Ψe d)))

/-- **`Invoke` on a connection with no interceptor** (the gRPC driver's `plain_Invoke`): one attempt,
under the attempt contract (`grpcInvokerOk`) at the trivial resource. -/
theorem qp_Invoke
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
  iapply (gsp.Invoke conn addrs [] [] anyRes (GoInterface.ok ctx) method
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
  iexact Hout

/-- The stubs' call options: none. -/
theorem nil_opts : ⊢@{IProp GF} slice.nil ↦*□ ([] : List GoInterface) := by
  iapply ownSlice_nil

set_option maxHeartbeats 800000 in
/-- `c.ESP(ctx, in)` on recorder `r`'s client: the reply (read-only, the whole struct: `repRRc`, from
the decoded reply and its runtime fields the caller owns, `pbRecorderResponseT.recvOwn`) of the
recorder's `record` event for the request, or the not-found reply; or an error. -/
theorem wp_ESP (γ : QNames) (r : Nat) (l cc : Loc) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ml : Loc) (m : PM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        l ↦□ (consensusClient.mk
          (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
        recConn γ r cc ∗ ctxOk ctx cd ∗ metadata.outMD ctx none ∗
        pmSend ml m ∗ ⌜(encPM m).length < grpcMsgMax⌝ ∗ ⌜pmOk m⌝ ∗ pmFacts γ m }}
      (App (App (App (Val (l @!! go.GoType.PointerType consensusClient.ty @!! go!"ESP"))
        (Val #(interface.ok ctx))) (Val #ml)) (Val #slice.nil))
    {{ (out : Loc) (err : GoInterface), RET (PairV #out #err);
        (⌜err = interface.nil⌝ ∗ ∃ rr, repRRc out rr ∗ espPost γ r m rr) ∨
        ⌜err ≠ interface.nil ∧ out = null⌝ }} := by
  wp_start as ⟨#Hl, #Hcc, #Hctx, #Hom, #Hsend, %Hw, %Hok, #Hfacts⟩
  iStructNamed Hl
  iunfold recConn at Hcc
  icases Hcc with ⟨#Hc, #He, -, -⟩
  ihave #Hopts := nil_opts (GF := GF)
  ihave #Hgp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave Hsend' : (pbProposerMessageT (GF := GF)).send ml m $$ []
  · simp only [pbProposerMessageT]; iexact Hsend
  ihave #Hrpc : isGrpcRpcsMd [recAddr r] espName (espSpecH γ r) $$ []
  · iexact He
  ihave Hspec : ▷ (∀ md, grpcAttemptMd cc none md -∗
      espSpecH γ r md m (fun rr => espPost γ r m rr) (fun _ => iprop(True))) $$ []
  · inext
    iintro %md -
    unfold espSpecH espSpecT
    iframe #
    isplitr
    · ipureintro; exact Hok
    iintro %rr Hrr
    unfold espPost
    iexact Hrr
  wp_auto
  ihave Hown : (pbRecorderResponseT (GF := GF)).own «$r0_ptr» $$ [«$r0»]
  · simp only [pbRecorderResponseT]; iexists _; iexact «$r0»
  wp_apply qp_Invoke cc [recAddr r] espName pbProposerMessageT pbRecorderResponseT
    pbProposerMessageT_reqReg pbRecorderResponseT_repReg (espSpecH γ r) m
    (fun rr => espPost γ r m rr) (fun _ => iprop(True)) ctx cd none ml «$r0_ptr» slice.nil []
    ProposerMessage.ty RecorderResponse.ty rfl rfl $$ [Hspec Hown Hsend'] as %err ⟨-, Hres⟩
  · iframe; iframe #
    ipureintro; first | exact ⟨Hw, fun v hv => by cases hv⟩ | exact Hw | (intro v hv; cases hv)
  iunfold invokeOut at Hres
  icases Hres with (⟨%He, %rr, #Hrr, Hro, Hpost⟩ | ⟨⟨%Hne, -⟩, -⟩)
  · subst He
    imod (rrRecv_copy (GF := GF) «$r0_ptr» rr) $$ [Hrr Hro] with Hc
    · isplitl []
      · iapply (show (pbRecorderResponseT (GF := GF)).recv «$r0_ptr» rr ⊢ rrRecv «$r0_ptr» rr from .rfl)
        iexact Hrr
      · iapply (show (pbRecorderResponseT (GF := GF)).recvOwn «$r0_ptr» rr ⊢ rrRtOwn «$r0_ptr» from .rfl)
        iexact Hro
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists rr
    iframe Hc
    iexact Hpost
  · rcases err with e | _
    · wp_auto
      iapply HΦ
      iright
      ipureintro; exact ⟨Hne, rfl⟩
    · exact absurd rfl Hne

set_option maxHeartbeats 800000 in
/-- `c.FetchBatches(ctx, in)` on recorder `r`'s client: registered batches (shared), or an error. -/
theorem wp_FetchBatches (γ : QNames) (r : Nat) (l cc : Loc) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ml : Loc) (ids : List GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        l ↦□ (consensusClient.mk
          (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
        recConn γ r cc ∗ ctxOk ctx cd ∗ metadata.outMD ctx none ∗
        dReqSend ml ids ∗ ⌜(encDReq ids).length < grpcMsgMax⌝ ∗ ⌜∀ s ∈ ids, strOk s⌝ ∗
        ⌜ids.length ≤ 50⌝ }}
      (App (App (App (Val (l @!! go.GoType.PointerType consensusClient.ty @!! go!"FetchBatches"))
        (Val #(interface.ok ctx))) (Val #ml)) (Val #slice.nil))
    {{ (out : Loc) (err : GoInterface), RET (PairV #out #err);
        (⌜err = interface.nil⌝ ∗ ∃ bs, repDResp out .discard bs ∗ ⌜∀ b ∈ bs, batchFit b⌝ ∗
          [∗list] b ∈ bs, batchReg γ b.id b) ∨
        ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Hl, #Hcc, #Hctx, #Hom, #Hsend, %Hw, %Hok, %Hidl⟩
  iStructNamed Hl
  iunfold recConn at Hcc
  icases Hcc with ⟨#Hc, -, #He, -⟩
  ihave #Hopts := nil_opts (GF := GF)
  ihave #Hgp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave Hsend' : (pbDecideRequestT (GF := GF)).send ml ids $$ []
  · simp only [pbDecideRequestT]; iexact Hsend
  ihave #Hrpc : isGrpcRpcsMd [recAddr r] fetchName (fetchSpecH γ) $$ []
  · iexact He
  ihave Hspec : ▷ (∀ md, grpcAttemptMd cc none md -∗
      fetchSpecH γ md ids
        (fun (bs : List Batch) => iprop(⌜∀ b ∈ bs, batchFit b⌝ ∗ [∗list] b ∈ bs, batchReg γ b.id b))
        (fun _ => iprop(True))) $$ []
  · inext
    iintro %md -
    unfold fetchSpecH fetchSpecT
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hidl
    iintro %bs Hbs
    iexact Hbs
  wp_auto
  ihave Hown : (pbDecideResponseT (GF := GF)).own «$r0_ptr» $$ [«$r0»]
  · simp only [pbDecideResponseT]; iexists _; iexact «$r0»
  wp_apply qp_Invoke cc [recAddr r] fetchName pbDecideRequestT pbDecideResponseT
    pbDecideRequestT_reqReg pbDecideResponseT_repReg (fetchSpecH γ) ids
    (fun (bs : List Batch) => iprop(⌜∀ b ∈ bs, batchFit b⌝ ∗ [∗list] b ∈ bs, batchReg γ b.id b))
    (fun _ => iprop(True)) ctx cd none ml «$r0_ptr» slice.nil []
    DecideRequest.ty DecideResponse.ty rfl rfl $$ [Hspec Hown Hsend'] as %err ⟨-, Hres⟩
  · iframe; iframe #
    ipureintro; first | exact ⟨Hw, fun v hv => by cases hv⟩ | exact Hw | (intro v hv; cases hv)
  iunfold invokeOut at Hres
  icases Hres with (⟨%He, %bs, #Hbs, -, Hpost⟩ | ⟨⟨%Hne, -⟩, -⟩)
  · subst He
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists bs
    isplitr
    · simp only [pbDecideResponseT]; iexact Hbs
    iexact Hpost
  · rcases err with e | _
    · wp_auto
      iapply HΦ
      iright
      ipureintro; exact Hne
    · exact absurd rfl Hne

set_option maxHeartbeats 800000 in
/-- `c.InformDecision(ctx, in)` on recorder `r`'s client, for decided slots. -/
theorem wp_InformDecision (γ : QNames) (r : Nat) (l cc : Loc) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (ml : Loc) (ds : List DSlot) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        l ↦□ (consensusClient.mk
          (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
        recConn γ r cc ∗ ctxOk ctx cd ∗ metadata.outMD ctx none ∗
        decsSend ml ds ∗ ⌜(encDecs ds).length < grpcMsgMax⌝ ∗ ⌜∀ d ∈ ds, dslotOk d⌝ ∗
        ⌜ds.length ≤ tickets.length⌝ ∗ ([∗list] d ∈ ds, decided γ d.index d.ids) }}
      (App (App (App (Val (l @!! go.GoType.PointerType consensusClient.ty @!! go!"InformDecision"))
        (Val #(interface.ok ctx))) (Val #ml)) (Val #slice.nil))
    {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); True }} := by
  wp_start as ⟨#Hl, #Hcc, #Hctx, #Hom, #Hsend, %Hw, %Hok, %Hdlen, Hds⟩
  iStructNamed Hl
  iunfold recConn at Hcc
  icases Hcc with ⟨#Hc, -, -, #He⟩
  ihave #Hopts := nil_opts (GF := GF)
  ihave #Hgp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave Hsend' : (pbDecisionsT (GF := GF)).send ml ds $$ []
  · simp only [pbDecisionsT]; iexact Hsend
  ihave #Hrpc : isGrpcRpcsMd [recAddr r] informName (informSpecH γ) $$ []
  · iexact He
  ihave Hspec : ▷ (∀ md, grpcAttemptMd cc none md -∗
      informSpecH γ md ds (fun _ => iprop(True)) (fun _ => iprop(True))) $$ [Hds]
  · inext
    iintro %md -
    unfold informSpecH informSpecT
    iframe Hds
    isplitr
    · ipureintro; exact Hok
    ipureintro; exact Hdlen
  wp_auto
  ihave Hown : (pbEmptyT (GF := GF)).own «$r0_ptr» $$ [«$r0»]
  · simp only [pbEmptyT]; iexists _; iexact «$r0»
  wp_apply qp_Invoke cc [recAddr r] informName pbDecisionsT pbEmptyT
    pbDecisionsT_reqReg pbEmptyT_repReg (informSpecH γ) ds
    (fun _ => iprop(True)) (fun _ => iprop(True)) ctx cd none ml «$r0_ptr» slice.nil []
    Decisions.ty raxos.replica.src.Empty.ty rfl rfl $$ [Hspec Hown Hsend'] as %err ⟨-, Hres⟩
  · iframe; iframe #
    ipureintro; first | exact ⟨Hw, fun v hv => by cases hv⟩ | exact Hw | (intro v hv; cases hv)
  iunfold invokeOut at Hres
  icases Hres with (⟨%He, -⟩ | ⟨⟨%Hne, -⟩, -⟩)
  · subst He
    wp_auto
    iapply HΦ; itrivial
  · rcases err with e | _
    · wp_auto
      iapply HΦ; itrivial
    · exact absurd rfl Hne

end esp

end prop

end Perennial.raxos
