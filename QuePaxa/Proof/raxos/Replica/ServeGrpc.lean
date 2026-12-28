/-
Package `replica`: the recorder's gRPC server over the main tree's gRPC (quepaxa-plain plan §8 step 5,
"server and serve loop"; unused until the switch, which retires `Serve.lean`'s `descOk`,
`wp_RegisterConsensusServer`, `wp_serve` and `wp_Recorder_NetworkInit` over `Hyp.lean`'s vocabulary):

* the package fact `srcState` gives the descriptor `Consensus_ServiceDesc` as `RegisterService` reads it
  (`grpcDescIs`: its three methods with their generated handlers, no streams);
* the registrations of `RegisterConsensusServer` on recorder `k`'s connection serve recorder `k`'s table
  (`grpcServes (consensusSvc γ k)`, from the handlers' runs, `HandlersGrpc.lean`);
* `serve` makes a server (`grpc.NewServer()`, no options), registers the service, listens at its wildcard
  `recLis k` (`Listen`'s atomic update from `grpcLisAt`: `grpc_listen_lis_au`) and serves on the
  listener with `Serve`'s wildcard token (`grpcServeTokOn`: the open listener at the wildcard,
  `netListenerOpenOn_of_listen`; the replies bounded, `consensus_serves`; every address the
  wildcard takes serving the table, `recLisG`; the registrations serving it); on a failed `Listen` it
  sleeps and tries again; when `Serve` returns it starts over.
-/
module

public import QuePaxa.Proof.raxos.Replica.HandlersGrpc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net EtcdGrove
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src


section names
variable [GooseExts] [go_gctx : GoGlobalContext] [GoSemanticsFunctions]

/-- The `Consensus` descriptor's methods (`consensus_grpc.pb.go`'s `Consensus_ServiceDesc.Methods`). -/
def consensusMds : List google_golang_org.grpc.MethodDesc :=
  [⟨go!"ESP", functions raxos.replica.src._Consensus_ESP_Handler []⟩,
    ⟨go!"FetchBatches", functions raxos.replica.src._Consensus_FetchBatches_Handler []⟩,
    ⟨go!"InformDecision", functions raxos.replica.src._Consensus_InformDecision_Handler []⟩]

/-- What registering the descriptor for the service value `ss` registers: the three methods under
their full names. -/
theorem consensus_regs (ss : GoInterface) :
    descRegs go!"Consensus" consensusMds ss =
      [(espName, functions raxos.replica.src._Consensus_ESP_Handler [], ss),
        (fetchName, functions raxos.replica.src._Consensus_FetchBatches_Handler [], ss),
        (informName, functions raxos.replica.src._Consensus_InformDecision_Handler [], ss)] := by
  have e1 : grpcFullName go!"Consensus" go!"ESP" = espName := by unfold grpcFullName; decide
  have e2 : grpcFullName go!"Consensus" go!"FetchBatches" = fetchName := by
    unfold grpcFullName; decide
  have e3 : grpcFullName go!"Consensus" go!"InformDecision" = informName := by
    unfold grpcFullName; decide
  simp only [descRegs, consensusMds, List.map_cons, List.map_nil, e1, e2, e3]

end names

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

set_option goose.wp.extras true

/-- **The descriptor as `RegisterService` reads it** (the package fact). -/
theorem consensus_descIs :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ⊢
    grpcDescIs (globalAddr raxos.replica.src.Consensus_ServiceDesc) go!"Consensus"
      (interface.mkOk (go.GoType.PointerType ConsensusServer.ty) #(null : Loc)) consensusMds [] := by
  iintro #Hpkg
  ihave #Hs := src_state $$ Hpkg
  unfold srcState
  icases Hs with ⟨%sd, #Hsd, %Hsdf, #Hms, #Hss⟩
  iStructNamed Hsd
  unfold grpcDescIs consensusMds
  iexists sd.Methods', sd.Streams'
  rw [← Hsdf.1, ← Hsdf.2.2]
  iframe #
  try (iexists sd.Metadata'; iframe #)

/-- **Recorder `k`'s registrations serve its table, every reply bounded** (no interceptors, no streams). -/
theorem consensus_serves (γ : QNames) (k : Nat) (gc re : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
      gc.[GRPCConnection, go!"Recorder"] ↦□ re ∗ isRecorder γ k re ⊢
    grpcRepliesBounded (consensusSvc (G := hG.goose_globalGS) γ k) [] []
      (descRegs go!"Consensus" consensusMds (connIface gc)) [] := by
  iintro ⟨#Hpkg, #Hgc, #Hre⟩
  rw [consensus_regs]
  unfold grpcRepliesBounded
  iintro !> %name %ent %he
  have hne1 : espName ≠ fetchName := by decide
  have hne2 : espName ≠ informName := by decide
  have hne3 : fetchName ≠ informName := by decide
  by_cases h1 : name = espName
  · subst h1; rw [consensusSvc_esp] at he; cases he
    simp only [grpcServesEntOf]
    isplitr
    · ipureintro; simp
    iintro %mh %srv %hin
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, _root_.or_false] at hin
    rcases hin with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · iexists (pbProposerMessageT (GF := GF)), (pbRecorderResponseT (GF := GF)), espSpecH γ k, false
      isplitr
      · ipureintro
        exact ⟨pbProposerMessageT_reqOk, ⟨pbRecorderResponseT_repOk, pbRecorderResponseT_bounded⟩, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply esp_runOkG γ k gc re
      iframe #
    · exact absurd h hne1
    · exact absurd h hne2
  by_cases h2 : name = fetchName
  · subst h2; rw [consensusSvc_fetch] at he; cases he
    simp only [grpcServesEntOf]
    isplitr
    · ipureintro; simp
    iintro %mh %srv %hin
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, _root_.or_false] at hin
    rcases hin with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · exact absurd h.symm hne1
    · iexists (pbDecideRequestT (GF := GF)), (pbDecideResponseT (GF := GF)), fetchSpecH γ, false
      isplitr
      · ipureintro
        exact ⟨pbDecideRequestT_reqOk, ⟨pbDecideResponseT_repOk, pbDecideResponseT_bounded⟩, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply fetch_runOkG γ k gc re
      iframe #
    · exact absurd h hne3
  by_cases h3 : name = informName
  · subst h3; rw [consensusSvc_inform] at he; cases he
    simp only [grpcServesEntOf]
    isplitr
    · ipureintro; simp
    iintro %mh %srv %hin
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, _root_.or_false] at hin
    rcases hin with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd h.symm hne2
    · exact absurd h.symm hne3
    · iexists (pbDecisionsT (GF := GF)), (pbEmptyT (GF := GF)), informSpecH γ, false
      isplitr
      · ipureintro
        exact ⟨pbDecisionsT_reqOk, ⟨pbEmptyT_repOk, pbEmptyT_bounded⟩, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply inform_runOkG γ k gc re
      iframe #
  exfalso
  unfold consensusSvc at he
  simp [h1, h2, h3] at he

/-- The registrations' full names are distinct. -/
theorem consensus_nodup (gc : Loc) (ics sics : List GoFunc) :
    grpcSrvNodup (GF := GF) ⟨ics, sics, [] ++ descRegs go!"Consensus" consensusMds (connIface gc),
      [] ++ descSRegs go!"Consensus" [] (connIface gc)⟩ := by
  simp only [grpcSrvNodup, List.nil_append, consensus_regs, descSRegs, List.map_nil,
    List.append_nil, List.map_cons]
  decide

end proof

/-! ## The serve loop -/

section serve
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]
variable [net.Assumptions] [go.BasicIntoValInj]
variable [gsp : hyp.GrpcSpecs GF]
variable [QpNetDeps GF]

set_option goose.wp.extras true

/-- `RegisterConsensusServer(s, srv)` on a server being built: `Consensus` registered for the
connection `gc`. -/
theorem wp_RegisterConsensusServerG (gs gc : Loc) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (hn : go!"Consensus" ∉ svcs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        grpcSrvNew gs ics sics svcs regs sregs }}
      (App (App (Val (@! raxos.replica.src.RegisterConsensusServer))
        (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs)))
        (Val #(interface.mkOk (go.GoType.PointerType GRPCConnection.ty) #gc)))
    {{ RET #(); grpcSrvNew gs ics sics (svcs ++ [go!"Consensus"])
        (regs ++ descRegs go!"Consensus" consensusMds (connIface gc))
        (sregs ++ descSRegs go!"Consensus" [] (connIface gc)) }} := by
  wp_start as Hgs
  ihave #Hd := consensus_descIs (GF := GF) $$ Hpkg
  wp_auto
  wp_apply gsp.RegisterService gs (globalAddr raxos.replica.src.Consensus_ServiceDesc) (connIface gc)
    ics sics svcs regs sregs go!"Consensus" _ consensusMds [] $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨hn, ⟨ConsensusServer.ty, ⟨go.GoType.PointerType GRPCConnection.ty, #gc⟩, rfl, rfl,
      conn_isConsensusServer⟩, ?_, fun sd hsd => by cases hsd⟩
    simp only [descNames, consensusMds, List.map_cons, List.map_nil, List.append_nil]
    decide
  iapply HΦ; iexact Hgs

/-- `r.serve()`: serve `Consensus` at recorder `k`'s wildcard, for good (on a machine of at most `2 ^ 30`
threads, `grpc.Server.Serve.spec`'s bound). -/
theorem wp_serveG [ThreadBoundLe GF (2 ^ 30)] (γ : QNames) (k : Nat) (r gc : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        r.[Recorder, go!"address"] ↦□ recLis k ∗
        r.[Recorder, go!"connection"] ↦□ gc ∗ gc.[GRPCConnection, go!"Recorder"] ↦□ r ∗
        isRecorder γ k r ∗ recLisG (G := hG.goose_globalGS) γ k }}
      (App (Val (r @!! go.GoType.PointerType Recorder.ty @!! go!"serve")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Haddr, #Hconn, #Hgc, #Hre, #Hlis⟩
  ihave %Hk : ⌜1 ≤ k ∧ k ≤ nS⌝ $$ []
  · iunfold isRecorder at Hre; icases Hre with ⟨%cb, %γs, %ch, %γc, %mu, -, -, -, -, -, -, -, -, %H⟩
    ipureintro; exact H
  ihave #Hserves := consensus_serves γ k gc r $$ [$Hpkg $Hgc $Hre]
  iunfold recLisG at Hlis
  icases Hlis with ⟨%σ, #Hl⟩
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  wp_auto
  wp_for
  wp_apply (gsp.NewServer slice.nil [] []) $$ [] as %gs Hgs
  · isplitr
    · iapply raxos.replica.src.tracingOff_of_init; iPkgInit
    isplitr
    · iapply (ownSlice_nil (V := GoInterface) DFrac.discard)
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; iempintro
  wp_apply wp_RegisterConsensusServerG gs gc (srvOptsUnary []) (srvOptsStream []) [] [] [] (by simp)
    $$ [Hgs] as Hgs
  · iframe
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply QpNetDeps.listen go!"tcp" net.tcpNet_tcp (recLis k) as %li %err Hres
  · (try iframe HnetPk)
    isplitr
    · ipureintro; exact recLis_listenOk k Hk
    iapply grpc_listen_lis_au (Gg := hG.goose_globalGS) (π := π) (σ := σ) _ _ $$ Hl
  icases Hres with (⟨%Herr, %l, #Hli, Hlo, Hon⟩ | ⟨%x, -, Herr⟩)
  · subst Herr
    wp_auto
    wp_apply gsp.Serve gs li (recLis k) (consensusSvc (G := hG.goose_globalGS) γ k)
      $$ [Hgs Hli Hlo Hon] as %e -
    · iapply grpcServeTok_on
      unfold grpcServeTokOn
      iexists ⟨srvOptsUnary [], srvOptsStream [], [] ++ descRegs go!"Consensus" consensusMds (connIface gc),
        [] ++ descSRegs go!"Consensus" [] (connIface gc)⟩, [] ++ [go!"Consensus"]
      isplitl [Hgs]
      · iexact Hgs
      isplitl [Hli Hlo Hon]
      · iapply netListenerOpenOn_of_listen li l (recLis k) $$ [$Hli $Hlo $Hon]
      isplitr
      · ipureintro; exact consensus_nodup gc _ _
      isplitr
      · simp only [List.nil_append, descSRegs, List.map_nil, srvOptsUnary, srvOptsStream, List.flatMap_nil]
        iexact Hserves
      isplitr
      · iexists _, π, σ
        iexact Hl
      simp only [List.nil_append, descSRegs, List.map_nil, srvOptsUnary, srvOptsStream,
        List.flatMap_nil]
      iapply grpcServes_of_bounded
      iexact Hserves
    wp_for_post
    iframe
  · ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ Herr
    obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
    wp_auto
    wp_apply time.wp_Sleep
    wp_for_post
    iframe

/-- `r.NetworkInit()`: the recorder's connection, and its serve loop forked. -/
theorem wp_Recorder_NetworkInitG [ThreadBoundLe GF (2 ^ 30)] (γ : QNames) (k : Nat) (r : Loc) (c0 : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        r.[Recorder, go!"connection"] ↦ c0 ∗
        r.[Recorder, go!"address"] ↦□ recLis k ∗
        isRecorder γ k r ∗ recLisG (G := hG.goose_globalGS) γ k }}
      (App (Val (r @!! go.GoType.PointerType Recorder.ty @!! go!"NetworkInit")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hconn, #Haddr, #Hre, #Hlis⟩
  wp_auto
  irename «$r0» => Hgc
  generalize «$r0_ptr» = gc at *
  iStructNamed Hgc
  ipersist Recorder
  ipersist Hconn
  wp_apply wp_fork $$ []
  · wp_apply wp_serveG γ k r gc $$ [$Haddr $Hconn $Recorder $Hre $Hlis]
    itrivial
  iapply HΦ; itrivial

end serve

/-! ## A proposer's dial (`setupgRPC`) -/

/-- **Recorder `r`'s dialed address goes through grpc's `passthrough` resolver** (`Dial`'s target
condition: `passthroughByteOk` bytes, a leading digit). -/
theorem recAddr_dialOk (r : Nat) (hr : 1 ≤ r ∧ r ≤ nS) :
    (∀ b ∈ recAddr r, passthroughByteOk b) ∧
      ∃ (b : w8) (rest : GoString), recAddr r = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have hok := recAddr_ok' hr
  refine ⟨fun b hb => ?_, ?_⟩
  · unfold passthroughByteOk
    rcases EtcdGrove.etcd_dist.addrOk_bytes hok b hb with h | h | h
    · omega
    · omega
    · simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · obtain ⟨c, t, he, hc, -⟩ := Net.addrOk_head hok
    simp only [Net.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨c, t, he, hc⟩

section opts
variable [GooseExts]

/-- **`Dial(addr, WithInsecure())` meets `Dial`'s option conditions** (insecure transport credentials,
no resolver, no default scheme, no per-RPC credentials). -/
theorem insecure_dialOk :
    (∀ rbs, GrpcDialOpt.resolvers rbs ∉ [GrpcDialOpt.insecure]) ∧
      (∀ s, GrpcDialOpt.defaultScheme s ∉ [GrpcDialOpt.insecure]) ∧
      dialInsecure [GrpcDialOpt.insecure] ∧ credsOfDial [GrpcDialOpt.insecure] = [] := by
  refine ⟨fun rbs h => ?_, fun s h => ?_, rfl, rfl⟩ <;> simp at h

/-- No interceptor: a `WithInsecure()` dial sets none. -/
theorem unaryIcsOf_insecure : unaryIcsOf [GrpcDialOpt.insecure] = [] := rfl

end opts

section dial
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

/-- **A proposer's connection to recorder `r`**, from `Dial`'s connection and the recorder's listener
(`recLisG`: the methods' facts at `recAddr r`, an address its wildcard takes). -/
theorem recConn_of_dial (γ : QNames) (r : Nat) (hr : 1 ≤ r ∧ r ≤ nS) (cc : Loc) :
    grpcConn (GF := GF) cc [recAddr r] (unaryIcsOf [GrpcDialOpt.insecure]) [] anyRes ∗
      recLisG (G := hG.goose_globalGS) γ r ⊢ recConn γ r cc := by
  rw [unaryIcsOf_insecure]
  iintro ⟨#Hc, #Hl⟩
  obtain ⟨hok, hacc⟩ := recAddr_ok r hr
  ihave ⟨#H1, #H2, #H3⟩ := recLisG_rpcs γ r hok hacc $$ Hl
  unfold recConn
  iframe #

end dial

end Perennial.raxos
