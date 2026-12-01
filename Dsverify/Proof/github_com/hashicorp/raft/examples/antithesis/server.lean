/-
Lean-first (no Rocq counterpart).

# #68 H2b: `antithesis.server`'s proof (helper sv, 2026-11-30)

The traced server machine, after the kit's (`hraftnet/server.lean`): the codec, with two counted steps'
receipts and credits its claim on the draw (`drawClaim`: raft's invariant, the kit's draw at the whole cluster,
the FSMs' frontier, and its piece: raft's bundle, the arm, its tracer's ghost state, the role mirror); raft's
options; the stores; no snapshot store; the kit's transport over the traced world (`antSS`: the traced
`RaftRPC`), its receiver registered; the bootstrap (every server a voter); the FSM's and the generation's
ghost names (so that the tracer's raft context is raft's, but for `NewRaft`'s names); the sink, its sender
to the collector, the tracer; the boot report (`bootLaw`); the store; the arm (`srvArm`); the wrappers (the
FSM, the stores, the transport: the caller laws of `srvLaws`); `NewRaft`; `Attach`; the API registered;
`Accept` on a goroutine of its own and the idle loop.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.server
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.Register
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.raftConfig
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.DefaultTiming
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.ReportTimeout
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.ReportRetry
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NoSnapshots
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NewRPCSender
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NewSink
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.New
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Boot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__FSM
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Logs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Stable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Transport
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__Attach
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SenderLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.FsmIface
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoresIface
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TransportIface
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecRcv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecApi
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecColl
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.CodecLawsProof
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerAddr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerID
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Peers
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.BootConfiguration
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Listen
public import Dsverify.Spec.github_com.hashicorp.raft.ValidateConfig
public import Dsverify.Spec.github_com.hashicorp.raft.NewInmemStore
public import Dsverify.Spec.github_com.hashicorp.raft.BootstrapCluster
public import Dsverify.Spec.github_com.hashicorp.raft.NewRaft
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.New
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__Receiver
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.service.NewStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.service.New
public import Dsverify.Proof.github_com.hashicorp.raft.InmemStoreIface
public import Dsverify.Proof.github_com.hashicorp.raft.InmemLogIface
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.service.FsmIface
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ApiRcvK
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ApiRcvSvc
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.CodecRcvSvc
public import Net.Spec.net.rpc.NewServer
public import Net.Spec.net.rpc.Server__Register
public import Net.Spec.net.rpc.Server__Accept
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove EtcdGrove.HraftTrace EtcdGrove.HraftAnt
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet (HK sidOf sidsUpTo bootSrvs srvBoot chosen peersUpTo
  peersUpTo_lookup srvsOkIn_bootSrvs srvVoters_bootSrvs sidOf_mem_sidsUpTo sidsUpTo_nodup sidsUpTo_length
  apiSvcK raftSvc_errOk svcKE_errOk apiSvc_errOk apiArgsOk)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (svcAt raftSvc svcName isRcv)

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : Net.NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [bvi : go.BasicIntoValInj]
variable [net.rpc.Assumptions] [net.Assumptions]
variable [hsem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [rpcpkg : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions]
variable [svcpkg : github_com.hashicorp.raft.examples.hraftnet.service.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [htb : ThreadBoundLe GF (2 ^ 28)]

/-- Server `i`'s durable prefix stays below `2^62` (the kit's `durBound_of`). -/
theorem antDurBound (γ : GNames) (i : SID) : Inv (GF := GF) γ ∗ isSrv γ i ⊢ hraftnet.service.durBound γ i := by
  iintro ⟨#Hinv, #Hv⟩
  unfold hraftnet.service.durBound
  imodintro
  iintro %k #Hd
  iapply durLb_lt γ ⊤ (by simp) i k $$ [Hinv Hv Hd]
  iframe #

/-- The transport's peers in the traced world. -/
theorem antPeers_ok (T : SrvT GF) (hss : antSS T) :
    □ ([∗list] a ∈ T.K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) T.K.W a) ⊢
      [∗map] a ↦ na ∈ peersUpTo T.K.D.srvA T.K.D.ns, (net.rpc.rpcAddr (Gg := hG.goose_globalGS) T.K.W na ∗
        svcAt T.γ T.snapP T.wa T.K.W a na) := by
  refine BigSepM.bigSepM_intro (fun {a na} hget => ?_)
  obtain ⟨k, hk, rfl, rfl⟩ := peersUpTo_lookup T.K.D.srvA T.K.D.ns a na hget
  iintro #Hl
  have hget2 : T.K.D.srvA[k]? = some (T.K.D.srvA.getD k go!"") := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [hraft_dist.Deployment.srvA_length]; omega)]
    rfl
  isplitr
  · iapply (BigSepL.bigSepL_lookup (PROP := IProp GF)
      (Φ := fun _ a => net.rpc.rpcAddr (Gg := hG.goose_globalGS) T.K.W a) hget2) $$ Hl
  · unfold svcAt
    iexists raftSvcT T (k + 1)
    isplitr
    · ipureintro
      have h := hss (k + 1) svcName (by omega) (by omega)
      rw [show k + 1 - 1 = k by omega, if_pos rfl] at h
      exact h
    iintro !> %M %bs %Φ H
    unfold raftSvcT
    iexact H

/-- Server `j`'s raft context: the in-memory stores' (names `γs1`, `γs2`), no snapshot, the kit's FSM's
(name `alb`) with (helper fa) the server `i`'s FSM position (`appH`, the traced FSM's half), the generation's
crash-state names `dn`, raft's names `nm`, the hooks `T.hk`. -/
abbrev rcOf (T : SrvT GF) (γs1 γs2 : InmemNames) (alb : GName) (dn : DurNames) (nm : RNames) (pvd : Bool)
    (i : SID) : RCtx GF :=
  ⟨inmemLogs γs1, tracer.noSnapsOwn, T.snapP, kvView γs2,
    fun k => iprop(hraftnet.service.fsmOwn alb k ∗ appH T.ac.γ i k),
    hraftnet.service.respP T.γ T.fc alb, nm, dn, false, pvd, T.hk⟩

set_option goose.wp.extras true

theorem server.wp_proof
    (wp_Register : Register.spec (GF := GF))
    (wp_raftConfig : raftConfig.spec (GF := GF))
    (wp_DefaultTiming : DefaultTiming.spec (GF := GF))
    (wp_ValidateConfig : github_com.hashicorp.raft.ValidateConfig.spec (GF := GF))
    (wp_NewInmemStore : github_com.hashicorp.raft.NewInmemStore.spec (GF := GF))
    (wp_NoSnapshots : tracer.NoSnapshots.spec (GF := GF))
    (wp_ServerAddr : hraftnet.ServerAddr.spec (GF := GF))
    (wp_Peers : hraftnet.Peers.spec (GF := GF))
    (wp_TNew : hraftnet.rpctransport.New.spec (GF := GF))
    (wp_NewServer : net.rpc.NewServer.spec_owned (GF := GF) (hG := hG))
    (wp_SRegister : net.rpc.Server.Register.spec_fresh (GF := GF) (hG := hG))
    (wp_Receiver : hraftnet.rpctransport.Transport.Receiver.spec (GF := GF))
    (wp_BootstrapCluster : github_com.hashicorp.raft.BootstrapCluster.spec (GF := GF))
    (wp_BootConfiguration : hraftnet.BootConfiguration.spec (GF := GF))
    (wp_ServerID : hraftnet.ServerID.spec (GF := GF))
    (wp_Name : tracer.Name.spec (GF := GF))
    (wp_ReportTimeout : ReportTimeout.spec (GF := GF))
    (wp_ReportRetry : ReportRetry.spec (GF := GF))
    (wp_NewRPCSender : tracer.NewRPCSender.spec (GF := GF))
    (wp_NewSink : tracer.NewSink.spec (GF := GF))
    (wp_TrNew : tracer.New.spec (GF := GF))
    (wp_Boot : tracer.Tracer.Boot.spec (GF := GF))
    (wp_NewStore : hraftnet.service.NewStore.spec (GF := GF))
    (wp_TFSM : tracer.Tracer.FSM.spec (GF := GF))
    (wp_TLogs : tracer.Tracer.Logs.spec (GF := GF))
    (wp_TStable : tracer.Tracer.Stable.spec (GF := GF))
    (wp_TTransport : tracer.Tracer.Transport.spec (GF := GF))
    (wp_NewRaft : github_com.hashicorp.raft.NewRaft.spec (GF := GF))
    (wp_Attach : tracer.Tracer.Attach.spec (GF := GF))
    (wp_SvcNew : hraftnet.service.New.spec (GF := GF))
    (wp_Listen : hraftnet.Listen.spec (GF := GF))
    (wp_Accept : net.rpc.Server.Accept.spec (GF := GF) (hG := hG))
    -- the sender's interface
    (wp_Send : tracer.RPCSender.Send.spec (GF := GF))
    -- the in-memory stores' interfaces
    (wp_GetUint64 : github_com.hashicorp.raft.InmemStore.GetUint64.spec (GF := GF) (hG := hG))
    (wp_SetUint64 : github_com.hashicorp.raft.InmemStore.SetUint64.spec (GF := GF) (hG := hG))
    (wp_Get : github_com.hashicorp.raft.InmemStore.Get.spec (GF := GF) (hG := hG))
    (wp_Set : github_com.hashicorp.raft.InmemStore.Set.spec (GF := GF) (hG := hG))
    (wp_LastIndex : github_com.hashicorp.raft.InmemStore.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : github_com.hashicorp.raft.InmemStore.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_GetLog : github_com.hashicorp.raft.InmemStore.GetLog.spec (GF := GF) (hG := hG))
    (wp_StoreLogs : github_com.hashicorp.raft.InmemStore.StoreLogs.spec (GF := GF) (hG := hG))
    (wp_StoreLog : github_com.hashicorp.raft.InmemStore.StoreLog.spec (GF := GF) (hG := hG))
    (wp_DeleteRange : github_com.hashicorp.raft.InmemStore.DeleteRange.spec (GF := GF) (hG := hG))
    -- the traced stores' interfaces
    (wp_tlLastIndex : tracer.tracedLogs.LastIndex.spec (GF := GF))
    (wp_tlFirstIndex : tracer.tracedLogs.FirstIndex.spec (GF := GF))
    (wp_tlGetLog : tracer.tracedLogs.GetLog.spec (GF := GF))
    (wp_tlStoreLogs : tracer.tracedLogs.StoreLogs.spec (GF := GF))
    (wp_tlStoreLog : tracer.tracedLogs.StoreLog.spec (GF := GF))
    (wp_tlDeleteRange : tracer.tracedLogs.DeleteRange.spec (GF := GF))
    (wp_tsGetUint64 : tracer.tracedStable.GetUint64.spec (GF := GF))
    (wp_tsSetUint64 : tracer.tracedStable.SetUint64.spec (GF := GF))
    (wp_tsGet : tracer.tracedStable.Get.spec (GF := GF))
    (wp_tsSet : tracer.tracedStable.Set.spec (GF := GF))
    -- the snapshot store's interface
    (wp_nsCreate : tracer.noSnapshots.Create.spec (GF := GF) (hG := hG))
    (wp_nsList : tracer.noSnapshots.List.spec (GF := GF) (hG := hG))
    (wp_nsOpen : tracer.noSnapshots.Open.spec (GF := GF) (hG := hG))
    -- the kit's store's and the traced FSM's interfaces
    (wp_SApply : hraftnet.service.Store.Apply.spec (GF := GF) (hG := hG))
    (wp_SSnapshot : hraftnet.service.Store.Snapshot.spec (GF := GF) (hG := hG))
    (wp_SRestore : hraftnet.service.Store.Restore.spec (GF := GF) (hG := hG))
    (wp_SPersist : hraftnet.service.snapshot.Persist.spec (GF := GF) (hG := hG))
    (wp_SRelease : hraftnet.service.snapshot.Release.spec (GF := GF) (hG := hG))
    (wp_SStoreConfiguration : hraftnet.service.Store.StoreConfiguration.spec (GF := GF) (hG := hG))
    (wp_tfApply : tracer.tracedFSM.Apply.spec (GF := GF))
    (wp_tfSnapshot : tracer.tracedFSM.Snapshot.spec (GF := GF))
    (wp_tfRestore : tracer.tracedFSM.Restore.spec (GF := GF))
    -- the traced transport's interface
    (wp_ttConsumer : tracer.tracedTransport.Consumer.spec (GF := GF))
    (wp_ttLocalAddr : tracer.tracedTransport.LocalAddr.spec (GF := GF))
    (wp_ttEncodePeer : tracer.tracedTransport.EncodePeer.spec (GF := GF))
    (wp_ttDecodePeer : tracer.tracedTransport.DecodePeer.spec (GF := GF))
    (wp_ttSetHeartbeatHandler : tracer.tracedTransport.SetHeartbeatHandler.spec (GF := GF))
    (wp_ttAppendEntriesPipeline : tracer.tracedTransport.AppendEntriesPipeline.spec (GF := GF))
    (wp_ttAppendEntries : tracer.tracedTransport.AppendEntries.spec (GF := GF))
    (wp_ttRequestVote : tracer.tracedTransport.RequestVote.spec (GF := GF))
    (wp_ttRequestPreVote : tracer.tracedTransport.RequestPreVote.spec (GF := GF))
    (wp_ttInstallSnapshot : tracer.tracedTransport.InstallSnapshot.spec (GF := GF))
    (wp_ttTimeoutNow : tracer.tracedTransport.TimeoutNow.spec (GF := GF))
    -- the transport's receiver
    (wpAE : hraftnet.rpctransport.RaftRPC.AppendEntries.spec (GF := GF))
    (wpIS : hraftnet.rpctransport.RaftRPC.InstallSnapshot.spec (GF := GF))
    (wpPV : hraftnet.rpctransport.RaftRPC.RequestPreVote.spec (GF := GF))
    (wpRV : hraftnet.rpctransport.RaftRPC.RequestVote.spec (GF := GF))
    (wpTN : hraftnet.rpctransport.RaftRPC.TimeoutNow.spec (GF := GF))
    -- the API's receiver
    (wpAp : hraftnet.service.API.Apply.spec (GF := GF)) (wpAV : hraftnet.service.API.AddVoter.spec (GF := GF))
    (wpAN : hraftnet.service.API.AddNonvoter.spec (GF := GF))
    (wpDV : hraftnet.service.API.DemoteVoter.spec (GF := GF))
    (wpRS : hraftnet.service.API.RemoveServer.spec (GF := GF))
    (wpLT : hraftnet.service.API.LeadershipTransfer.spec (GF := GF))
    (wpSn : hraftnet.service.API.Snapshot.spec (GF := GF)) (wpSt : hraftnet.service.API.Status.spec (GF := GF))
    (wpRd : hraftnet.service.API.Read.spec (GF := GF)) :
    server.spec (GF := GF) := by
  intro hTB T dv D j hj1 hj2 hwf
  wp_start as ⟨#Hrepr, Hsh, Hboot, %Hb, Htt⟩
  iunfold antSrvShare at Hsh
  icases Hsh with ⟨%Hfacts, #Hra, #Hca, #Hlp, Hclaim⟩
  obtain ⟨hss, hrun, hkit, hcss, harmP, hlawsP, hpvD, hwch, hwbk, hnsT⟩ := Hfacts
  obtain ⟨hγK, hsrvs, hg, hcv, hfx⟩ := hrun
  iunfold srvBoot at Hboot
  icases Hboot with ⟨#Hmu, Hun, #Henv, #Hlog⟩
  icases threadTok_split $$ Htt with ⟨%t, Ht1, -, -, -⟩
  ihave #Hk := Hrepr
  iunfold hraft_ant.deployRepr at Hk
  icases Hk with ⟨#Hkit, %Hcol⟩
  obtain ⟨hcol, hpv⟩ := Hcol
  ihave #Hkit2 : hraft_dist.deployRepr dv.Kit' T.K.D $$ []
  · rw [← hkit]; iexact Hkit
  ihave #Hsv : (dv.Kit'.Servers' ↦*□ T.K.D.servers.map hraft_dist.Member.val) $$ []
  · ihave #Hk2 := Hkit2
    iunfold hraft_dist.deployRepr at Hk2
    icases Hk2 with ⟨#H, -⟩
    iexact H
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsv
  simp only [List.length_map] at Hlen
  have hns : T.K.D.ns ≤ 255 := T.K.hD.ns_le
  have hlenw : dv.Kit'.Servers'.len = W64 (T.K.D.ns : Int) := by
    have h1 : (T.K.D.ns : Int) = sint.Z dv.Kit'.Servers'.len := by
      rw [show T.K.D.ns = T.K.D.servers.length from rfl, Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
    word
  ihave #Hrinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  ihave #Hioinit : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hnv := newVar_of_init RaftErr.logNotFound $$ Hrinit
  simp only [RaftErr.var] at *
  ihave #Herr := errLogNotFoundOk_of_newVar _ $$ Hnv
  ihave #Heofv := io.eof_of_init $$ Hioinit
  iunfold errors.newVar at Heofv
  icases Heofv with ⟨%eofl, #Heof, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htrinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer $$ []
  · iPkgInit
  ihave #Hhinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  wp_auto
  -- the codec
  wp_apply +noauto wp_Register $$ [Hun] as #Hcs
  · iframe Hun; iframe #
  -- two counted steps' receipts and credits, for the claim on the draw
  wp_pures
  wp_load
  wp_pure
  wp_pure
  wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr1 Hlc1
  iapply wp_value'
  wp_pure
  wp_bind (App (Val (GoInstruction (Convert _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Hr2 Hlc2
  iapply wp_value'
  iapply fupd_wp
  iunfold drawClaim at Hclaim
  imod Hclaim $$ [Hlc1 Hlc2 Hr1 Hr2] with ⟨#Hps, Hpc⟩
  · iframe Hlc1 Hlc2
    iapply (receipt_add 1 1).2
    iframe Hr1 Hr2
  imodintro
  iunfold srvPs at Hps
  icases Hps with ⟨#Hinv, #Hch, #Hfr, #Hls, #Hai, #Hext⟩
  ihave Harm := harmP hG.goose_localGS.gooseExtsLocalGS hG.goose_localGS.goose_na_heapGS hG.goose_localGS.goose_go_stateGS hG.goose_localGS.goose_threadGS hG.goose_localGS.goose_crashGS $$ [Hinv Hai]
  · iframe Hinv Hai
  ihave #Hlaws := hlawsP hG.goose_localGS.gooseExtsLocalGS hG.goose_localGS.goose_na_heapGS hG.goose_localGS.goose_go_stateGS hG.goose_localGS.goose_threadGS hG.goose_localGS.goose_crashGS $$ [Hinv Hai Hext]
  · iframe Hinv Hai Hext
  iunfold srvPiece at Hpc
  icases Hpc with ⟨#Hisrv, Hown, Hdur, Htc, Hlcp, Hcc, Hq1, HR0, Hrole0, Hfl0, Hmir, Hready, HrcI, HapH0⟩
  wp_auto
  -- the server's member of the deployment
  obtain ⟨mm, hmm⟩ : ∃ x, T.K.D.servers[j - 1]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by show j - 1 < T.K.D.ns; omega)⟩
  have hsra : T.K.D.srvA.getD (j - 1) go!"" = mm.rpc := by
    simp [hraft_dist.Deployment.srvA, List.getD_eq_getElem?_getD, hmm]
  have hsrm : T.K.D.srvA.getD (j - 1) go!"" ∈ T.K.D.srvA := by
    rw [hsra]; simp only [hraft_dist.Deployment.srvA, List.mem_map]; exact ⟨mm, List.mem_of_getElem? hmm, rfl⟩
  have hcb : 0 ≤ sint.Z (W64 (j : Int) - W64 1) ∧ sint.Z (W64 (j : Int) - W64 1) < sint.Z dv.Kit'.Servers'.len := by
    rw [hlenw]; constructor <;> word
  try (rw [ite_eq_left hcb])
  wp_apply (wp_load_slice_index dv.Kit'.Servers' _ (T.K.D.servers.map hraft_dist.Member.val) DFrac.discard
      (hraft_dist.Member.val mm) hcb.1) $$ [] as -
  · iframe #; ipureintro
    rw [show (sint.Z (W64 (j : Int) - W64 1)).toNat = j - 1 by word]; simp [hmm]
  -- raft's options
  wp_apply wp_DefaultTiming
  wp_apply (wp_raftConfig (W64 (j : Int)) hraft_ant.defaultTiming dv.PreVote') as %cp ⟨%c, Hcp, %Hcfg⟩
  · iframe #; ipureintro; exact hraft_ant.defaultTiming_ok
  obtain ⟨Hcfg, HpvdF, HrclF, -⟩ := Hcfg
  wp_apply (wp_ValidateConfig cp c (DFrac.own 1) (sidOf (W64 (j : Int)))) $$ [Hcp] as Hcp
  · iframe Hcp; iframe #; ipureintro; exact Hcfg
  try wp_auto
  -- the stores
  wp_apply (wp_NewInmemStore hTB) $$ [] as %logs ⟨%γs1, #Hlogs, Hl1, -⟩
  · iframe #
  -- (helper bt) the log store's `lowIndex` tracked through the bootstrap (`loFresh`: stores only)
  ihave Hl1 : inmemLogsR γs1 loFresh LogAbs.empty $$ [Hl1]
  · iunfold inmemLogsR; iexists W64 0; iframe Hl1; ipureintro; left; exact ⟨rfl, rfl⟩
  wp_apply (wp_NewInmemStore hTB) $$ [] as %stb ⟨%γs2, #Hstb, -, Hkv2⟩
  · iframe #
  -- no snapshot store
  wp_apply wp_NoSnapshots as %snp -
  -- the transport, over the traced world
  wp_apply wp_ServerAddr
  wp_apply (wp_Peers dv.Kit' T.K.D) as %pm Hpm
  · iframe #
  ihave #Hpeers := antPeers_ok T hss $$ []
  · iframe #
  ihave #Htinit : isPkgInit (PROP := IProp GF)
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  wp_apply (wp_TNew (sidOf (W64 (j : Int))) pm (DFrac.own 1) (peersUpTo T.K.D.srvA T.K.D.ns) _ T.γ
    T.snapP T.wa T.K.W antCodec) $$ [Hpm] as %tr ⟨Hpm, #Htr⟩
  · iframe Hpm; iframe #
    ipureintro; exact ⟨Hb.1, antCodecLaws, hwch _, hwbk _⟩
  -- the net/rpc server and the transport's receiver
  wp_apply wp_NewServer as %srv ⟨%γs, %γo, #Hsrv, Hso⟩
  wp_apply (wp_Receiver tr T.γ T.snapP T.wa (sidOf (W64 (j : Int))) T.K.W antCodec) as %rcv #Hrcv
  · iframe #
  ihave %Hrnn : ⌜rcv ≠ null⌝ $$ [Hrcv]
  · iunfold isRcv at Hrcv
    icases Hrcv with ⟨%t', #Hp, -⟩
    iapply typedPointsto_not_null $$ Hp
  ihave HRr := raftRcv _ rcv _ (raftRcvLaws_of_kit _ _ _ (hraftnet.raftRcvLaws_of wpAE wpIS wpPV wpRV wpTN rcv
      T.γ T.snapP T.wa (sidOf (W64 (j : Int))) T.K.W antCodec)) $$ []
  · isplitr; · ipureintro; exact Hrnn
    isplitr; · iexact Hcs
    unfold hraftnet.rcvP
    iframe #
  wp_apply (wp_SRegister srv γs γo ∅ antCodec
      (hraftnet.rpctransport.ptrI hraftnet.rpctransport.RaftRPC.ty rcv) (raftSvcT T j) go!"RaftRPC"
      (W8 82) go!"aftRPC" rfl (by decide)) $$ [Hso HRr] as %e1 ⟨%He1, #Hreg1, Hso⟩
  · iframe Hso; iframe #
    isplitr; · ipureintro; simp [GMap.mem_iff]
    unfold raftSvcT
    iexact HRr
  subst He1
  try wp_auto
  -- the bootstrap: every server a voter
  have hns1 : 1 ≤ T.K.D.ns := T.K.hD.ns_pos
  have hok := srvsOkIn_bootSrvs T.K.D.ns T.K.D.ns ⟨hns1, Nat.le_refl _⟩ (by omega)
  ihave #HLS := inmem_isLogStoreR wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog
    wp_DeleteRange γs1 logs storesOnly loFresh (fun A lo f es h1 h2 h => loFresh_store A lo f es h1 h2 h)
    (fun _ _ _ => by unfold storesOnly; iintro %H; exact H.elim) $$ Hlogs
  ihave #HST := inmem_isStableStore wp_GetUint64 wp_SetUint64 wp_Get wp_Set γs2 stb
    (fun _ => iprop(True)) $$ Hstb
  ihave #⟨HSS0, -⟩ := tracer.noSnapshots_isSnapStore wp_nsCreate wp_nsList wp_nsOpen snp
    (interface.mkOk errors.errorString.ty.PointerType #eofl) (fun _ _ => iprop(True)) $$ Htrinit
  rw [hlenw]
  wp_apply (wp_BootConfiguration T.K.D.ns (by omega)) as %cfgv Hcfgv
  have hcvg : T.γ.cv T.γ.g.data = sidsUpTo T.K.D.ns := by
    rw [hcv, hg]
    show cfgDec (sidsUpTo T.K.D.ns) (encodeServers (bootSrvs T.K.D.ns)) = sidsUpTo T.K.D.ns
    rw [cfgDec_encode _ _ hok, srvVoters_bootSrvs]
  have hin : sidOf (W64 (j : Int)) ∈ T.γ.cv T.γ.g.data := by
    rw [hcvg]; exact sidOf_mem_sidsUpTo j T.K.D.ns ⟨hj1, hj2⟩
  wp_apply (wp_BootstrapCluster _ _ _ cp c ⟨_, #logs⟩ ⟨_, #stb⟩ ⟨_, #snp⟩ _ cfgv (bootSrvs T.K.D.ns)
    (DFrac.own 1) T.γ (sidOf (W64 (j : Int))) (inmemLogsR γs1 loFresh) (kvView γs2) tracer.noSnapsOwn _ ⟨∅, ∅⟩ t)
    $$ [$Hcp $HLS $HST $HSS0 $Hcfgv $Hl1 $Hkv2 $Ht1] as ⟨Hcp, -, Hl1, Hkv2, -, -, -, Ht1⟩
  · isplitr; · ipureintro; exact Hcfg
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · show srvsOkIn T.γ.srvs (bootSrvs T.K.D.ns); rw [hsrvs]; exact hok
      · rw [hsrvs]; exact sidsUpTo_nodup _ (by omega)
      · rw [hsrvs]; exact List.ne_nil_of_length_pos (by rw [sidsUpTo_length]; omega)
    isplitr; · ipureintro; rfl
    unfold tracer.noSnapsOwn storesOnly
    isplitr; · ipureintro; rfl
    itrivial
  try wp_auto
  -- the FSM's and the generation's ghost names, raft's context (but for `NewRaft`'s names), the laws there
  iapply fupd_wp
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%alb, Halb, -⟩
  imod (durNames_alloc (GF := GF)) with ⟨%dn, Hdn⟩
  imodintro
  obtain ⟨nm0⟩ : Nonempty RNames := ⟨by constructor <;> repeat' (first | exact 0 | constructor)⟩
  iunfold srvLaws at Hlaws
  icases Hlaws with ⟨#Himg, #Hall⟩
  have hrcf : (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).hk = T.hk ∧
      (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).ownSS = tracer.noSnapsOwn ∧
      (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).snapP = T.snapP ∧
      (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).pvd = !T.ac.cfg.preVote :=
    ⟨rfl, rfl, rfl, by show (!dv.PreVote') = _; rw [hpvD, hpv]⟩
  ihave ⟨%Qb, #Hbl, Hrest⟩ := Hall $$ %(rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) %hrcf
  -- the sink, its sender to the collector, the tracer
  wp_apply wp_ServerID
  wp_apply wp_Name
  wp_apply wp_ReportTimeout
  wp_apply wp_ReportRetry
  rw [hcol]
  wp_apply (wp_NewRPCSender (antProto T.ac) T.K.W D.collector _ _) as %sd #Hsd
  · iframe #; ipureintro; exact ⟨Hb.1, hcss⟩
  ihave #Hsnd := EtcdGrove.HraftTrace.isSender_rpc wp_Send sd (antProto T.ac) $$ [Htrinit Hsd]
  · iframe #
  wp_apply (wp_NewSink (antProto T.ac) (W64 (j : Int)) (nameV (sidOf (W64 (j : Int)))) (W64 1) _
    (T.R (sidOf (W64 (j : Int))))) $$ [HR0] as %sk #Hsk
  · iframe HR0; iframe #
  wp_apply (wp_TrNew sk (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))))
    $$ [Hrole0 Hfl0] as %tr' ⟨%γa, #Htr', Hatok, Hdl, Hbt⟩
  · dsimp only [tcOf, sinkOf]
    iframe Hrole0 Hfl0; iframe #
  try wp_auto
  -- the boot report (the stores owned; their contracts at no window but stores; helper bt: the log store's
  -- `lowIndex` is `1`, its first index; the piece's `rcInit` with the boot ticket goes to the law)
  ihave Hl1 : inmemLogsR γs1 (fun _ lo => lo = W64 1) (LogAbs.empty.store 1 [genesisOf (bootSrvs T.K.D.ns)])
    $$ [Hl1]
  · iunfold inmemLogsR at Hl1
    icases Hl1 with ⟨%lo, Hl1, %hlo⟩
    iunfold inmemLogsR
    iexists lo
    iframe Hl1
    ipureintro; exact loFresh_genesis _ lo hlo
  ihave #HLS1 := inmem_isLogStoreR wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog
    wp_DeleteRange γs1 logs storesOnly (fun _ lo => lo = W64 1)
    (fun A lo f es _ _ h => by subst h; unfold loStore; rw [if_neg (fun h => absurd h.1 (by decide))])
    (fun _ _ _ => by unfold storesOnly; iintro %H; exact H.elim) $$ Hlogs
  ihave HFI : bootFirstIs ⟨_, #logs⟩ (inmemLogsR γs1 (fun _ lo => lo = W64 1))
      (LogAbs.empty.store 1 [genesisOf (bootSrvs T.K.D.ns)]) (W64 1) $$ []
  · iunfold bootFirstIs
    iintro %tid %Φ Htok HL HΦ
    iunfold inmemLogsR at HL
    icases HL with ⟨%lo, HL, %hlo⟩
    subst hlo
    iapply (wp_FirstIndex γs1 logs tid) $$ [Htok] [HL HΦ]
    · iframe Htok; iframe #
    ileft
    iapply ncfupd_of_fupd
    iapply fupd_mask_intro (by simp)
    iintro Hclose
    inext
    iexists _, W64 1
    iframe HL
    iintro HL
    imod Hclose
    imodintro
    iintro Htok
    iapply HΦ $$ [HL] Htok
    iunfold inmemLogsR
    iexists W64 1
    iframe HL
    ipureintro; rfl
  wp_apply (wp_Boot tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa ⟨_, #stb⟩
      ⟨_, #logs⟩ (kvView γs2) (fun _ => iprop(True)) (inmemLogsR γs1 (fun _ lo => lo = W64 1)) storesOnly _ _ _ t
      (bootP T.γ.g) (T.rcInit (sidOf (W64 (j : Int)))) Qb (W64 1))
    $$ [Hkv2 Hl1 Ht1 Hbt HrcI HFI] as ⟨Hkv2, Hl1, Ht1, HQb, Hbt⟩
  · iframe Hkv2 Hl1 Ht1 Hbt HrcI HFI; iframe #
    ipureintro
    exact ⟨by rw [hg], rfl, rfl⟩
  ihave Hl1 : inmemLogs γs1 (LogAbs.empty.store 1 [genesisOf (bootSrvs T.K.D.ns)]) $$ [Hl1]
  · iunfold inmemLogsR at Hl1
    icases Hl1 with ⟨%lo, Hl1, -⟩
    iapply inmemLogsLo_R γs1 _ lo $$ Hl1
  try wp_auto
  -- the store
  ihave #Hdb := antDurBound T.γ (sidOf (W64 (j : Int))) $$ []
  · iframe #
  ihave #Hsvinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.service $$ []
  · iPkgInit
  wp_apply (wp_NewStore T.γ T.fc (sidOf (W64 (j : Int))) alb) $$ [Halb] as %fsm ⟨#HisSt, Hfo⟩
  · iframe Halb; iframe #
  -- the arm (the stores' contents go to raft's crash state)
  have hinit : (initSrv T.γ.cv T.γ.g (sidOf (W64 (j : Int)))).log = [genesisOf (bootSrvs T.K.D.ns)] := by
    unfold initSrv; rw [if_pos hin, hg]
  have hid : (initSrv T.γ.cv T.γ.g (sidOf (W64 (j : Int)))).dur.1 = 0 := by
    unfold initSrv; split <;> rfl
  have hic : (initSrv T.γ.cv T.γ.g (sidOf (W64 (j : Int)))).cidx = 0 := by
    unfold initSrv; split <;> rfl
  have h1 : sstBoot.ints.lookup (go!"CurrentTerm" : List w8) = some (W64 1) := by
    unfold sstBoot; simp
  have h2 : sstBoot.ints.lookup (go!"LastVoteTerm" : List w8) = none := by
    unfold sstBoot; simp
  ihave Hvac : srvVacantI T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))
      (freshDur T.γ.cv T.γ.g (sidOf (W64 (j : Int))) sstBoot) (img0 T.γ.cv T.γ.g (sidOf (W64 (j : Int))))
      $$ [Hown Hdur Hlcp Htc Hcc Hl1 Hkv2 Hq1]
  · unfold srvVacantI latestDurV freshDur
    dsimp only
    rw [hid, hic, hinit]
    iframe
    isplitr; · unfold tracer.noSnapsOwn; ipureintro; rfl
    isplitr
    · ipureintro
      simp only [initSrv, hin, ite_true]
      refine ⟨⟨?_, ?_, fun hfx => by simp at hfx⟩, by omega, ⟨by rw [h2]; rfl, Or.inl rfl⟩, Or.inl ⟨rfl, by rw [h1]; rfl⟩, ?_⟩
      · intro k e h; rw [genesisStore_lookup] at h; split at h
        · subst_vars; cases h; simp [ent]
        · cases h
      · intro k hk1 hk2; have : k = 1 := by simp at hk2; omega
        subst this; rw [genesisStore_lookup]; simp [ent]
      · simp [LogAbs.store, LogAbs.empty, latIdxD]
    isplitr
    · isplitr; · unfold latestOk; itrivial
      ileft; ipureintro; rfl
    unfold tpRes dpRes
    first
      | (isplitr <;> itrivial)
      | (isplitr; · itrivial
         isplitr; · itrivial
         iexact Hq1)
  iapply fupd_wp
  iunfold srvArm at Harm
  have hhk : (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).hk = T.hk := rfl
  imod Harm $$ %(rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) %dn %hhk Hvac Hdn with ⟨Harmed, Hctok⟩
  -- (helper lw) the laws at raft's context: the per-context step (the readiness the boot gave, the piece's
  -- `rcInit`, the generation's crash token)
  iunfold armedRes at Harmed
  icases Harmed with ⟨#Hdi, Hsvp, Hstvs, Htv, Hcv, Hap1, Hap2, Hcomp, Hpend, Hpw, Hboot⟩
  imod Hrest $$ HQb Hctok Hdi with Hrc
  iunfold rcLaws at Hrc
  icases Hrc with ⟨%hresp, #Hrole, #Hsyn, #Hobs, #Happ, #Htx, #Hrx, #Hsw, #Hlw, #Hld, %htnS, %hpvS, #Htie, #HtieC⟩
  imodintro
  -- the wrappers
  wp_apply (wp_TFSM tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa fsm)
    as %f #Hf
  · iframe #
  ihave #HFSMs := hraftnet.service.store_isFSM wp_SApply wp_SSnapshot wp_SRestore wp_SPersist wp_SRelease
    wp_SStoreConfiguration T.γ T.hk T.fc alb (sidOf (W64 (j : Int))) fsm
    (github_com.hashicorp.raft.cidxLb (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) $$ []
  · iframe #
  ihave #HFSM := tracer.tfsm_isFSM wp_tfApply wp_tfSnapshot f tr'
    (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa fsm
    (hraftnet.service.fsmOwn alb) (appH T.ac.γ (sidOf (W64 (j : Int)))) (hraftnet.service.respP T.γ T.fc alb) T.snapP
    hnsT $$ []
  · dsimp only [tcOf]; iframe #
  ihave #HLS2 := inmem_isLogStore wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog
    wp_DeleteRange γs1 logs (logWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
    $$ Hlogs
  ihave #Hcml := HraftTrace.commitLaw_id (GF := GF) (logWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w)
  wp_apply (wp_TLogs tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa ⟨_, #logs⟩
      (inmemLogs γs1) (logWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) (logWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
      (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w))
    as %lg #Hlg
  · iframe #
  ihave #HLH := tracer.tl_isLogStoreH wp_tlLastIndex wp_tlFirstIndex wp_tlGetLog wp_tlStoreLogs wp_tlStoreLog
    wp_tlDeleteRange lg (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) ⟨_, #logs⟩
    (inmemLogs γs1) (logWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
    (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w)
    $$ []
  · iframe #
  ipersist Hbt
  -- (helper sl) the boot's term, `1`: the stable store law's `bootTerm`
  have hb1 : (sstBoot.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0) = W64 1 := by rw [h1]; rfl
  irevert Hbt
  unfold sstBoot at hb1
  rw [hb1]
  iintro #Hbt
  ihave #HST2 := inmem_isStableStore wp_GetUint64 wp_SetUint64 wp_Get wp_Set γs2 stb
    (stWinB T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) $$ Hstb
  ihave #Hcms := HraftTrace.commitLaw_id (GF := GF) (stWinB T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w)
  wp_apply (wp_TStable tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa _ ⟨_, #stb⟩
      (kvView γs2) (stWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
      (stWinB T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) (stWinB T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
      (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w))
    as %sb #Hsb
  · iframe #
  ihave #HSH := tracer.tst_isStableStoreH wp_tsGetUint64 wp_tsSetUint64 wp_tsGet wp_tsSet sb
    (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) ⟨_, #stb⟩ (kvView γs2)
    (stWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) (stWinB T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int))))
    (fun op => T.hk.img.ar (sidOf (W64 (j : Int))) op.w) (fun op => T.hk.img.cl (sidOf (W64 (j : Int))) op.w)
    $$ []
  · iframe #
  wp_apply (wp_TTransport tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa tr
      T.snapP T.wa T.K.W antCodec) $$ [Hdl] as %tt %ch #Htt
  · dsimp only [tcOf]; iframe # Hdl
  ihave #HT := tracer.tt_isTransport wp_ttConsumer wp_ttLocalAddr wp_ttEncodePeer wp_ttDecodePeer
    wp_ttSetHeartbeatHandler wp_ttAppendEntriesPipeline wp_ttAppendEntries wp_ttRequestVote
    wp_ttRequestPreVote wp_ttInstallSnapshot wp_ttTimeoutNow tt tr'
    (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa tr T.snapP T.wa T.K.W antCodec ch
    $$ []
  · iframe #
  ihave #⟨HSS, HSN⟩ := tracer.noSnapshots_isSnapStore wp_nsCreate wp_nsList wp_nsOpen snp
    (interface.mkOk errors.errorString.ty.PointerType #eofl)
    (snapWin T.γ (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) (sidOf (W64 (j : Int)))) $$ Htrinit
  ihave #Hsnn : github_com.hashicorp.raft.snapNone (GF := GF) tracer.noSnapsOwn
      (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).hk.noSnap $$ [HSN]
  · rw [show (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))).hk.noSnap = T.hk.noSnap from rfl]
    cases hb : T.hk.noSnap
    · iapply github_com.hashicorp.raft.snapNone_false
    · iexact HSN
  try wp_auto
  -- raft
  dsimp only [tcOf]
  wp_apply (wp_NewRaft hTB cp c _ _ _ ⟨_, #snp⟩ _ ch T.γ (sidOf (W64 (j : Int)))
      (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int)))) _ (freshDur T.γ.cv T.γ.g (sidOf (W64 (j : Int))) sstBoot) t)
    $$ [$Hcp $HFSM $HLH $HSH $HSS $Hsnn $Heof $HT $Hinv $Himg $Htie $HtieC $Hisrv $Hdi $Hsvp $Hstvs $Htv $Hcv $Hap1 $Hap2
      $Hcomp $Hpend $Hpw $Hboot $Ht1 $Hmir $Hready Hfo HapH0] as %r ⟨⟨%names, #Hraft⟩, Hcp, Ht1, %Hrnn⟩
  · isplitr; · rw [htnS false]; iintro; itrivial
    isplitr; · rw [hpvS none]; iintro; itrivial
    isplitr; · ipureintro; exact ⟨Hcfg, HpvdF, hresp⟩
    isplitr; · iexact Hrole
    isplitr; · ipureintro; exact tracer.tfsm_fsmNotBatching f
    isplitr; · ipureintro; go_type_set
    isplitr; · ipureintro; exact Or.inl HrclF
    isplitr; · ileft; ipureintro; exact HrclF
    isplitr; · ipureintro; go_type_set
    isplitr; · ipureintro; exact RecOk_fresh _ _ _ _
    isplitr; · ileft; ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro
      refine ⟨?_, ⟨bootSrvs T.K.D.ns, ?_, hg⟩⟩
      · rw [hcv, hsrvs]
      · show srvsOkIn T.γ.srvs (bootSrvs T.K.D.ns); rw [hsrvs]; exact hok
    ihave Hb : iprop(hraftnet.service.fsmOwn alb 0 ∗ appH T.ac.γ (sidOf (W64 (j : Int))) 0) $$ [Hfo HapH0]
    · iframe
    iexact Hb
  try wp_auto
  -- the tracer attached
  wp_apply (wp_Attach tr' (tcOf T (W64 (j : Int)) (rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))))) γa r names)
    $$ [Hatok]
  · dsimp only [tcOf]; iframe Hatok; iframe #
    try (ipureintro; exact Hrnn)
  try wp_auto
  -- the API
  wp_apply (wp_SvcNew r fsm _ _ T.γ { rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))) with names := names }
      (sidOf (W64 (j : Int))) T.fc alb) as %api ⟨#Hapi, %Hann⟩
  · iframe #; ipureintro; rfl
  have L := hraftnet.apiRcvLaws_of wpAp wpAV wpAN wpDV wpRS wpLT wpSn api T.γ
    { rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))) with names := names } (sidOf (W64 (j : Int))) T.fc alb wpRd wpSt
  have L2 : hraftnet.ApiRcvLaws (hraftnet.apiP api T.γ
      { rcOf T γs1 γs2 alb dn nm0 (!dv.PreVote') (sidOf (W64 (j : Int))) with names := names } (sidOf (W64 (j : Int))) T.fc alb) api
      (hraftnet.apiSvc (T.K.γs T.K.D.ns) (T.K.fcs T.K.D.ns)) := by
    rw [← hγK]; exact L
  ihave HRa := apiRcv _ api _ (apiRcvLaws_of_kit _ _ _ (hraftnet.apiRcvLaws_svcK _ api T.K T.K.D.ns L2)) $$ []
  · isplitr; · ipureintro; exact Hann
    isplitr; · iexact Hcs
    isplitr
    · unfold hraftnet.apiP
      iframe #
    iexact Hch
  wp_apply (wp_SRegister srv γs γo _ antCodec
      (hraftnet.rpctransport.ptrI hraftnet.service.API.ty api) (apiSvcK T.K) go!"API"
      (W8 65) go!"PI" rfl (by decide)) $$ [Hso HRa] as %e2 ⟨%He2, #Hreg2, Hso⟩
  · iframe Hso; iframe #
    isplitr; · ipureintro; simp [GMap.mem_iff]
    unfold apiSvcK
    iexact HRa
  subst He2
  try wp_auto
  -- serve: `Listen` at the server's address, `Accept` on a goroutine of its own
  rw [← hsra]
  have haok : addrOk (T.K.D.srvA.getD (j - 1) go!"") = true := T.K.hD.srvA_ok _ hsrm
  wp_apply (wp_Listen (T.K.D.srvA.getD (j - 1) go!"")) as %lv ⟨%l, #Hli, Hnl, #Hla⟩
  · isplitr; · ipureintro; exact haok
    imodintro
    imod (net.rpc.rpcLisP_lis _ _ _ _) $$ Hlp with ⟨Ht, Hk⟩
    imodintro
    isplitl [Ht]
    · iapply (lisToks_addrOk _ haok).1 $$ Ht
    · iintro Ht
      iapply Hk
      iapply (lisToks_addrOk _ haok).2 $$ Ht
  iapply fupd_wp
  imod (lisInv_alloc ⊤ _ l (T.K.D.srvA.getD (j - 1) go!"") true) $$ Hnl with #Hlinv
  imodintro
  ihave #Hon := netLisAt_on _ l _ $$ Hla
  wp_apply wp_fork $$ []
  · wp_apply (wp_Accept srv γs antCodec T.K.W (T.K.D.srvA.getD (j - 1) go!"") lv l) $$ []
    · iframe #
      isplitr; · ipureintro; exact Hb.2
      isplitr; · iapply net.rpc.isServerO_any $$ Hsrv
      imodintro
      iintro %a ⟨%hok', %hacc⟩
      have ha : a = T.K.D.srvA.getD (j - 1) go!"" := ((lisAccepts_addrOk haok).1 hacc).symm
      subst ha
      isplitr
      · unfold net.rpc.rpcAddr
        iapply net.rpc.rpcLisP_addrOk _ _ _ _ haok $$ Hlp
      · unfold net.rpc.srvServes
        iintro !> %svc %S %HS
        have h := hss j svc hj1 hj2
        rw [HS] at h
        by_cases hr : svc = svcName
        · rw [if_pos hr] at h
          cases h
          subst hr
          iframe Hreg1
          unfold raftSvcT
          iapply raftSvc_errOk
        · rw [if_neg hr] at h
          by_cases ha : svc = go!"API"
          · rw [if_pos ha] at h
            cases h
            subst ha
            iframe Hreg2
            unfold apiSvcK
            iapply svcKE_errOk T.K.γc apiArgsOk _ T.K.D.ns $$ [Hch]
            iframe Hch
            iapply apiSvc_errOk
          · rw [if_neg ha] at h
            cases h
    itrivial
  wp_for
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
