/-
`rserver.serverR`'s proof (hraft_robust R6: the restartable server machine), after `hraftnet.server`'s
(`server.lean`), over the generation's invariant `rgInv` (BootDefs.lean) and its ghost steps (ServerLemmas.lean):
`readN0`'s update (`pre` → `unm`, or `rstd` on a marker); on a first start the drawn size from
`awaitConfDurable`, the package and the stores booted empty (`unm` → `fresh`), the transport, `Fresh`/`FreshSnaps`,
the bootstrap (lending the boot phase's quarters as the stores' windows), the marker's write (`fresh` → `marked`),
`close(persisted)`; on a restart the transport, `Open`, `OpenSnaps` (`rstd` → `rst`); then raft armed at the
generation's names (`marked`/`rst` → `armed`), the FSM, `NewRaft` over the stores' contracts at raft's families
(`Stores.lean`), the API and `Accept`, as `server`.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.serverR
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.readN0
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.awaitConfDurable
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.raftConfig
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.rnd
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.serverAddr
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.peers
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.listen
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.bootConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.n0File
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Register
public import Hraft.Spec.github_com.hashicorp.raft.ValidateConfig
public import Hraft.Spec.github_com.hashicorp.raft.BootstrapCluster
public import Hraft.Spec.github_com.hashicorp.raft.NewRaft
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.Open
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.Fresh
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.FreshSnaps
public import Hraft.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Write
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.New
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Transport__Receiver
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.service.NewStore
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.service.New
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.ServerLemmas
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.DiskIface
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapsIface
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.service.FsmIface
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.IsTransport
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ChoiceRcv
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ApiRcvK
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ApiRcvSvc
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.CodecLawsProof
public import Net.Spec.net.rpc.NewServer
public import Net.Spec.net.rpc.Server__Register
public import Net.Spec.net.rpc.Server__Accept
public import Perennial.Proof.time.Link
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -4% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open github_com.hashicorp.raft.examples.hraftnet.rpctransport github_com.hashicorp.raft.examples.hraftnet.service
open EtcdGrove

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]
variable [hpkg : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [bvi : go.BasicIntoValInj]
variable [net.rpc.Assumptions] [rpcpkg : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions] [svcpkg : github_com.hashicorp.raft.examples.hraftnet.service.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- The transport's peers in the wrapped world, to who knows the draw (`server.lean`'s `peers_ok`). -/
theorem peers_okR (K : HCluster GF) (n : Nat) (hss : clusterSS K) :
    □ (chosen K.γc n ∗ [∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ⊢
      [∗map] a ↦ na ∈ peersUpTo K.D.srvA K.D.ns, (net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W na ∗
        svcAt (K.γs n) (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) K.W a na) := by
  refine BigSepM.bigSepM_intro (fun {a na} hget => ?_)
  obtain ⟨k, hk, rfl, rfl⟩ := peersUpTo_lookup K.D.srvA K.D.ns a na hget
  iintro #⟨Hc, Hl⟩
  have hget2 : K.D.srvA[k]? = some (K.D.srvA.getD k go!"") := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [hraft_dist.Deployment.srvA_length]; omega)]
    rfl
  isplitr
  · iapply (BigSepL.bigSepL_lookup (PROP := IProp GF)
      (Φ := fun _ a => net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) hget2) $$ Hl
  · iapply svcAt_svcK K.γc
      (fun m => raftSvc (K.γs m) (snapP (K.γs m) (K.fcs m)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) (sidOf (W64 ((k + 1 : Nat) : Int)))) n
      (K.γs n) (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) K.W _ _ ?_ rfl $$ Hc
    have h := hss (k + 1) svcName (by omega) (by omega)
    rw [show k + 1 - 1 = k by omega, if_pos rfl] at h
    exact h

/-- Server `i`'s durable prefix stays below `2^62` (`server.lean`'s `durBound_of`). -/
theorem durBound_ofR (γ : GNames) (i : SID) : Inv (GF := GF) γ ∗ isSrv γ i ⊢ durBound γ i := by
  iintro ⟨#Hinv, #Hv⟩
  unfold durBound
  imodintro
  iintro %k #Hd
  iapply durLb_lt γ ⊤ (by simp) i k $$ [Hinv Hv Hd]
  iframe #

/-- A pending broadcast channel's persistent part (for the receiver). -/
theorem broadcast_unknown (ch : GoChan) (γ : ChanNames) (Q : IProp GF) :
    ownBroadcastChan ch γ Q .Pending ⊢ ownBroadcastChan ch γ Q .Pending ∗ ownBroadcastChan ch γ Q .Unknown := by
  iintro H
  icases ownBroadcastChan_open _ _ _ _ $$ H with ⟨%γi, #Hint, Hown⟩
  isplitl [Hown]
  · iapply ownBroadcastChan_close _ _ _ _ γi; iframe Hint Hown
  · iapply ownBroadcastChan_close _ _ _ .Unknown γi; iframe Hint

set_option goose.wp.extras true

theorem serverR.wp_proof
    (wp_awaitConfDurable : awaitConfDurable.spec (GF := GF))
    (wp_Register : hraftnet.Register.spec (GF := GF))
    (wp_raftConfig : rserver.raftConfig.spec (GF := GF))
    (wp_rnd : rserver.rnd.spec (GF := GF))
    (wp_readN0 : readN0.spec (GF := GF))
    (wp_n0File : n0File.spec (GF := GF))
    (wp_Write : github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec (GF := GF))
    (wp_ValidateConfig : github_com.hashicorp.raft.ValidateConfig.spec (GF := GF))
    (wp_serverAddr : rserver.serverAddr.spec (GF := GF))
    (wp_peers : rserver.peers.spec (GF := GF))
    (wp_TNew : rpctransport.New.spec (GF := GF))
    (wp_NewServer : net.rpc.NewServer.spec_owned (GF := GF) (hG := hG))
    (wp_SRegister : net.rpc.Server.Register.spec_fresh (GF := GF) (hG := hG))
    (wp_Receiver : rpctransport.Transport.Receiver.spec (GF := GF))
    (wp_Open : disk.Open.spec (GF := GF))
    (wp_OpenSnaps : disk.OpenSnaps.spec (GF := GF))
    (wp_Fresh : disk.Fresh.spec (GF := GF))
    (wp_FreshSnaps : disk.FreshSnaps.spec (GF := GF))
    (wp_BootstrapCluster : github_com.hashicorp.raft.BootstrapCluster.spec (GF := GF))
    (wp_bootConfiguration : rserver.bootConfiguration.spec (GF := GF))
    (wp_NewStore : service.NewStore.spec (GF := GF))
    (wp_NewRaft : github_com.hashicorp.raft.NewRaft.spec (GF := GF))
    (wp_New : service.New.spec (GF := GF))
    (wp_listen : rserver.listen.spec (GF := GF))
    (wp_Accept : net.rpc.Server.Accept.spec (GF := GF) (hG := hG))
    -- the disk's interfaces
    (wp_LastIndex : disk.Disk.LastIndex.spec (GF := GF) (hG := hG))
    (wp_FirstIndex : disk.Disk.FirstIndex.spec (GF := GF) (hG := hG))
    (wp_GetLog : disk.Disk.GetLog.spec (GF := GF) (hG := hG))
    (wp_StoreLogs : disk.Disk.StoreLogs.spec (GF := GF) (hG := hG))
    (wp_StoreLog : disk.Disk.StoreLog.spec (GF := GF) (hG := hG))
    (wp_DeleteRange : disk.Disk.DeleteRange.spec (GF := GF) (hG := hG))
    (wp_StageCommitIndex : disk.Disk.StageCommitIndex.spec (GF := GF) (hG := hG))
    (wp_GetCommitIndex : disk.Disk.GetCommitIndex.spec (GF := GF) (hG := hG))
    (wp_GetUint64 : disk.Disk.GetUint64.spec (GF := GF) (hG := hG))
    (wp_SetUint64 : disk.Disk.SetUint64.spec (GF := GF) (hG := hG))
    (wp_Get : disk.Disk.Get.spec (GF := GF) (hG := hG))
    (wp_Set : disk.Disk.Set.spec (GF := GF) (hG := hG))
    -- the snapshot store's interfaces
    (wp_Create : disk.Snaps.Create.spec (GF := GF) (hG := hG))
    (wp_List : disk.Snaps.List.spec (GF := GF) (hG := hG))
    (wp_SOpen : disk.Snaps.Open.spec (GF := GF) (hG := hG))
    (wp_KWrite : disk.Sink.Write.spec (GF := GF) (hG := hG))
    (wp_KClose : disk.Sink.Close.spec (GF := GF) (hG := hG))
    (wp_KCancel : disk.Sink.Cancel.spec (GF := GF) (hG := hG))
    (wp_KID : disk.Sink.ID.spec (GF := GF) (hG := hG))
    -- the FSM's interface
    (wp_SApply : service.Store.Apply.spec (GF := GF) (hG := hG))
    (wp_SSnapshot : service.Store.Snapshot.spec (GF := GF) (hG := hG))
    (wp_SRestore : service.Store.Restore.spec (GF := GF) (hG := hG))
    (wp_SPersist : service.snapshot.Persist.spec (GF := GF) (hG := hG))
    (wp_SRelease : service.snapshot.Release.spec (GF := GF) (hG := hG))
    (wp_SStoreConfiguration : service.Store.StoreConfiguration.spec (GF := GF) (hG := hG))
    -- the transport's interface
    (wp_TConsumer : Transport.Consumer.spec (GF := GF) (hG := hG))
    (wp_TLocalAddr : Transport.LocalAddr.spec (GF := GF) (hG := hG))
    (wp_TEncodePeer : Transport.EncodePeer.spec (GF := GF) (hG := hG))
    (wp_TDecodePeer : Transport.DecodePeer.spec (GF := GF) (hG := hG))
    (wp_TSetHeartbeatHandler : Transport.SetHeartbeatHandler.spec (GF := GF) (hG := hG))
    (wp_TAppendEntriesPipeline : Transport.AppendEntriesPipeline.spec (GF := GF) (hG := hG))
    (wp_TAppendEntries : Transport.AppendEntries.spec (GF := GF) (hG := hG))
    (wp_TRequestVote : Transport.RequestVote.spec (GF := GF) (hG := hG))
    (wp_TRequestPreVote : Transport.RequestPreVote.spec (GF := GF) (hG := hG))
    (wp_TInstallSnapshot : Transport.InstallSnapshot.spec (GF := GF) (hG := hG))
    (wp_TTimeoutNow : Transport.TimeoutNow.spec (GF := GF) (hG := hG))
    -- the transport's receiver
    (wpAE : RaftRPC.AppendEntries.spec (GF := GF)) (wpIS : RaftRPC.InstallSnapshot.spec (GF := GF))
    (wpPV : RaftRPC.RequestPreVote.spec (GF := GF)) (wpRV : RaftRPC.RequestVote.spec (GF := GF))
    (wpTN : RaftRPC.TimeoutNow.spec (GF := GF))
    -- the API's receiver
    (wpAp : API.Apply.spec (GF := GF)) (wpAV : API.AddVoter.spec (GF := GF))
    (wpAN : API.AddNonvoter.spec (GF := GF)) (wpDV : API.DemoteVoter.spec (GF := GF))
    (wpRS : API.RemoveServer.spec (GF := GF)) (wpLT : API.LeadershipTransfer.spec (GF := GF))
    (wpSn : API.Snapshot.spec (GF := GF)) (wpSt : API.Status.spec (GF := GF))
    (wpRd : API.Read.spec (GF := GF)) :
    serverR.spec (GF := GF) := by
  intro hTB K dv j rg hj1 hj2
  wp_start as ⟨#Hrepr, #Hsh, Hboot, %Hb, Htt, #Hinv, Hmain⟩
  ihave #Hsv : (dv.Servers' ↦*□ K.D.servers.map hraft_dist.Member.val) $$ []
  · iunfold hraft_dist.deployRepr at Hrepr
    icases Hrepr with ⟨#H, -⟩
    iexact H
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsv
  simp only [List.length_map] at Hlen
  have hL : (K.D.ns : Int) = sint.Z dv.Servers'.len := by
    rw [show K.D.ns = K.D.servers.length from rfl, Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
  have hns : K.D.ns ≤ 255 := K.hD.ns_le
  have hlenw : dv.Servers'.len = W64 (K.D.ns : Int) := by word
  -- the server's member of the deployment
  obtain ⟨mm, hmm⟩ : ∃ x, K.D.servers[j - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by show j - 1 < K.D.ns; omega)⟩
  have hcfa : K.D.cfgA[j - 1]? = some mm.conf := by simp [hraft_dist.Deployment.cfgA, hmm]
  have hsra : K.D.srvA.getD (j - 1) go!"" = mm.rpc := by
    simp [hraft_dist.Deployment.srvA, List.getD_eq_getElem?_getD, hmm]
  have hsrm : K.D.srvA.getD (j - 1) go!"" ∈ K.D.srvA := by
    rw [hsra]; simp only [hraft_dist.Deployment.srvA, List.mem_map]; exact ⟨mm, List.mem_of_getElem? hmm, rfl⟩
  iunfold srvShareP at Hsh
  icases Hsh with ⟨#Hcps, #Hra, #Hlp, %Hss, #Hdraw⟩
  obtain ⟨hss, hγ⟩ := Hss
  iunfold srvBoot at Hboot
  icases Hboot with ⟨#Hmu, Hun, #Henv, #Hlog⟩
  icases threadTok_split $$ Htt with ⟨%t, Ht1, -, -, -⟩
  iunfold rgMain at Hmain
  icases Hmain with ⟨#Hos, #Hsi, Hperm, #Hdr, Hhr, #Hds, Hhs, #Hdn0, Hhn, %Hfs, Hdn, Hb0, HF, HFs, Hph⟩
  obtain ⟨hR, hJ, hfr, hfs, hfn⟩ := Hfs
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver $$ []
  · iPkgInit
  ihave #Hrinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  ihave #Hioinit : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Heofv := io.eof_of_init $$ Hioinit
  iunfold errors.newVar at Heofv
  icases Heofv with ⟨%eofl, #Heof, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto_lc 4
  icombine Hlc1 Hlc2 Hlc3 Hlc4 as HlcA
  have hcb : 0 ≤ sint.Z (W64 (j : Int) - W64 1) ∧ sint.Z (W64 (j : Int) - W64 1) < sint.Z dv.Servers'.len := by
    constructor <;> word
  try (rw [ite_eq_left hcb])
  wp_apply (wp_load_slice_index dv.Servers' _ (K.D.servers.map hraft_dist.Member.val) DFrac.discard
      (hraft_dist.Member.val mm) hcb.1) $$ [] as -
  · iframe #; ipureintro
    rw [show (sint.Z (W64 (j : Int) - W64 1)).toNat = j - 1 by word]; simp [hmm]
  try wp_auto
  -- the codec
  wp_apply (lc := 2) wp_Register $$ [Hun] as #Hcs
  · iframe Hun; iframe #
  icombine Hlc1 Hlc2 as HlcB
  -- raft's options
  wp_apply (lc := 2) (wp_raftConfig (W64 (j : Int))) as %cp ⟨%c, Hcp, %Hcfg0⟩
  obtain ⟨Hcfg, Hpvd0⟩ := Hcfg0
  icombine Hlc1 Hlc2 as HlcC
  wp_apply (wp_rnd (W64 2) (by decide)) as %rb %Hrb
  have hcfg' : cfgOk { c with RestoreCommittedLogs' := decide (rb = W64 0) } (sidOf (W64 (j : Int))) := Hcfg
  have hpvd' : ({ c with RestoreCommittedLogs' := decide (rb = W64 0) } : Config).PreVoteDisabled' = false := Hpvd0
  generalize ({ c with RestoreCommittedLogs' := decide (rb = W64 0) } : Config) = c' at hcfg' hpvd' ⊢
  wp_apply (wp_ValidateConfig cp _ (DFrac.own 1) (sidOf (W64 (j : Int)))) $$ [Hcp] as Hcp
  · iframe Hcp; iframe #; ipureintro; exact hcfg'
  -- the marker: `pre` → `unm`, or `rstd` on a marker
  have hperm : ∀ (k : GoString) (q : Qp), (Fs.osCallPerm k q : IProp GF) ⊣⊢
      Fs.osCallPerm k q.half ∗ Fs.osCallPerm k q.half := by
    intro k q
    have h := Fs.osCallPerm_split (L := hG.goose_localGS) k q.half q.half
    rw [Qp.half_add_half] at h
    exact h
  icases (hperm _ _).1 $$ Hperm with ⟨Hp1, Hp2⟩
  icases HlcA with ⟨Hl1, Hl2, Hl3, Hl4⟩
  have hrd := wp_readN0 rg.dn0 (fN0 rg.J) rg.R (1 : Qp).half.half rDir K.D.ns (by omega) hfn rfl
  rw [show (fN0 rg.J).d = rDir from rfl] at hrd
  rw [hlenw]
  wp_apply hrd $$ Hrpkg Hos Hsi Hdn0 Hhn Hp1 [-Hos]
  iapply rg_aupd_wand
  isplitl [Hph Hl1 Hl2 Hb0 HF HFs]
  · iapply (rg_readN0_au K j rg (fun o => iprop(rdPost K j rg o ∨ rgCrashed))) $$ Hinv Hph [Hl1 Hl2] Hb0 HF HFs
    · icombine Hl1 Hl2 as H; iexact H
    iintro %o H; iexact H
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro %s Hpost Hhn Hp1
  generalize n0Of K.D.ns s.cur = o
  -- a crash of this generation is impossible while it runs
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  icases Hpost with (Hpost | Hcr)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imodintro; iframe Hnc
  rw [show n0Res o = PairV #(W64 ((o.getD 0 : Nat) : Int)) #(o.isSome) by cases o <;> rfl]
  wp_auto
  -- the configuration's size: the marker's, or (a first start) from the orchestrator through
  -- `awaitConfDurable` (a future), acknowledged once `persisted` is closed
  ihave #Hcp0 := Hcps
  iunfold confProtos at Hcp0
  ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
    (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (confProto K.γc K.D.ns) ackProto) hcfa) $$ Hcp0
  ipersist n
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (n : Nat) (pc : Loc),
      id_ptr ↦ W64 (j : Int) ∗ n0_ptr ↦ W64 (n : Int) ∗ persisted_ptr ↦ pc ∗ me_ptr ↦ hraft_dist.Member.val mm ∗ ⌜N0Ok K.D.ns n⌝ ∗ chosen K.γc n ∗
      ((⌜o = some n⌝ ∗ rdPost K j rg (some n)) ∨
        (⌜o = none⌝ ∗ rdPost K j rg none ∗ ∃ γp, ownBroadcastChan pc γp iprop(True) .Pending)))))
    $$ [id n0 persisted Hpost me] [-]
  · rcases o with _ | n
    · -- a first start: the drawn size from the orchestrator
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_apply chan.wp_make2 (V := w64) (W64 1) $$ [] as %ch %γch ⟨#Hch, -, Hoc⟩
      · ipureintro; decide
      iapply fupd_wp
      imod start_future (V := w64) ch γch _ (.inr rfl) $$ Hch Hoc with ⟨%γf, #Hfut, HAwait⟩
      imod future_alloc_promise (V := w64) γf ch (confOk (G := hG.goose_globalGS) K.γc K.D.ns) [] $$ Hfut HAwait
        with ⟨Hful, HAwait⟩
      imodintro
      wp_apply (chan.wp_make1 (V := Unit)) as %pc %γp ⟨#Hpch, %Hpcap, Hpown⟩
      iapply fupd_wp
      imod (alloc_broadcast_chan (E := ⊤) iprop(True) γp pc) $$ Hpch Hpown with Hpb
      imodintro
      ihave ⟨Hpb, #Hpu⟩ := broadcast_unknown pc γp iprop(True) $$ Hpb
      try wp_auto
      wp_apply wp_fork $$ [Hful]
      · wp_apply (wp_awaitConfDurable K.γc _ K.D.ns (W64 0) ch pc (by omega)) $$ [Hful]
        · iframe #
          iright
          isplitr; · ipureintro; rfl
          iexact Hful
        itrivial
      wp_apply (wp_future_await (t := go.uint64) γf ch _) $$ [HAwait]
        as %n0v %P %pre %post ⟨%Hsplit, HP, -⟩
      · iframe; iframe #
      have hP : P = confOk (G := hG.goose_globalGS) K.γc K.D.ns := by
        rcases pre with _ | ⟨_, pre⟩
        · simp only [List.nil_append, List.cons.injEq] at Hsplit; exact Hsplit.1.symm
        · simp at Hsplit
      subst hP
      iunfold confOk at HP
      icases HP with ⟨%n, %Hn, #Hc⟩
      obtain ⟨rfl, hn⟩ := Hn
      isplitr; · itrivial
      iexists n, pc
      iframe id n0 persisted me Hc
      isplitr; · ipureintro; exact hn
      iright
      isplitr; · ipureintro; trivial
      iframe Hpost
      iexists γp; iexact Hpb
    · -- a restart: the marker's size
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      unfold rdPost
      icases Hpost with ⟨%g, %I, %v, Hph, %Hp, #Hc, #Hpp, #Hdi, Hrec⟩
      have hn : N0Ok K.D.ns n := Hp.1
      try wp_auto
      wp_apply wp_fork $$ []
      · wp_apply (wp_awaitConfDurable K.γc _ K.D.ns (W64 (n : Int)) _ _ (by omega)) $$ []
        · iframe #
          ileft; ipureintro
          unfold N0Ok at hn
          intro h
          have h2 := congrArg (fun x : w64 => uint.Z x) h
          try simp only at h2
          word
        itrivial
      isplitr; · itrivial
      iexists n, _
      iframe id n0 persisted me Hc
      isplitr; · ipureintro; exact hn
      ileft
      isplitr; · ipureintro; rfl
      dsimp only
      iexists g, I, v
      iframe Hph Hc Hpp Hdi Hrec
      ipureintro; exact Hp
  iintro %v ⟨%hv, %n, %pc, id, n0, persisted, me, %hn, #Hc, Hpost⟩
  subst hv
  wp_auto
  have hn6 : n ≤ K.D.ns := by unfold N0Ok at hn; omega
  obtain ⟨hsrvs, hg, hcv, -⟩ := hγ n hn
  -- the transport, over the wrapped world
  wp_apply (wp_serverAddr (W64 (j : Int)))
  wp_apply (wp_peers dv K.D) as %pm Hpm
  · iframe #
  ihave #Hpeers := peers_okR K n hss $$ []
  · iframe #
  ihave #Htinit : isPkgInit (PROP := IProp GF)
    pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport $$ []
  · iPkgInit
  wp_apply (wp_TNew (sidOf (W64 (j : Int))) pm (DFrac.own 1) (peersUpTo K.D.srvA K.D.ns) _ (K.γs n)
    (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) K.W hraftCodec) $$ [Hpm] as %tr ⟨Hpm, #Htr⟩
  · iframe Hpm; iframe #
    ipureintro; exact ⟨Hb.1, hraftCodecLaws, github_com.hashicorp.raft.raftAnn_trivial_ch _,
      github_com.hashicorp.raft.raftAnn_trivial_back _⟩
  -- the net/rpc server and the transport's receiver
  wp_apply wp_NewServer as %srv ⟨%γs, %γo, #Hsrv, Hso⟩
  wp_apply (wp_Receiver tr (K.γs n) (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) (sidOf (W64 (j : Int))) K.W hraftCodec)
    as %rcv #Hrcv
  · iframe #
  ihave %Hrnn : ⌜rcv ≠ null⌝ $$ [Hrcv]
  · iunfold isRcv at Hrcv
    icases Hrcv with ⟨%t', #Hp, -⟩
    iapply typedPointsto_not_null $$ Hp
  ihave HRr := raftRcv _ rcv _ (raftRcvLaws_svcK _ rcv K.γc K.γs (fun m => snapP (K.γs m) (K.fcs m)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial)
      (sidOf (W64 (j : Int))) n (raftRcvLaws_of wpAE wpIS wpPV wpRV wpTN rcv (K.γs n)
        (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) (sidOf (W64 (j : Int))) K.W hraftCodec)) $$ []
  · isplitr; · ipureintro; exact Hrnn
    isplitr; · iexact Hcs
    isplitr
    · isplitr; · iexact Htinit
      iexact Hrcv
    iexact Hc
  wp_apply (wp_SRegister srv γs γo ∅ hraftCodec (ptrI RaftRPC.ty rcv) (raftSvcK K j) go!"RaftRPC"
      (W8 82) go!"aftRPC" rfl (by decide)) $$ [Hso HRr] as %e1 ⟨%He1, #Hreg1, Hso⟩
  · iframe Hso; iframe #
    isplitr; · ipureintro; simp [GMap.mem_iff]
    unfold raftSvcK
    iexact HRr
  subst He1
  wp_auto
  -- the first configuration's voters are servers `1..n`
  have hok := srvsOkIn_bootSrvs K.D.ns n hn (by omega)
  have hcvg : (K.γs n).cv (K.γs n).g.data = sidsUpTo n := by
    rw [hcv, hg]
    show cfgDec (sidsUpTo K.D.ns) (encodeServers (bootSrvs n)) = sidsUpTo n
    rw [cfgDec_encode _ _ hok, srvVoters_bootSrvs]
  have hmem : sidOf (W64 (j : Int)) ∈ (K.γs n).cv (K.γs n).g.data ↔ j ≤ n := by
    rw [hcvg]
    constructor
    · intro h
      unfold sidsUpTo at h
      simp only [List.mem_map, List.mem_range] at h
      obtain ⟨k, hk, hke⟩ := h
      have := sidOf_inj (k + 1) j (by omega) (by omega) hke
      omega
    · intro h; exact sidOf_mem_sidsUpTo j n ⟨hj1, h⟩
  have hle : ∀ (a b : Nat), a ≤ 255 → b ≤ 255 →
      (uint.Z (W64 (a : Int)) ≤ uint.Z (W64 (b : Int)) ↔ a ≤ b) := by
    intro a b ha hb
    have e1 : uint.Z (W64 (a : Int)) = a := by word
    have e2 : uint.Z (W64 (b : Int)) = b := by word
    rw [e1, e2]; omega
  ihave #Hdpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk $$ []
  · iPkgInit
  ihave #Hdurpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable $$ []
  · iPkgInit
  ipersist conf
  ipersist trans
  ipersist id
  ipersist n0
  ipersist dir
  -- the stores: empty (a first start, then the bootstrap and the marker) or the files' (a restart)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (g : DiskGen) (gs : SnapGen) (dp sp : Loc),
      d_ptr ↦□ dp ∗ snaps_ptr ↦□ sp ∗ isDisk g dp (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗
      isSnaps gs sp (rgQc K j n rg) (token rg.γFs) ∗ srvPkgP K n j ∗ £ 1 ∗ £ 1 ∗
      cp ↦ c' ∗ rtok t ∗ me_ptr ↦ hraft_dist.Member.val mm ∗ (rgPh rg (.marked n g gs) ∨ rgPh rg (.rst n g gs)))))
    $$ [d snaps persisted me Hpost Hhr Hhs Hhn Hp1 Hp2 Hl3 Hl4 HlcB HlcC Hcp Ht1] [-]
  · icases Hpost with (⟨%ho, Hpost⟩ | ⟨%ho, Hpost, %γp, Hpb⟩)
    · -- a restart: `Open`, `OpenSnaps` (`rstd` → `rst`)
      subst ho
      simp only [Option.isSome_some]
      wp_auto
      dsimp only [rdPost]
      icases Hpost with ⟨%g, %I, %v, Hph, %Hp, -, #Hpp, #Hdi, Hrec⟩
      obtain ⟨-, hgd, hgf, hgR, hI, hv⟩ := Hp
      icases (hperm _ _).1 $$ Hp2 with ⟨Hq1, Hq2⟩
      have hO := wp_Open g (1 : Qp).half.half.half rDir (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) I (by rw [hgf]; exact hfr)
        (by rw [hgf]; rfl) hI
      rw [hgd, hgf, hgR, show (fRaft rg.J).d = rDir from rfl] at hO
      wp_apply hO $$ Hdpkg Hos Hsi Hdr Hdi Hrec Hhr Hq1 as %dp #Hd
      have hOS := wp_OpenSnaps rg.ds (fSnap rg.J) rg.R (1 : Qp).half.half.half rDir (rgQc K j n rg) (token rg.γFs) v hfs rfl
      rw [show (fSnap rg.J).d = rDir from rfl] at hOS
      wp_apply hOS $$ Hdpkg Hos Hsi Hds Hhs Hq2 [-Hos]
      iapply (rg_opensnaps_au K j rg n g v hv _) $$ Hinv Hph HlcC
      iintro %gs %sp Hor #Hsn
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      icases Hor with (⟨Hph, %Hgs⟩ | Hcr)
      rotate_left
      · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
      imodintro; iframe Hnc
      iapply wp_fupd
      wp_auto
      ipersist d
      ipersist snaps
      imodintro
      isplitr; · itrivial
      iexists g, gs, dp, sp
      iframe d snaps Hd Hsn Hpp Hl3 Hl4 Hcp Ht1 me
      iright; iexact Hph
    · -- a first start: the package, the stores booted empty, the bootstrap, the marker
      subst ho
      simp only [Option.isSome_none]
      wp_auto
      dsimp only [rdPost]
      icases Hpost with ⟨Hph, Hb0, HF, HFs⟩
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      imod (rg_unm_fresh K j rg n ⟨hj1, hj2⟩ hn) $$ Hinv Hph Hl3 Hl4 HlcB Hdraw Hc HF HFs Hnc with ⟨Hnc, Hfp⟩
      imodintro; iframe Hnc
      iunfold freshPost at Hfp
      icases Hfp with ⟨%g, %gs, Hph, %Hg, #Hpp, #Hdi, Hrec, Hl, Hs, #Hsi', Hrecs, Hso⟩
      obtain ⟨hgd, hgf, hgR, hsd, hsf, hsR⟩ := Hg
      icases (hperm _ _).1 $$ Hp2 with ⟨Hq1, Hq2⟩
      have hF := wp_Fresh g (1 : Qp).half.half.half rDir (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) (by rw [hgf]; exact hfr)
        (by rw [hgf]; rfl)
      rw [hgd, hgf, hgR, show (fRaft rg.J).d = rDir from rfl] at hF
      wp_apply (lc := 2) hF $$ Hdpkg Hos Hsi Hdr Hdi Hrec Hhr Hq1 as %dp #Hd HF
      icombine Hlc1 Hlc2 as HlcM
      have hFS := wp_FreshSnaps gs (1 : Qp).half.half.half rDir (rgQc K j n rg) (token rg.γFs) (by rw [hsf]; exact hfs)
        (by rw [hsf]; rfl)
      rw [hsd, hsf, hsR, show (fSnap rg.J).d = rDir from rfl] at hFS
      wp_apply (lc := 2) hFS $$ Hdpkg Hos Hsi Hds Hsi' Hrecs Hhs Hq2 as %sp #Hsn HFs
      ipersist d
      ipersist snaps
      -- the stores' contracts over the generation's families (the bootstrap's lend)
      ihave #HLS := disk_isLogStore wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog
        wp_DeleteRange wp_StageCommitIndex wp_GetCommitIndex g dp _ _ _ $$ Hd
      ihave #HST := disk_isStableStore wp_GetUint64 wp_SetUint64 wp_Get wp_Set g dp _ _ _ $$ Hd
      ihave #HSS := snaps_isSnapStore wp_Create wp_List wp_SOpen wp_KWrite wp_KClose wp_KCancel wp_KID gs sp
        (rgQc K j n rg) (token rg.γFs) _ (rgQc_hQc K j n rg) $$ [Hsn Heof]
      · iframe #
      icases bootLend_split rg $$ Hb0 with ⟨Hbk, Hb1, Hb2⟩
      -- servers `1..n` bootstrap the first configuration; the others start empty
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ sst : StableAbs, cp ↦ c' ∗
          diskOwnL g (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst).A ∗ diskOwnS g sst ∗ snapsOwn gs none ∗
          rtok t ∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) ∗ ⌜bootSst K n j sst⌝)))
        $$ [Hcp Hl Hs Hso Ht1 Hbk Hb1 Hb2] [-]
      · wp_if_destruct
        · have hin : sidOf (W64 (j : Int)) ∈ (K.γs n).cv (K.γs n).g.data :=
            hmem.2 ((hle j n (by omega) (by omega)).1 Hif)
          wp_apply (wp_bootConfiguration n (by omega)) as %cfgv Hcfgv
          wp_apply (wp_BootstrapCluster (rgWl K j n rg) (rgWs K j n rg) (rgQc K j n rg) cp c' ⟨_, #dp⟩ ⟨_, #dp⟩
            ⟨_, #sp⟩ _ cfgv (bootSrvs n) (DFrac.own 1) (K.γs n) (sidOf (W64 (j : Int))) (diskOwnL g)
            (diskOwnS g) (snapsOwn gs) _ ⟨∅, ∅⟩ t)
            $$ [$Hcp $HLS $HST $HSS $Hcfgv $Hl $Hs $Hso $Ht1 Hb1 Hb2] as ⟨Hcp, -, Hl, Hs, Hso, HWs, HWl, Ht1⟩
          · isplitr; · ipureintro; exact hcfg'
            isplitr
            · ipureintro
              refine ⟨?_, ?_, ?_⟩
              · show srvsOkIn (K.γs n).srvs (bootSrvs n); rw [hsrvs]; exact hok
              · rw [hsrvs]; exact sidsUpTo_nodup _ (by omega)
              · rw [hsrvs]; exact List.ne_nil_of_length_pos (by rw [sidsUpTo_length]; exact K.hD.ns_pos)
            isplitr; · ipureintro; rfl
            isplitl [Hb1]
            · unfold rgWs; iright; iexact Hb1
            · unfold rgWl; iright; iexact Hb2
          icases rgWs_lend K j n rg _ $$ [Hbk HWs] with ⟨Hbk, Hb1⟩
          · iframe
          icases rgWl_lend K j n rg _ $$ [Hbk HWl] with ⟨Hbk, Hb2⟩
          · iframe
          ihave Hb0 := bootLend_join rg $$ [Hbk Hb1 Hb2]
          · iframe
          isplitr; · itrivial
          iexists _
          iframe Hcp Hs Hso Ht1 Hb0
          have hinit : (initSrv (K.γs n).cv (K.γs n).g (sidOf (W64 (j : Int)))).log =
              [genesisOf (bootSrvs n)] := by
            unfold initSrv; rw [if_pos hin, hg]
          unfold freshDur sidJ
          dsimp only
          rw [hinit]
          iframe Hl
          ipureintro
          unfold bootSst sidJ
          rw [if_pos hin]
          constructor <;> simp
        · have hnin : sidOf (W64 (j : Int)) ∉ (K.γs n).cv (K.γs n).g.data := fun h =>
            Hif ((hle j n (by omega) (by omega)).2 (hmem.1 h))
          ihave Hb0 := bootLend_join rg $$ [Hbk Hb1 Hb2]
          · iframe
          isplitr; · itrivial
          iexists ⟨∅, ∅⟩
          iframe Hcp Hs Hso Ht1 Hb0
          have hinit : (initSrv (K.γs n).cv (K.γs n).g (sidOf (W64 (j : Int)))).log = [] := by
            unfold initSrv; rw [if_neg hnin]
          unfold freshDur sidJ
          dsimp only
          rw [hinit, show LogAbs.empty.store 1 [] = LogAbs.empty from rfl]
          iframe Hl
          ipureintro
          unfold bootSst sidJ
          rw [if_neg hnin]
          constructor <;> rfl
      iintro %v ⟨%hv, %sst, Hcp, Hl, Hs, Hso, Ht1, Hb0, %Hsst⟩
      subst hv
      imod (dghostVar_update (1 : Nat) rg.γb (0 : Nat)) $$ Hb0 with Hb1
      wp_auto
      -- the marker (`fresh` → `mark` → `marked`), then `persisted`
      wp_apply (wp_n0File rDir)
      wp_apply wp_slice_literal (V := w8) [W8 (uint.Z (W64 (n : Int)))] _
      try (isplitr; · ipureintro; rfl)
      iintro %bsl ⟨Hbsl, -⟩
      wp_apply (wp_bytes_to_string _ [W8 (uint.Z (W64 (n : Int)))] (DFrac.own 1)) $$ [$Hbsl] as -
      rw [show W8 (uint.Z (W64 (n : Int))) = W8 (n : Int) by word]
      have hW := wp_Write rg.dn0 (fN0 rg.J) rg.R (1 : Qp).half.half [W8 (n : Int)] hfn (by simp)
      rw [show (fN0 rg.J).name = rDir ++ go!"/n0" from rfl, show (fN0 rg.J).d = rDir from rfl] at hW
      wp_apply hW $$ Hdurpkg Hos Hsi Hdn0 Hhn Hp1 [-Hos]
      iapply (rg_mark_au K j rg n g gs sst Hsst hn _) $$ Hinv Hph HlcM Hl Hs Hso Hb1 HF HFs
      iintro Hph Hhn Hp1
      wp_auto
      wp_apply (wp_broadcast_chan_close pc γp iprop(True)) $$ [Hpb] as Hpb
      · iframe Hpb; iintro !>; itrivial
      isplitr; · itrivial
      iexists g, gs, dp, sp
      iframe d snaps Hd Hsn Hpp Hlc1 Hlc2 Hcp Ht1 me
      ileft; iexact Hph
  iintro %v ⟨%hv, %g, %gs, %dp, %sp, #d, #snaps, #Hd, #Hsn, #Hpp, Hm1, Hm2, Hcp, Ht1, me, Hph⟩
  subst hv
  wp_auto
  -- the FSM
  ihave #Hpp' := Hpp
  iunfold srvPkgP at Hpp'
  icases Hpp' with ⟨#HI, #Hisrv, #Hfr, #Hls, #Hii⟩
  ihave #Hdb := durBound_ofR (K.γs n) (sidOf (W64 (j : Int))) $$ []
  · iframe #
  ihave #Hsvinit : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.service $$ []
  · iPkgInit
  iapply fupd_wp
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%alb, Halb, -⟩
  imodintro
  wp_apply (wp_NewStore (K.γs n) (K.fcs n) (sidOf (W64 (j : Int))) alb) $$ [Halb] as %fsm ⟨#HisSt, Hfo⟩
  · iframe Halb; iframe #
  ihave #HFSM := store_isFSM wp_SApply wp_SSnapshot wp_SRestore wp_SPersist wp_SRelease
    wp_SStoreConfiguration (K.γs n) RaftHooks.trivial (K.fcs n) alb (sidOf (W64 (j : Int))) fsm
    (github_com.hashicorp.raft.cidxLb (rcOf K n g gs alb rg.dn)) $$ []
  · iframe #
  -- raft armed at the generation's names (`marked`/`rst` → `armed`)
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave HX : iprop(|NC={⊤}=> ∃ X : SrvDur, ⌜RecOk X⌝ ∗ rgPh rg (.armed n g gs alb) ∗ armedP rg ∗
      srvDurInvRaw (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) ∗ armPost (rcOf K n g gs alb rg.dn) X)
    $$ [Hph Hm1 Hm2 Hdn]
  · icases Hph with (Hph | Hph)
    · iintro Hnc
      imod (rg_arm_fresh K j rg n g gs alb) $$ Hinv Hph Hm1 Hm2 Hdn Hnc with ⟨Hnc, %sst, %-, Hph, #Ha, #Hdi, Hap⟩
      imodintro
      iframe Hnc
      iexists freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst
      iframe Hph Ha Hdi Hap
      ipureintro; exact RecOk_fresh _ _ _ _
    · iapply (rg_arm_rst K j rg n g gs alb) $$ Hinv Hph Hm1 Hm2 Hdn
  imod HX $$ Hnc with ⟨Hnc, %X, %HRec, Hph, #Ha, #Hdi, Hap⟩
  imodintro; iframe Hnc
  -- the stores' contracts over raft's window families
  ihave #HLS0 := disk_isLogStore wp_LastIndex wp_FirstIndex wp_GetLog wp_StoreLogs wp_StoreLog
    wp_DeleteRange wp_StageCommitIndex wp_GetCommitIndex g dp _ _ _ $$ Hd
  ihave #HLS := rg_isLogStore K j n rg (rcOf K n g gs alb rg.dn) rfl rfl rfl rfl _ _ $$ [HLS0 Ha]
  · iframe #
  ihave #HST0 := disk_isStableStore wp_GetUint64 wp_SetUint64 wp_Get wp_Set g dp _ _ _ $$ Hd
  ihave #HST := rg_isStableStore K j n rg (rcOf K n g gs alb rg.dn) rfl rfl rfl _ _ $$ [HST0 Ha]
  · iframe #
  ihave #HSS0 := snaps_isSnapStore wp_Create wp_List wp_SOpen wp_KWrite wp_KClose wp_KCancel wp_KID gs sp
    (rgQc K j n rg) (token rg.γFs) _ (rgQc_hQc K j n rg) $$ [Hsn Heof]
  · iframe #
  ihave #HSS := rg_isSnapStore K j n rg (rcOf K n g gs alb rg.dn) rfl rfl _ _ _ $$ [HSS0 Ha]
  · iframe #
  ihave #HLF := disk_isLogStoreFirst wp_FirstIndex g dp _ _ _ $$ Hd
  -- (#68 H2b, hook R9) the stores with the trivial hooks' tokens, and the kit's image law
  ihave #HLS := isLogStore_triv _ _ _ (sidOf (W64 (j : Int))) $$ HLS
  ihave #HST := isStableStore_trivW _ _ (K.γs n) (rcOf K n g gs alb rg.dn) (sidOf (W64 (j : Int))) rfl $$ HST
  ihave #HIL := imgLaw_inv (K.γs n) (snapsOwn gs) (sidOf (W64 (j : Int))) $$ Hii
  ihave #Htie := github_com.hashicorp.raft.RaftHooks.tie_trivial (GF := GF) (sidOf (W64 (j : Int))) rg.dn.pw
  ihave #HtieC := github_com.hashicorp.raft.RaftHooks.tieC_trivial (GF := GF) (sidOf (W64 (j : Int))) rg.dn.ci
  icases Transport_isTransport wp_TConsumer wp_TLocalAddr wp_TEncodePeer wp_TDecodePeer
    wp_TSetHeartbeatHandler wp_TAppendEntriesPipeline wp_TAppendEntries wp_TRequestVote
    wp_TRequestPreVote wp_TInstallSnapshot wp_TTimeoutNow tr (K.γs n) (snapP (K.γs n) (K.fcs n)) (github_com.hashicorp.raft.raftAnn github_com.hashicorp.raft.RaftHooks.trivial) rfl
    (sidOf (W64 (j : Int))) K.W hraftCodec false $$ [Htinit Htr] with ⟨%rpcCh, #HT⟩
  · iframe #
  unfold armPost
  icases Hap with ⟨Hsvp, Hstvs, Htv, Hcv, Hap1, Hap2, Hcomp, Hpend, Hpw, Hboot⟩
  have hNR := wp_NewRaft hTB cp c' ⟨Store.ty.PointerType, #fsm⟩ ⟨Disk.ty.PointerType, #dp⟩
      ⟨Disk.ty.PointerType, #dp⟩ ⟨Snaps.ty.PointerType, #sp⟩ ⟨rpctransport.Transport.ty.PointerType, #tr⟩ rpcCh
      (K.γs n) (sidOf (W64 (j : Int))) (rcOf K n g gs alb rg.dn) (interface.mkOk errors.errorString.ty.PointerType #eofl)
      X t
  ihave #HT := HT $$ %(github_com.hashicorp.raft.cidxProvLe (K.γs n) (rcOf K n g gs alb rg.dn) (sidOf (W64 (j : Int))))
  simp only [rcOf] at hNR ⊢
  ihave #Hsnn : github_com.hashicorp.raft.snapNone (GF := GF) (snapsOwn gs) github_com.hashicorp.raft.RaftHooks.trivial.noSnap $$ []
  · rw [show (github_com.hashicorp.raft.RaftHooks.trivial (GF := GF)).noSnap = false from rfl]
    iapply github_com.hashicorp.raft.snapNone_false
  wp_apply hNR
    $$ [$Hcp $HFSM $HLS $HST $HSS $Hsnn $Heof $HT $HI $HIL $Htie $HtieC $Hisrv $Hdi $Hsvp $Hstvs $Htv $Hcv $Hap1 $Hap2
      $Hcomp $Hpend $Hpw $Hboot $Hfo $Ht1 $HLF] as %r ⟨⟨%names, #Hraft⟩, Hcp, Ht1⟩
  · isplitr; · iapply role_trivial
    isplitr; · iapply ready_trivial
    isplitr; · iapply tnSt_trivial
    isplitr; · iapply pvSt_trivial
    isplitr; · ipureintro; exact ⟨hcfg', hpvd', respLaw_trivial _ _ _ rfl⟩
    isplitr; · iapply roleLaw_trivial _ _ _ rfl
    isplitr; · ipureintro; exact store_fsmNotBatching fsm
    isplitr; · ipureintro; go_type_set
    isplitr; · ipureintro; exact Or.inr (by go_type_set)
    isplitr; · iright; iapply boot_trivial
    isplitr; · ipureintro; go_type_set
    isplitr; · ipureintro; exact HRec
    ipureintro
    refine ⟨?_, ⟨bootSrvs n, ?_, hg⟩⟩
    · rw [hcv, hsrvs]
    · show srvsOkIn (K.γs n).srvs (bootSrvs n); rw [hsrvs]; exact hok
  try wp_auto
  -- the API
  wp_apply (wp_New r fsm _ _ (K.γs n) (⟨diskOwnL g, snapsOwn gs, snapP (K.γs n) (K.fcs n), diskOwnS g, fsmOwn alb,
        respP (K.γs n) (K.fcs n) alb, names, rg.dn, true, false, RaftHooks.trivial⟩ : RCtx GF) (sidOf (W64 (j : Int)))
      (K.fcs n) alb) as %api ⟨#Hapi, %Hann⟩
  · iframe #; ipureintro; rfl
  ihave HRa := apiRcv _ api _ (apiRcvLaws_svcK _ api K n (apiRcvLaws_of wpAp wpAV wpAN wpDV wpRS wpLT
      wpSn api (K.γs n) (⟨diskOwnL g, snapsOwn gs, snapP (K.γs n) (K.fcs n), diskOwnS g, fsmOwn alb,
        respP (K.γs n) (K.fcs n) alb, names, rg.dn, true, false, RaftHooks.trivial⟩ : RCtx GF) (sidOf (W64 (j : Int)))
      (K.fcs n) alb wpRd wpSt)) $$ []
  · isplitr; · ipureintro; exact Hann
    isplitr; · iexact Hcs
    isplitr
    · isplitr; · iexact Hsvinit
      iexact Hapi
    iexact Hc
  wp_apply (wp_SRegister srv γs γo _ hraftCodec (ptrI service.API.ty api) (apiSvcK K) go!"API"
      (W8 65) go!"PI" rfl (by decide)) $$ [Hso HRa] as %e2 ⟨%He2, #Hreg2, Hso⟩
  · iframe Hso; iframe #
    isplitr; · ipureintro; simp [GMap.mem_iff]
    unfold apiSvcK
    iexact HRa
  subst He2
  try wp_auto
  -- serve: `listen` at the server's address, `Accept` on a goroutine of its own
  rw [← hsra]
  have haok : addrOk (K.D.srvA.getD (j - 1) go!"") = true := K.hD.srvA_ok _ hsrm
  wp_apply (wp_listen (K.D.srvA.getD (j - 1) go!"")) as %lv ⟨%l, #Hli, Hnl, #Hla⟩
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
  imod (lisInv_alloc ⊤ _ l (K.D.srvA.getD (j - 1) go!"") true) $$ Hnl with #Hlinv
  imodintro
  ihave #Hon := netLisAt_on _ l _ $$ Hla
  wp_apply wp_fork $$ []
  · wp_apply (wp_Accept srv γs hraftCodec K.W (K.D.srvA.getD (j - 1) go!"") lv l) $$ []
    · iframe #
      isplitr; · ipureintro; exact Hb.2
      isplitr; · iapply net.rpc.isServerO_any $$ Hsrv
      imodintro
      iintro %a ⟨%hok, %hacc⟩
      have ha : a = K.D.srvA.getD (j - 1) go!"" := ((lisAccepts_addrOk haok).1 hacc).symm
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
          unfold raftSvcK
          iapply svcK_errOk $$ []
          iintro !> %m
          iapply raftSvc_errOk
        · rw [if_neg hr] at h
          by_cases ha : svc = go!"API"
          · rw [if_pos ha] at h
            cases h
            subst ha
            iframe Hreg2
            unfold apiSvcK
            iapply svcKE_errOk K.γc apiArgsOk _ n $$ [Hc]
            iframe Hc
            iapply apiSvc_errOk
          · rw [if_neg ha] at h
            cases h
    itrivial
  wp_for
  try (rw [if_pos (by simp)])
  wp_apply time.wp_Sleep
  wp_for_post
  iframe

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
