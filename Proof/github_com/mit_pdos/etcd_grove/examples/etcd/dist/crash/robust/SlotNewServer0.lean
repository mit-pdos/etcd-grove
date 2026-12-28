/- Lean-first (no Rocq counterpart).

**(4) without `wal.Exist` at `I_slot`** (#99 boot9, 2026-12-20; the lead's ruling (b) for the boot-only program
`MainBootOnly`, which calls `NewServer` directly): `slotNS_fresh0`/`slotNS_crashed0`, the `nsStepB0` twins of
`SlotNewServerF.slotNS_fresh` (its `Exist` step dropped) and `SlotNewServerC.slotNS_crashed` (over `NewServer.arm.law`,
the crashed case without the folded `Exist`, in place of `armE`). Their bodies are those files' past the step.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section ns

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

set_option maxHeartbeats 6400000 in
/-- **(4) at a first start** (`code` at `.fresh` at the cluster's contexts): today's first arm past the slot's closing. -/
theorem slotNS_fresh0
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (h2 : receiptBound etcdDistGF ≤ etcdSteps)
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (L : GooseLocalGS etcdDistGF) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (r γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (h3 : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) → memberNmOk (memberClD c d boot).γk ρ →
    ρ.rd.raft = ⟨{ (memberClD c d boot).γ with reg := r }, [], W64 0⟩ → ρ.rd.kv.au = false →
    ⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗ memberDistFacts c d boot i -∗
      srvMemberDir (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        { (memberClD c d boot).γ with reg := r } ρ (memberIdD d i) (memberCfgD d i).DataDir' (.fresh (distCtxs d)) -∗
      srvRaftLogInv ρ.rd.raft -∗ srvReqIds ρ E₀ (memberIdD d i) -∗ MemberDir.kvMember ρ E₀ -∗
      nsStepB0 (fun srv ρ E₀ γl => memberBuiltLK true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i)
          (2 ^ 48 - 1) false .none γl) (fun _ => True) cv lg (d.members.map peerOf) (c.view false) false
        (fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff Hkc hraft hrau
  iintro #Hpk #Hzlg #Hcfg #Hdf Hmd #Hsrl Hids Hkvm
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at h2; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdir : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  -- the cluster outside raft's no-snapshot mode and the lease mode `.none` (`memberClOk`, `memberNmOk`)
  have Hnsn : ¬ clusterNoSnap ({ (memberClD c d boot).γ with reg := r } : SrvRaft).cl := Hcok.2.2.2.2.2.2.2.2.2.2.1
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by
    rw [Hkc.1.2.2.2.2.2.2.2.2.1, Hcok.2.2.2.2.2.2.2.2.1]; exact lease.runCfg_none
  -- the member's network names, an atom (as `member_crash_boot`'s `γn`)
  generalize hγn' : memberNet (hG := hG) c.net (dirD d) c.γ c.γk = γn
  have hγn := hγn'.symm
  have Hγndir : γn.dir = dirD d := by rw [hγn]; rfl
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  iunfold nsStepB0
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φ' Hpre HΦ'
  imod (lessorSlot_allocH (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  -- (P4-25) `bootstrap`'s contract at the member's registry `r` (`bootPremiseDist`, as `MainLogger.wp_proof`)
  -- (P4-31) `bootstrap`'s spec at the ambient instance `hG` (not `atCtx ⟨fl, lctx, …⟩`)
  have wpBD : ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := hG) :=
    hBK ⟨fl, lctx, nh, gs, th, cr⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at h2; omega⟩
  obtain ⟨Hidr, HU⟩ := (BootGoD.of_wf Hd).go (gmOf m) (memberIdD d i)
    (by rw [hidm']; exact gms_zip_mem d i m hm)
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hbp := bootPremiseDistK_of_firstK wpBD (2 ^ 48 - 1)
      (distPs d) (LogEntry.toEntries boot 0) (distCtxs d) (dirD d) d.token (gmOf m).Name'
      (urlsN (gmsD d) (gmOf m)) (memberIdD d i) ⟨inferInstance, inferInstance, inferInstance⟩
      ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr
      (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc)
      Hfips Hidr HU ⟨boot, Hbf.boot, rfl⟩ $$ Pesrv
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  -- (#84 S4) the member's network's HTTP side, from the start's peer facts
  have Hγn0 : γn.N = srvNet ({ (memberClD c d boot).γ with reg := r } : SrvRaft) ∧ γn.dir = dirD d :=
    ⟨by rw [hγn]; rfl, Hγndir⟩
  ihave #Hnet : netHttpOk γn (memberIdD d i) $$ []
  · rw [hγn]
    iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hdd : cfg.DataDir' = (memberCfgD d i).DataDir' := by
    rw [Hcfgeq]; simp only [memberCfgD, memberDirCfg, members_getD d i m hm]; rfl
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- the deployment's pure facts (`MainLogger.lean:107-142`)
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have HnL : m.name.length ≤ 200 := by
    have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
  have Hdok : netDirOk (dirD d) := dirD_ok Hd
  have Hmm : m ∈ d.members := List.mem_of_getElem? hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcfit : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
    (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  have hblen : boot.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hret : d.cfg.retention = W64 0 := by
    have h := Hcls.2.2
    word
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  have HLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold etcdThreads srvLevelK srvRevokeK; omega
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
    intro k hk
    have h := (Hdom k).1 hk
    rw [peerOf_names] at h
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
    exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ (memberClD c d boot).γ with reg := r } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧
        go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn)) $$ []
  · imodintro
    iintro %pid %a %ha
    rw [hγn]
    iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
    iexact Hpaf
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  -- the WAL's fresh slot and the keep slot at the configuration's data directory
  rw [← hdd]
  -- `NewServer` by the one triple's case `(gen, fresh)` (`NewServer.arm.law`), at auth off and the names'
  -- compaction mode, the key `srvKeyF ρ`, the frame `R := emp` (one-spec M3, 2026-12-06: until then the
  -- crash-aware law's fresh arm `specArmF_distK`)
  -- (P4-31) the law at the ambient instance `hG` (`atCtx ⟨fl, lctx, …⟩` is it only up to unfolding, which the
  -- precondition's `isPkgInit` against `Pesrv` does not finish)
  have hNSa : NewServer.arm.law (GF := etcdDistGF) (hG := hG)
      (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr
        (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
      (.fresh (distCtxs d)) :=
    hNSF ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr (distCtxs d)
  (try wp_auto)
  -- (P4-29) back to the hypotheses' form of the configuration (`wp_auto` reduced `configOf`'s fields):
  -- at the reduced form, `wp_apply`'s unification with the spec runs out of memory
  rw [show memberCfg
        { Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token,
          CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
          CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime,
          CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota, StopAfter' := m.stopAfter, Discovery' := slice.nil } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
      memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
          CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
  -- (no-mode N3 m5a) this generation's fresh auth names (every server is built at `.on γa`)
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  have wpNS2 := hNSa (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
          CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp)) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      { (memberClD c d boot).γ with reg := r } (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      γn (dirD d) .none γl γa iprop(emp) trivial
  -- (P4-30) the configuration an atom, so that `wp_apply`'s unification does not unfold its value
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
            CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
            CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
            InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  iapply wpNS2 $$ [Htok Hmd Hids Hkvm Hlh Hls Hγa]
  · iunfold bootPremiseDistK at Hbp
    subst hcfgv
    -- (P4-30) framed one by one (a bare `iframe` on this context does not finish); the bundles by their
    -- introduction laws
    isplitr
    · iapply (MemberDir.envOk_intro (GF := etcdDistGF) (hG := hG) HEnvOff Htb Hrb48 Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (GF := etcdDistGF) (hG := hG) (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { (memberClD c d boot).γ with reg := r }
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr Hkc.1 (memberClOk.lt Hcok)).1
          (etcdstart.memberLtOk_of_kvCongr Hkc.1 (memberClOk.lt Hcok)).2)
        ((bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg)
        hraft Hγb.2 (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl)
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdir)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name HnL) HrbN HwbN)
      isplitr
      · iExactEq Hfg; rfl
      isplitr
      · iExactEq Hflc; rfl
      isplitr
      · iExactEq Hzlg; rfl
      iunfold bootCfgRO
      isplitr
      · iExactEq Hpu; rfl
      isplitr
      · iExactEq Hcu; rfl
      isplitr
      · iExactEq Hclm; rfl
      isplitr
      · iExactEq Hsls'; rfl
      ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
    isplitr
    · simp only [MemberDir.bootContract]
      iapply Hbp
      · ipureintro
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, Hcok.2.2.2.2.2.2.2.1,
          (by show c.γ.rule = _; rw [Hγb.2, Hγb.1]), Hγb.1⟩
      · iunfold bootRTOk
        iexists γn
        isplitr
        · iexact Hpeers
        · iapply noProxyEnv_http $$ Hnp
    isplitl [Htok]
    · iexact Htok
    -- the data directory held by the generation's keep slot (`srvMemberDir (gen …) (fresh _)`)
    isplitl [Hmd]
    · iExactEq Hmd; rfl
    isplitr
    · iexact Hsrl
    isplitl [Hids]
    · iexact Hids
    isplitl [Hkvm]
    · iexact Hkvm
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro (GF := etcdDistGF) γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (GF := etcdDistGF) (hG := hG) γn _ _ (memberIdD d i) (dirD d) Hγn0.1 Hγn0.2 Hdok
        (by show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc))
      isplitr
      · iexact Hnet
      rw [hγn]
      iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  iintro !> %srv %err Hres
  -- the post: the error arm as is; on success, `isServerBuiltC` from the built part at the start point
  -- (`srvBuiltS`: at a first start `A' = []`, so `startKV false _ [] = bootKV`) and the stop's slot
  -- (`srvStop.slot_intro`), into `memberBuiltLK true` (the keep's phase half and row facts dropped)
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ,
    %at₀, %A', %D', %k0, %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, -⟩)⟩
  · iapply HΦ'
    ileft
    isplitr
    · ipureintro; exact Herr
    iexact Htok
  subst Herr
  obtain ⟨HEa, HEam, HEl, HdsS⟩ := HE
  simp only [dsStart] at HdsS
  obtain ⟨rfl, rfl⟩ := HdsS
  iunfold MemberDir.srvServed at Hserved
  icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, HCR, Hrc, #Hcca, -⟩
  iunfold MemberDir.netUp at Hnetup
  icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
  iunfold MemberDir.srvLeaseRun at Hlrun
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
  icases (BI.persistent_entails_left (lease.srvInvAt_peerRt srv E _ _)) $$ Hli with ⟨Hli, #Hprt⟩
  ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  -- (#99 boot9) the storage facts of `srvCheckFacts`, kept from the built row (`srvBuiltRC_storage`)
  iunfold MemberDir.srvBuiltS at Hbuilt
  icases CorruptionCheck.srvBuiltRC_storage (by rw [Hkc.1.2.2.1, Hcok.2.2.2.2.2.1]; rfl) $$ Hbuilt with ⟨Hbuilt, #Hst⟩
  icases Hst with ⟨#Hai, #Hsi⟩
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  -- (#99 boot9, as `member_crash_boot`) the corruption checks' resources (`srvCorruptRes_initCheck`): the running
  -- monitors' for the row, and the initial check, valid at either `Exist` answer
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨by rw [hraft]; try rfl, Hkc.1.2.1, Hkc.1.2.2.1, Hkc.1.2.2.2.1⟩
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · iapply (CorruptionCheck.srvCheckFacts_of_dir γn
        (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d) _ _ ρ.rd
        (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok)
    rw [hγn]
    iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
    isplitr
    · iexact Hpaf
    iexact Hnp
  icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf
      (srvStop.keep_borrow (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _)
      $$ [HCR] Hkeep with ⟨Hcres, Hic⟩
  · iframe Hcf HCR
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨⟨Hkc.1, hmemOf⟩, trivial⟩
  iright
  iapply Hic
  iintro Hkeep
  ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) at₀ (W64 0) bootKVOn (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
      $$ [Hbuilt Hkeep]
  · iunfold isServerBuiltC
    isplitl [Hbuilt]
    · iExactEq Hbuilt; rfl
    iapply (srvStop.slot_intro srv _ E γrn γk _ rfl) $$ Hkeep
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
        (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)) (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
        rfl rfl (by exact Hct) rfl HLv)
    iframe Hcres Hstk
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iExactEq Hmf; rfl
    isplitr
    · iexact Hfgc
    iExactEq Hmw; rfl
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey γn γk) (srvTrStopK γk)), at₀,
    (W64 0), bootKVOn, γa, k0
  isplitr
  · ipureintro; exact ⟨HEa, HEam, hrau, rfl, ⟨rfl, rfl, rfl⟩, rfl, HEl, rfl⟩
  isplitr
  · iexact Hwb
  isplitl [Hsb]
  · iexact Hsb
  isplitl [Hserve]
  · iExactEq Hserve; rfl
  isplitl [Hsv]
  · iexact Hsv
  isplitl [HmonR]
  · iexact HmonR
  isplitl [Hlgm]
  · iexact Hlgm
  isplitl [Hrc]
  · iexact Hrc
  isplitr
  · iexact Hnm
  isplitl [Htokp]
  · iexact Htokp
  isplitl [HServeR]
  · simp only [memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
    iexact HServeR
  isplitl [Hlr]
  · iexact Hlr
  -- (#84 part 2, B) the TLS fallback off: `memberCfg` leaves `ClientCertAuthEnabled` false
  iExactEq Hcca <;> rfl

set_option maxHeartbeats 6400000 in
/-- **(4) at a crash image** (`code` at `.crashed w`): today's restart arm past the slot's closing. -/
theorem slotNS_crashed0
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (h2 : receiptBound etcdDistGF ≤ etcdSteps)
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (L : GooseLocalGS etcdDistGF) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (r γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (w : DirImage)
    (hL : L.goose_go_local_context = lctx)
    (h3 : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) → memberNmOk (memberClD c d boot).γk ρ → srvModeOk (.crashed w) ρ.rd.kv →
    ρ.rd.raft = ⟨{ (memberClD c d boot).γ with reg := r }, [], W64 0⟩ → ρ.rd.kv.au = false →
    ⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗ memberDistFacts c d boot i -∗
      srvMemberDir (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        { (memberClD c d boot).γ with reg := r } ρ (memberIdD d i) (memberCfgD d i).DataDir' (.crashed w) -∗
      srvRaftLogInv ρ.rd.raft -∗ srvReqIds ρ E₀ (memberIdD d i) -∗ MemberDir.kvMember ρ E₀ -∗
      nsStepB0 (fun srv ρ E₀ γl => memberBuiltLK true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i)
          (2 ^ 48 - 1) false .none γl) (fun _ => True) cv lg (d.members.map peerOf) (c.view false) false
        (fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff Hkc Hmode hraft hrau
  iintro #Hpk #Hzlg #Hcfg #Hdf Hmd #Hsrl Hids Hkvm
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at h2; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdir : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  -- the cluster outside raft's no-snapshot mode and the lease mode `.none` (`memberClOk`, `memberNmOk`)
  have Hnsn : ¬ clusterNoSnap ({ (memberClD c d boot).γ with reg := r } : SrvRaft).cl := Hcok.2.2.2.2.2.2.2.2.2.2.1
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by
    rw [Hkc.1.2.2.2.2.2.2.2.2.1, Hcok.2.2.2.2.2.2.2.2.1]; exact lease.runCfg_none
  -- the member's network names, an atom (as `member_crash_boot`'s `γn`)
  generalize hγn' : memberNet (hG := hG) c.net (dirD d) c.γ c.γk = γn
  have hγn := hγn'.symm
  have Hγndir : γn.dir = dirD d := by rw [hγn]; rfl
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  iunfold nsStepB0
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φ' Hpre HΦ'
  imod (lessorSlot_allocH (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  -- (P4-33) `bootstrap`'s crash contract at the ambient instance (P4-31's lesson)
  have hCC : ∀ [MemStorReg etcdDistGF], bootstrap.specCrashContract (GF := etcdDistGF) (hG := hG) :=
    hCrashC ⟨fl, lctx, nh, gs, th, cr⟩
  -- (P4-34) `NewServer` by the crash-aware law's crash arm, at auth off and no compaction, the key
  -- `srvKeyR ρo γm D` (as the first arm: the law at `hG`, the configuration explicit, `generalize`, `iapply`)
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ (memberClD c d boot).γ with reg := r } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧
        go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn)) $$ []
  · imodintro
    iintro %pid %a %ha
    rw [hγn]
    iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
    iexact Hpaf
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- the crash contract's facts of the deployment (`crashLawFacts_dist`)
  have hidd : memberIdD d i ∈ d.ids := by
    rw [hidm']; exact (List.of_mem_zip (gms_zip_mem d i m hm)).2
  obtain ⟨Hpne, Hpnd, Hp0, Hpid, Hplog, Hpdir⟩ := crashLawFacts_dist Hd boot Hbf (memberIdD d i) hidd
  letI : MemStorReg etcdDistGF := ⟨r⟩
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  -- (#84 S4) the member's network's HTTP side, from the start's peer facts
  have Hγn0 : γn.N = srvNet ({ (memberClD c d boot).γ with reg := r } : SrvRaft) ∧ γn.dir = dirD d :=
    ⟨by rw [hγn]; rfl, Hγndir⟩
  ihave #Hnet : netHttpOk γn (memberIdD d i) $$ []
  · rw [hγn]
    iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hdd : cfg.DataDir' = (memberCfgD d i).DataDir' := by
    rw [Hcfgeq]; simp only [memberCfgD, memberDirCfg, members_getD d i m hm]; rfl
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have HnL : m.name.length ≤ 200 := by
    have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
  have Hdok : netDirOk (dirD d) := dirD_ok Hd
  have Hmm : m ∈ d.members := List.mem_of_getElem? hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcfit : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
    (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  have hblen : boot.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hret : d.cfg.retention = W64 0 := by
    have h := Hcls.2.2
    word
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  have HLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold etcdThreads srvLevelK srvRevokeK; omega
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
    intro k hk
    have h := (Hdom k).1 hk
    rw [peerOf_names] at h
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
    exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  rw [← hdd]
  -- `NewServer` by the one triple's case `(gen, crashed)` (`NewServer.arm.law`), at auth off (`srvModeOk`'s
  -- crashed case: auth off only; the compactor off by `bootContract`'s ties, M3 decision 2), the key `srvKeyR ρo γm D`, the frame `R := emp` (one-spec M3,
  -- 2026-12-06: until then the crash-aware law's crash arm `specArmC_distK`); as the fresh use
  have hNSa : NewServer.arm.law (GF := etcdDistGF) (hG := hG)
      (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr
        (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
      (.crashed w) :=
    hNSC ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr w
  (try wp_auto)
  rw [show memberCfg
        { Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token,
          CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
          CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime,
          CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag, Quota' := d.cfg.quota, StopAfter' := m.stopAfter, Discovery' := slice.nil } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
      memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
          CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
  -- (no-mode N3 m5a) this generation's fresh auth names (every server is built at `.on γa`)
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  have wpNS2 := hNSa (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
          CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      { (memberClD c d boot).γ with reg := r } (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      γn (dirD d) .none γl γa iprop(emp) Hmode
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
            CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
            CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
            InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery' } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  -- (M-1, S5) `bootstrap`'s crash contract from `bootstrap.specCrashContract` at the member's configuration and
  -- URLs, with `bootContract`'s ties: the deployment's facts as for the first start
  -- (`bootPremiseDist_of_spec`: `BootGoD.go`) and the compactor off (retention 0)
  have hCCi : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      MemberDir.bootContract (GF := etcdDistGF)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        iprop(emp) cfgv
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
        { (memberClD c d boot).γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d)
        (.crashed w) := by
    haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at h2; omega⟩
    obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) (memberIdD d i) (by rw [hidm']; exact gms_zip_mem d i m hm)
    have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
      ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
    obtain ⟨-, hps, -, -, hid, -⟩ := HU _ Hurls
    have Hid : memberIdD d i = bootGo.id cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
      rw [← hcfgv]; unfold bootGo.id; exact hid.symm
    have Hvs : (memberClD c d boot).γ.vs = distPs d := Hcok.2.2.2.2.2.2.2.1
    have Hps : (memberClD c d boot).γ.vs =
        bootGo.ps ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ cfgv.InitialClusterToken' := by
      rw [← hcfgv]; show _ = bootGo.ps _ d.token; rw [hps]; exact Hvs
    have Hlog : srvBootLogOk (distPs d) c.γ.boot := by rw [Hγb.1]; exact Hplog
    have Hpdir' : ∀ f ∈ distPs d, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f) := by
      rw [Hγb.1]; exact Hpdir
    have Hrt : cfgv.AutoCompactionRetention' = W64 0 := by
      rw [← hcfgv]; simp only [memberCfg]; simpa [configOf] using Hret
    have Hidr' : bootGo.idRaftOk cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
      unfold bootGo.idRaftOk; rw [← Hid]; exact Hidr
    have hC := hCC cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
        { (memberClD c d boot).γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d) (distPs d)
        Hvs Hps Hpne Hpnd Hp0 Hpid Hlog Hid Hidr' Hpdir'
    simp only [MemberDir.bootContract]
    iintro #Hp
    isplitr
    · iapply hC
      iexact Hp
    ipureintro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Hps
    · show (memberClD c d boot).γ.vs ≠ []; rw [Hvs]; exact Hpne
    · show (memberClD c d boot).γ.vs.Nodup; rw [Hvs]; exact Hpnd
    · show W64 0 ∉ (memberClD c d boot).γ.vs; rw [Hvs]; exact Hp0
    · show memberIdD d i ∈ (memberClD c d boot).γ.vs; rw [Hvs]; exact Hpid
    · show srvBootLogOk (memberClD c d boot).γ.vs c.γ.boot; rw [Hvs]; exact Hlog
    · exact Hid
    · exact Hidr'
    · show ∀ f ∈ (memberClD c d boot).γ.vs,
          ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f)
      rw [Hvs]; exact Hpdir'
    · exact Hrt
  iapply wpNS2 $$ [Htok Hmd Hids Hkvm Hlh Hls Hγa]
  · subst hcfgv
    isplitr
    · iapply (MemberDir.envOk_intro (GF := etcdDistGF) (hG := hG) HEnvOff Htb Hrb48 Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (GF := etcdDistGF) (hG := hG) (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { (memberClD c d boot).γ with reg := r }
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr Hkc.1 (memberClOk.lt Hcok)).1
          (etcdstart.memberLtOk_of_kvCongr Hkc.1 (memberClOk.lt Hcok)).2)
        ((bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg)
        hraft Hγb.2 (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl)
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdir)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name HnL) HrbN HwbN)
      isplitr
      · iExactEq Hfg; rfl
      isplitr
      · iExactEq Hflc; rfl
      isplitr
      · iExactEq Hzlg; rfl
      iunfold bootCfgRO
      isplitr
      · iExactEq Hpu; rfl
      isplitr
      · iExactEq Hcu; rfl
      isplitr
      · iExactEq Hclm; rfl
      isplitr
      · iExactEq Hsls'; rfl
      ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
    isplitr
    · iapply hCCi
      iexact Pesrv
    isplitl [Htok]
    · iexact Htok
    -- the crash image held by the generation's keep slot (`srvMemberDir (gen …) (crashed _)`)
    isplitl [Hmd]
    · iexact Hmd
    isplitr
    · iexact Hsrl
    isplitl [Hids]
    · iexact Hids
    isplitl [Hkvm]
    · iexact Hkvm
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro (GF := etcdDistGF) γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (GF := etcdDistGF) (hG := hG) γn _ _ (memberIdD d i) (dirD d) Hγn0.1 Hγn0.2 Hdok
        (by show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc))
      isplitr
      · iexact Hnet
      rw [hγn]
      iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  iintro !> %srv %err Hres
  -- the post: the error arm as is; on success, `isServerBuiltC` from the built part at the start point
  -- (`srvBuiltS` at `startKV false _ A'`) and the stop's slot (`srvStop.slot_intro`), into
  -- `memberBuiltLK true` (its `x₀` is `startKV false ρ.rd.kv A'`)
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ,
    %at₀, %A', %D', %k0, %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, -⟩)⟩
  · iapply HΦ'
    ileft
    isplitr
    · ipureintro; exact Herr
    iexact Htok
  subst Herr
  obtain ⟨HEa, HEam, HEl, -⟩ := HE
  iunfold MemberDir.srvServed at Hserved
  icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, HCR, Hrc, #Hcca, -⟩
  iunfold MemberDir.netUp at Hnetup
  icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
  iunfold MemberDir.srvLeaseRun at Hlrun
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
  icases (BI.persistent_entails_left (lease.srvInvAt_peerRt srv E _ _)) $$ Hli with ⟨Hli, #Hprt⟩
  ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  -- (#99 boot9) the storage facts of `srvCheckFacts`, kept from the built row (`srvBuiltRC_storage`)
  iunfold MemberDir.srvBuiltS at Hbuilt
  icases CorruptionCheck.srvBuiltRC_storage (by rw [Hkc.1.2.2.1, Hcok.2.2.2.2.2.1]; rfl) $$ Hbuilt with ⟨Hbuilt, #Hst⟩
  icases Hst with ⟨#Hai, #Hsi⟩
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  -- (#99 boot9, as `member_crash_boot`) the corruption checks' resources (`srvCorruptRes_initCheck`)
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨by rw [hraft]; try rfl, Hkc.1.2.1, Hkc.1.2.2.1, Hkc.1.2.2.2.1⟩
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · iapply (CorruptionCheck.srvCheckFacts_of_dir γn
        (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d) _ _ ρ.rd
        (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok)
    rw [hγn]
    iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
    isplitr
    · iexact Hpaf
    iexact Hnp
  icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf
      (srvStop.keep_borrow (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _)
      $$ [HCR] Hkeep with ⟨Hcres, Hic⟩
  · iframe Hcf HCR
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨⟨Hkc.1, hmemOf⟩, trivial⟩
  iright
  iapply Hic
  iintro Hkeep
  ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i) (srvTrKey γn γk)
        (srvTrStopK γk))
      γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv A') (2 ^ 48 - 1)
      (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
  · iunfold isServerBuiltC
    isplitl [Hbuilt]
    · iExactEq Hbuilt; rfl
    iapply (srvStop.slot_intro srv _ E γrn γk _ rfl) $$ Hkeep
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
        (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)) (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
        rfl rfl (by exact Hct) rfl HLv)
    iframe Hcres Hstk
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iExactEq Hmf; rfl
    isplitr
    · iexact Hfgc
    iExactEq Hmw; rfl
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
    (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i) (srvTrKey γn γk)
      (srvTrStopK γk)), at₀, (W64 0), MemberDir.startKV ρ.rd.kv A', γa, k0
  isplitr
  · ipureintro; exact ⟨HEa, HEam, hrau, rfl, ⟨rfl, rfl, rfl⟩, rfl, HEl, rfl⟩
  isplitr
  · iexact Hwb
  isplitl [Hsb]
  · iexact Hsb
  isplitl [Hserve]
  · iExactEq Hserve; rfl
  isplitl [Hsv]
  · iexact Hsv
  isplitl [HmonR]
  · iexact HmonR
  isplitl [Hlgm]
  · iexact Hlgm
  isplitl [Hrc]
  · iexact Hrc
  isplitr
  · iexact Hnm
  isplitl [Htokp]
  · iexact Htokp
  isplitl [HServeR]
  · simp only [memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
    iexact HServeR
  isplitl [Hlr]
  · iexact Hlr
  -- (#84 part 2, B) the TLS fallback off: `memberCfg` leaves `ClientCertAuthEnabled` false
  iExactEq Hcca <;> rfl

end ns

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
