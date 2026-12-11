/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-C2; branch `robust-m4-laws/2026-12-09`, not for landing).** (4) `newServer`'s `.image w`
arm, `newServerR.law` (`RestartComp.lean`), from `NewServer.specCaseComp` at the component custody `compK`: the port of
`member_crash_boot`'s restart-arm glue (`MemberCrashBoot.lean`, the `NewServer` call after the keep slot: the lessor
and auth names, `envOk_intro`, `cfgOk_intro`, `memberNet_intro`, the post into `memberBuiltLK true`), with `hSC` in
place of `hNSC`, `hBt` (`bootRestartK.law`) in place of `hCrashC`/`crashLawFacts_dist`, `K.run` in place of
`srvDirRun`. What `memberRestartBoot` gave there (the request ids, the KV member rows, raft's names) is `compCodeX`'s
here; the lease mode `.none` from the cluster's (`memberClOk`) through `memberNmOk`'s `kvCongr`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur DiskImage WalAbs DataAbs absOf DataN DataCl DataG walRepC walStore
  walStoreN walSaved dataBorn dataIdle dataCarry isDataStore)

section lessorAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [GoLocalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `lease.lessorSlot_alloc` at a heap's update (`MemberCrashBoot.lean`'s `lessorSlot_allocH`, a linking module's:
stated outside the section with the local instance `GooseGlobalGS.gooseInvGS`). -/
theorem lessorSlot_allocR :
    ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
      lease.lessorSlot (Gg := hG.goose_globalGS) γl :=
  lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []

end lessorAlloc

section nsK

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **(4)'s image arm from `NewServer.specCaseComp`** (M4-C2): `newServerR.law` at `compPK`, over `hSC`
(`specCaseComp` at `compK`, the restart's case), `hBt` (`bootRestartK.law`) and A's deployment facts.
Kernel note, for the next editor: split the heap context `L` into its fields before `imod lessorSlot_allocR` (as
`member_crash_boot` does). With `L` a variable at `hG := ⟨G, atCtx L⟩`, the kernel's check of that update's term ran
out of memory (342 GB on the VM, bisected); split, the file checks in about 2 seconds. -/
theorem newServerR_of_specCaseComp (RP : RestartP) (c : ClusterNames) (d : Deployment) (boot : List LogEntry)
    (i : Nat) (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 S2) the restart image's directory row, what a (lent) restart's stop keeps (`compK`'s `RDr`)
    (RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    -- (#92 F12) the first start's lent rows (`compPK`'s `Ln`; the restart reads none of them: `compLnAt`)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF))
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L) (SW' L) (RDr L) none) (.crashed w))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L)) :
    newServerR.law RP c d boot i
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln) := by
  intro w L γm cv lg hL h3 HEnvOff
  -- (as `member_crash_boot`) the generation destructured and its context `lctx`, so that the heap instance is a
  -- literal: at `⟨G, atCtx L⟩` with `L` a variable, the kernel's check of the lessor allocation's update against the
  -- goal's (the local instance `gooseInvGS`) ran out of memory (bisected, 2026-12-09)
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf Hcode
  iunfold server.MainLogger.nsStepC
  iintro %cfg %cluster %M %pu %cu %fgp %Φ' Hpre HΦ'
  iunfold compCodeX at Hcode
  icases Hcode with ⟨%N, %n, %γt, %γtw, %r, %dsd, %ρ, %E₀, %hpure, #Hdst, #Hwst, #Hai, Hdir, #Hsrl, Hids, Hkv⟩
  obtain ⟨hNdd, hsd, hnm, hmode, hraft, hrau⟩ := hpure
  cases dsd with
  | fresh cs => exact absurd hsd (by simp [slotDirOf])
  | stopped w' => exact absurd hsd (by simp [slotDirOf])
  | crashed w' =>
  iunfold compPK at Hdir
  iunfold compK at Hdir
  -- (#92 F12) the restart reads no lent rows (`compLnAt` at `.crashed`)
  isimp only [compLnAt] at Hdir
  icases Hdir with ⟨%Hrn, Hdr⟩
  obtain ⟨Hrno, Hnsn⟩ := Hrn
  have hγ : ρ.rd.raft.raft = { (memberClD c d boot).γ with reg := r } := by rw [hraft]
  have hraft' : ρ.rd.raft = ⟨ρ.rd.raft.raft, [], W64 0⟩ := by rw [hraft]
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  -- the cluster's lease mode `.none` (`memberClOk`), the request names' by `memberNmOk`'s `kvCongr`
  have Hlm : (c.view false).kv.lm = .none := Hcok.2.2.2.2.2.2.2.2.1
  have hlmρ : ρ.rd.kv.lm = .none := hnm.1.2.2.2.2.2.2.2.2.1.trans Hlm
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  -- the configuration: member `i`'s, auth off (as `member_crash_boot`)
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  -- a fresh lessor name and its slot, this generation's fresh auth names
  imod (lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  -- (#84 S4) the member's network's HTTP side, from the start's peer facts
  have Hγn0 : (memberNet (hG := hG) c.net (dirD d) c.γ).N = srvNet ρ.rd.raft.raft ∧
      (memberNet (hG := hG) c.net (dirD d) c.γ).dir = dirD d := ⟨by rw [hγ]; rfl, rfl⟩
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  obtain ⟨Hcfgeq, Hfgp, Hdom⟩ := Hsc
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
  have hrule : ρ.rd.raft.raft.rule = srvRule (W64 0) ρ.rd.raft.raft.boot := by rw [hγ]; exact Hγb.2
  have hbootl : ρ.rd.raft.raft.boot.length ≤ 2 ^ 60 := by
    rw [hγ]; show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl
  have hvs : rafthttp.bootCfg (dirD d) ρ.rd.raft.raft.vs := by
    rw [hγ]; show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc
  rw [← hdd]
  -- `NewServer` by `specCaseComp` at `compK n` and the image `w'` (the frame `R := emp`), at raft's names
  -- `ρ.rd.raft.raft`, as `member_crash_boot`'s use of `hNSC` (the configuration explicit, then `generalize`)
  (try wp_auto)
  rw [show memberCfg
        { Name' := m.name, Peer' := m.peer, Client' := m.client, Cluster' := cl, Token' := d.token,
          CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
          CatchUp' := d.cfg.catchUp, Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
      memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
  have wpNS2 := hSC ⟨fl, lctx, nh, gs, th, cr⟩ N n w' (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      ρ.rd.raft.raft (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      (memberNet (hG := hG) c.net (dirD d) c.γ) (dirD d) .none γl γa iprop(emp) hmode
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  iapply wpNS2 $$ [Htok Hdr Hids Hkv Hlh Hls Hγa]
  · subst hcfgv
    isplitr
    · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.underQuota Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ ρ.rd.raft.raft
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (storage.openMmapOk_of_quota_zero _ rfl rfl)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg (fun h => absurd (hrau.symm.trans h) Bool.false_ne_true))
        hraft' hrule hbootl
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) HrbN HwbN)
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
      iExactEq Hsls'; rfl
    isplitr
    · -- `bootstrap`'s restart branch (`compK`'s `boot` at `.crashed w'`), from `bootRestartK.law`
      simp only [compK]
      iapply (hBt ⟨fl, lctx, nh, gs, th, cr⟩)
      iexact Pesrv
    isplitl [Htok]
    · iexact Htok
    isplitl [Hdr]
    · -- the stores' restart custody (`compK`'s `dir` at `.crashed w'`)
      simp only [compK]
      isplitr
      · ipureintro; exact ⟨Hrno, Hnsn⟩
      iexact Hdr
    isplitr
    · iexact Hsrl
    isplitl [Hids]
    · iexact Hids
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (memberNet (hG := hG) c.net (dirD d) c.γ) _ _ (memberIdD d i) (dirD d)
        Hγn0.1 Hγn0.2 Hdok hvs)
      isplitr
      · iexact Hnet
      iapply (peerAddrsOk_of_facts c.net c.γ d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  iintro !> %srv %err Hres
  -- the post (as `member_crash_boot`'s restart arm): the error arm as is; on success, `isServerBuiltC` and the
  -- stop's slot into `memberBuiltLK true`; `K.run` (the WAL handle shot) dropped
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk', %τ,
    %at₀, %A', %D', %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, -⟩)⟩
  · iapply HΦ'
    ileft
    isplitr
    · ipureintro; exact Herr
    iexact Htok
  subst Herr
  obtain ⟨HEa, HEam, HEl, -⟩ := HE
  iunfold MemberDir.srvServed at Hserved
  icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, Hrc, #Hcca, -⟩
  iunfold MemberDir.netUp at Hnetup
  icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
  iunfold MemberDir.srvLeaseRun at Hlrun
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
  ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  -- (#92 S2) `compK`'s restart is lent at `RDr`: `srvKeepK (some RDr)` is `srvStop.keepL … RDr`, and the built part
  -- `srvBuiltSK (some RDr) false` is `srvBuiltRCL (some ⟨RDr, Tk⟩)` at some ticket `Tk`
  isimp only [MemberDir.srvKeepK, compK] at Hkeep
  isimp only [MemberDir.srvBuiltSK, compK] at Hbuilt
  icases Hbuilt with ⟨%Tk, %Mem, %Rm, %Sv, %_hTk, %hMem, Hbuilt⟩
  ihave Hsb : isServerBuiltCL (some ⟨RDr ⟨fl, lctx, nh, gs, th, cr⟩, Tk, Mem, Rm, Sv⟩) (.on γa) srv γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
        (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk'))
      γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv A') (2 ^ 48 - 1)
      (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
  · iunfold isServerBuiltCL
    isplitl [Hbuilt]
    · iExactEq Hbuilt; rfl
    iapply (srvStop.slot_introL ⟨RDr ⟨fl, lctx, nh, gs, th, cr⟩, Tk, Mem, Rm, Sv⟩ srv _ E γrn γk' _ rfl hMem) $$ Hkeep
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave #Hoff : srvMonitorsOff srv $$ []
  · iunfold srvMonitorsOff
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iexists (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
      isplitr
      · iExactEq Hmf; rfl
      iexact Hfgc
    iExactEq Hmw; rfl
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  -- (#92 S2) the restart's member at the lent mode `some ⟨RDr, Tk⟩` (the swap's `Pm := True`)
  iexists ρ, E₀, γl, some ⟨RDr ⟨fl, lctx, nh, gs, th, cr⟩, Tk, Mem, Rm, Sv⟩
  isplitr
  · ipureintro; exact ⟨hnm.1, trivial, trivial⟩
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
    (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
      (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk')), at₀, (W64 0),
    MemberDir.startKV ρ.rd.kv A', γa
  isplitr
  · ipureintro; exact ⟨HEa, HEam, hrau, rfl, rfl, rfl, HEl, rfl⟩
  isplitl [Hstk]
  · iexact Hstk
  isplitr
  · iexact Hwb
  isplitl [Hsb]
  · iexact Hsb
  isplitl [Hserve]
  · iExactEq Hserve; rfl
  isplitl [Hsv]
  · iexact Hsv
  isplitr
  · iexact Hoff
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
  iExactEq Hcca <;> rfl

/-- **(4)'s first-start arm from `NewServer.specCaseComp`** (H7-restcrash 2026-12-09, `newServerR_of_specCaseComp`'s
twin): `newServerF.law` at `compPK`, over `hSCF` (`specCaseComp` at `compK`, the first start's case `.fresh cs`), `hBtF`
(`bootFirstK.law`) and A's deployment facts. `compK`'s `.fresh` `dir` is passed whole to `K.dir` (nothing of the stores'
client sides is opened); the cluster outside raft's no-snapshot mode from `memberClOk` (as `slotNS_fresh`). Not applied
yet: it, like the image arm's, awaits M5's instantiation of `compPK` (SCAFFOLD.md). The kernel note above holds here too
(`L` split before the lessor's allocation). -/
theorem newServerF_of_specCaseComp (c : ClusterNames) (d : Deployment) (boot : List LogEntry)
    (i : Nat) (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 S2) the restart image's directory row, what a (lent) restart's stop keeps (`compK`'s `RDr`)
    (RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    -- (#92 F12) the first start's lent rows (`compPK`'s `Ln`)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF))
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L) (SW' L) (RDr L) (Ln L)) (.fresh cs))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L)) :
    newServerF.law c d boot i
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln) := by
  intro L γm cv lg hL h3 HEnvOff
  -- (as `member_crash_boot`) the generation destructured and its context `lctx`, so that the heap instance is a
  -- literal: at `⟨G, atCtx L⟩` with `L` a variable, the kernel's check of the lessor allocation's update against the
  -- goal's (the local instance `gooseInvGS`) ran out of memory (bisected, 2026-12-09)
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf Hcode
  iunfold server.MainLogger.nsStepC
  iintro %cfg %cluster %M %pu %cu %fgp %Φ' Hpre HΦ'
  iunfold compCode at Hcode
  icases Hcode with ⟨%N, %n, %γt, %γtw, %r, %dsd, %ρ, %E₀, %hpure, #Hdst, #Hwst, #Hai, Hdir, #Hsrl, Hids, Hkv⟩
  obtain ⟨hNdd, hsd, hnm, hmode, hraft, hrau⟩ := hpure
  cases dsd with
  | crashed w' => exact absurd hsd (by simp [slotDirOf])
  | stopped w' => exact absurd hsd (by simp [slotDirOf])
  | fresh cs =>
  iunfold compPK at Hdir
  have hγ : ρ.rd.raft.raft = { (memberClD c d boot).γ with reg := r } := by rw [hraft]
  -- the cluster outside raft's no-snapshot mode (`memberClOk`, as `slotNS_fresh`; the restart's `dir` carries it)
  have Hnsn : ¬ clusterNoSnap ρ.rd.raft.raft.cl := by rw [hγ]; exact Hcok.2.2.2.2.2.2.2.2.2.2.1
  have hraft' : ρ.rd.raft = ⟨ρ.rd.raft.raft, [], W64 0⟩ := by rw [hraft]
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  -- the cluster's lease mode `.none` (`memberClOk`), the request names' by `memberNmOk`'s `kvCongr`
  have Hlm : (c.view false).kv.lm = .none := Hcok.2.2.2.2.2.2.2.2.1
  have hlmρ : ρ.rd.kv.lm = .none := hnm.1.2.2.2.2.2.2.2.2.1.trans Hlm
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  -- the configuration: member `i`'s, auth off (as `member_crash_boot`)
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  -- a fresh lessor name and its slot, this generation's fresh auth names
  imod (lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  -- (#84 S4) the member's network's HTTP side, from the start's peer facts
  have Hγn0 : (memberNet (hG := hG) c.net (dirD d) c.γ).N = srvNet ρ.rd.raft.raft ∧
      (memberNet (hG := hG) c.net (dirD d) c.γ).dir = dirD d := ⟨by rw [hγ]; rfl, rfl⟩
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  obtain ⟨Hcfgeq, Hfgp, Hdom⟩ := Hsc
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
  have hrule : ρ.rd.raft.raft.rule = srvRule (W64 0) ρ.rd.raft.raft.boot := by rw [hγ]; exact Hγb.2
  have hbootl : ρ.rd.raft.raft.boot.length ≤ 2 ^ 60 := by
    rw [hγ]; show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl
  have hvs : rafthttp.bootCfg (dirD d) ρ.rd.raft.raft.vs := by
    rw [hγ]; show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc
  -- (#92 F13 (a)) `bootstrap`'s Go-side ties at the member's configuration and URLs (`compK`'s lent boot), from the
  -- deployment's `BootGoD` (as `SlotNewServerF`'s `bootPremiseDistK_of_firstK`), and the peers' network
  obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) (memberIdD d i) (by rw [hidm']; exact gms_zip_mem d i m hm)
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨hplain, hps, hctxs, hdir, hid, hnpl, hune, hiok, -, -, -, -⟩ := HU _ Hurls
  have hcs : cs = distCtxs d := hsd
  have Hties : bootGoTies (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ ρ.rd.raft.raft (memberIdD d i) (dirD d) cs := by
    have hbl : BootLog (bootGo.ps ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ d.token)
        (bootGo.ctxs ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ d.token) boot := by
      rw [hps, hctxs]; exact Hbf.boot
    refine ⟨?_, hune, hplain, Hfips, hiok, ?_, ⟨boot, hbl, ?_⟩, ?_, ?_, ?_, hdir.symm⟩
    · unfold bootGo.idRaftOk bootGo.id; rw [show (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).Name' =
        (gmOf m).Name' from rfl]; exact hid ▸ Hidr
    · rw [hγ]; exact Hcok.2.2.2.2.2.2.2.1.trans hps.symm
    · rw [hγ]; exact Hγb.1
    · rw [hγ]; show memBoot c.γ.boot = _; rw [Hγb.1]; exact memBoot_bootLog _ _ boot hplain hnpl hbl
    · unfold bootGo.id; exact hid.symm
    · rw [hcs]; exact hctxs.symm
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ρ.rd.raft.raft.vs ∧ pid ≠ memberIdD d i ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet (hG := hG) c.net (dirD d) c.γ))) $$ []
  · imodintro
    iintro %pid %a %ha
    iapply (peerFactAt c.net c.γ d pid a ha.2.2)
    iexact Hpaf
  rw [← hdd]
  -- `NewServer` by `specCaseComp` at `compK n` and the first start's contexts `cs` (the frame `R := emp`), at raft's names
  -- `ρ.rd.raft.raft`, as `member_crash_boot`'s use of `hNSC` (the configuration explicit, then `generalize`)
  (try wp_auto)
  rw [show memberCfg
        { Name' := m.name, Peer' := m.peer, Client' := m.client, Cluster' := cl, Token' := d.token,
          CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
          CatchUp' := d.cfg.catchUp, Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
      memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
  have wpNS2 := hSCF ⟨fl, lctx, nh, gs, th, cr⟩ N n cs (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      ρ.rd.raft.raft (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      (memberNet (hG := hG) c.net (dirD d) c.γ) (dirD d) .none γl γa iprop(emp) hmode
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', Auth' := false } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  iapply wpNS2 $$ [Htok Hdir Hids Hkv Hlh Hls Hγa]
  · subst hcfgv
    isplitr
    · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.underQuota Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ ρ.rd.raft.raft
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (storage.openMmapOk_of_quota_zero _ rfl rfl)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg (fun h => absurd (hrau.symm.trans h) Bool.false_ne_true))
        hraft' hrule hbootl
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm)
        (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) HrbN HwbN)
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
      iExactEq Hsls'; rfl
    isplitr
    · -- `bootstrap`'s first-start branch (`compK`'s `boot` at `.fresh cs`), from `bootFirstK.law`; (#92 F13 (a)) at a
      -- lent first start with the Go-side ties and the peers' network
      simp only [compK]
      cases hLn : Ln ⟨fl, lctx, nh, gs, th, cr⟩ with
      | none =>
        iapply (hBtF ⟨fl, lctx, nh, gs, th, cr⟩)
        iexact Pesrv
      | some Lk =>
        isplitr
        · ipureintro; exact Hties
        isplitr
        · obtain ⟨-, -, -, -, -, hvs', -, -, hid', -, hdir'⟩ := Hties
          iapply (bootNetOk_of_bootRTOk _ _ _ hvs')
          iunfold bootRTOk
          iexists memberNet (hG := hG) c.net (dirD d) c.γ
          isplitr
          · rw [← hid', ← hdir']; iexact Hpeers
          · iexact Hnp
        iapply (hBtF ⟨fl, lctx, nh, gs, th, cr⟩)
        iexact Pesrv
    isplitl [Htok]
    · iexact Htok
    isplitl [Hdir]
    · -- the stores' first-start custody (`compK`'s `dir` at `.fresh cs`), whole (`dir` reads no `RDr`)
      iExactEq Hdir; rfl
    isplitr
    · iexact Hsrl
    isplitl [Hids]
    · iexact Hids
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (memberNet (hG := hG) c.net (dirD d) c.γ) _ _ (memberIdD d i) (dirD d)
        Hγn0.1 Hγn0.2 Hdok hvs)
      isplitr
      · iexact Hnet
      iapply (peerAddrsOk_of_facts c.net c.γ d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  iintro !> %srv %err Hres
  -- the post (as the image arm's): the error arm as is; on success, `isServerBuiltC` and the
  -- stop's slot into `memberBuiltLK true`; `K.run` (the WAL handle shot) dropped
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk', %τ,
    %at₀, %A', %D', %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, Hrun⟩)⟩
  · iapply HΦ'
    ileft
    isplitr
    · ipureintro; exact Herr
    iexact Htok
  subst Herr
  obtain ⟨HEa, HEam, HEl, hA', -⟩ := HE
  subst hA'
  iunfold MemberDir.srvServed at Hserved
  icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, Hrc, #Hcca, -⟩
  iunfold MemberDir.netUp at Hnetup
  icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
  iunfold MemberDir.srvLeaseRun at Hlrun
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
  ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  -- the built part and the stop's slot at the custody's first-start mode: (#92 7607355847, P5/P6) plain at `Ln = none`
  -- (`srvKeepK none` is `srvStop.keep`, `srvBuiltSK none` is `srvBuiltS`); (#92 F12) at a lent first start, the lent
  -- built part `srvBuiltSL` with `K.run`'s parked loop view into `isServerBuiltCL (some ⟨RD, Tk, Rm⟩)`
  -- (`isServerBuiltC_of_gapL`), at `Tk`/`Mem`/`Sv := True` (the glue's choice: `memberBuiltLK`'s mode is the post's
  -- `∃`; `srvBuiltSK`'s lent first-start arm carries none of them until defect 8, P-HSC, gives it `∃ Ls`)
  ihave Hsb : ∃ lent : Option (SrvLent etcdDistGF), isServerBuiltCL lent (.on γa) srv γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv []) (memberIdD d i)
        (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk'))
      γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv []) (2 ^ 48 - 1)
      (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep Hrun]
  · cases hLn : Ln ⟨fl, lctx, nh, gs, th, cr⟩ with
    | none =>
      isimp only [MemberDir.srvKeepK, compK, hLn] at Hkeep
      isimp only [compK, hLn] at Hbuilt
      ihave Hc : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd
          (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv []) (memberIdD d i)
            (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk'))
          γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv []) (2 ^ 48 - 1)
          (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
      · iunfold isServerBuiltC
        isplitl [Hbuilt]
        · iExactEq Hbuilt; rfl
        iapply (srvStop.slot_intro srv _ E γrn γk' _ rfl) $$ Hkeep
      iexists none
      iExactEq Hc; rfl
    | some Lk =>
      isimp only [MemberDir.srvKeepK, MemberDir.srvBuiltSK, compK, hLn] at Hkeep Hbuilt Hrun
      icases Hbuilt with ⟨%hat0, %i0, %Rm, Hbuilt⟩
      subst hat0
      icases Hrun with ⟨-, -, Hview, -⟩
      iunfold MemberDir.srvBuiltSL at Hbuilt
      icases Hbuilt with ⟨Hbuilt, Hgap⟩
      ihave Hslot := srvStop.slot_introL ⟨Lk.RD, fun _ _ _ => iprop(True), fun _ _ _ _ => True, Rm, fun _ => iprop(True)⟩ srv _ E γrn γk'
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk')) rfl trivial $$ Hkeep
      ihave Htk : (∀ (db : backend.DBNames) (p : GoString) (J : Fs.Ino), backend.bPathQ db p srvRowShare J -∗
          backend.bPathQ db p srvRowShare J ∗ iprop(True)) $$ []
      · iintro %db %p %J Hp
        iframe Hp
      ihave Hc := isServerBuiltC_of_gapL ⟨Lk.RD, fun _ _ _ => iprop(True), fun _ _ _ _ => True, Rm, fun _ => iprop(True)⟩ i0 true γa srv γA ci TM E ρ ρ.rd
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk')) γrn b (W64 0) (W64 0) (W64 0) bootKVOn (2 ^ 48 - 1) HEam $$ [Hbuilt Hgap Hview Htk Hslot]
      · iframe Hbuilt Hgap Hview Htk Hslot
      iexists some ⟨Lk.RD, fun _ _ _ => iprop(True), fun _ _ _ _ => True, Rm, fun _ => iprop(True)⟩
      iExactEq Hc; rfl
  icases Hsb with ⟨%lent, Hsb⟩
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave #Hoff : srvMonitorsOff srv $$ []
  · iunfold srvMonitorsOff
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iexists (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
      isplitr
      · iExactEq Hmf; rfl
      iexact Hfgc
    iExactEq Hmw; rfl
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  iexists ρ, E₀, γl, lent
  isplitr
  · ipureintro; exact ⟨hnm.1, trivial, trivial⟩
  iunfold memberBuiltLK
  iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
    (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv []) (memberIdD d i)
      (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ) γk') (srvTrStopK γk')), at₀, (W64 0),
    MemberDir.startKV ρ.rd.kv [], γa
  isplitr
  · ipureintro; exact ⟨HEa, HEam, hrau, rfl, rfl, rfl, HEl, rfl⟩
  isplitl [Hstk]
  · iexact Hstk
  isplitr
  · iexact Hwb
  isplitl [Hsb]
  · iexact Hsb
  isplitl [Hserve]
  · iExactEq Hserve; rfl
  isplitl [Hsv]
  · iexact Hsv
  isplitr
  · iexact Hoff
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
  iExactEq Hcca <;> rfl

/-- (P-C6) **`compPK` discharges `memBootFK.law`**: its `.fresh` arm is the law's rows one to one, at the request
names' raft names `{C.γ with reg := r}`, with the run's keep slot from `compSWAlloc.law`. -/
theorem memBootFK_compPK (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 F12) the first start's lent rows
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF))
    (hSWA : compSWAlloc.law C id srvK SW Ln)
    -- (#92 7607355847, P1) the slot is persistent (an invariant: `s0SrvK_persistent`), so the custody's `.fresh` arm
    -- (`compKCtx`) names it beside `keep`'s copy
    (hSKp : ∀ L N n, Persistent (srvK L N n))
    -- (#92 F13 (c)) the lent rows at the member's id and data directory (the configuration's), and the client's image
    -- certificate the member's network one (M5's `cl.imgC := srvImageM C.γ`; `compImgTie_reg`)
    (hLn : ∀ L Lk, Lk ∈ Ln L → Lk.id = id ∧ Lk.dd = dd) (hdd0 : dd = cfg.DataDir')
    (hImg : ∀ (L : GooseLocalGS etcdDistGF) j D, cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) C.γ j D) :
    memBootFK.law C cfg id (compPK C cl walA id dd rows Bt BtF srvK SW SW' Ln) := by
  intro L N n ρ r w d γt γtw γtm hdd hnm hraft hau hpend hsl hR hgeo hjd hgb hgp
  -- (the kernel note above) the generation split into its fields before the update
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  -- (#92 D28 (1) C4; P15) the stored index's floor authority is dropped; (#92 F14, E OK 7618348864) the persisted
  -- floor's and the phase's go to the custody's `.fresh` arm (code's `DataCl.Rk0` at the first open)
  iintro Htie Hrows Hnb Hnv Hreg Hwf Hdc Hub Hhq Hhq2 Hrl - Hpf Hph Hlc Hlc3 #Hdst #Hws #Hai #Hmi
  -- (S0 reshape R4) the vacancy armed: its crash token to the slot, the armed vacancy to the custody's dir
  imod (nodeVacant_arm (GF := etcdDistGF) C.γ.cl id (⊤ \ ↑memberRobustN)) $$ Hnv with ⟨%x, Hnv, Hct⟩
  imod (hSWA ⟨fl, lc, nh, gs, th, cr⟩ N n x) $$ Hct Hub Hhq Hhq2 Hrl Hlc with ⟨%γs, Hk, Ht, Hsw, Hvx⟩
  haveI := hSKp ⟨fl, lc, nh, gs, th, cr⟩ N { n with γs := γs }
  icases Hk with #Hk
  imodintro
  iexists γs
  simp only [compPK, compK, compLnAt]
  rw [hraft]
  isplitr
  · iexact Hk
  iframe Ht
  iframe Hrows Hnb
  isplitl [Hnv Hvx]
  · -- (#92 F13 (b)) at a lent custody, the vacancy at the lent rows' arm (`compSWAlloc.law`'s `compLentVx`)
    cases hL : Ln ⟨fl, lc, nh, gs, th, cr⟩ with
    | none => iexists x; iexact Hnv
    | some Lk =>
      simp only [compLentVx]
      iexists x; iframe Hnv Hvx
  isplitl [Hreg]
  · unfold memStorRegAuth
    iexact Hreg
  isplitl [Hwf]
  · iexists w
    iexact Hwf
  isplitl [Hdc Htie]
  · iexists d
    iframe Hdc Htie
    ipureintro; exact hpend
  isplitl [Hlc3]
  · iexact Hlc3
  iframe Hpf Hph
  isplitl [Hsw]
  · iexact Hsw
  -- (P1) the custody's persistent context at the stores' names
  isplitl [Hk]
  · iunfold compKCtx
    isplitr
    · ipureintro; exact hsl
    iexists γt, γtw, γtm
    isplitr
    · iExactEq Hdst; rfl
    isplitr
    · iExactEq Hws; rfl
    isplitr
    · iExactEq Hai; rfl
    isplitr
    · iExactEq Hmi; rfl
    iexact Hk
  -- (#92 D8/P8, F13 (c)) the tie: at a lent custody, from the boot's names, the area's geometry and the client's image
  ipureintro; intro Lk hLk
  obtain ⟨hid, hdLk⟩ := hLn _ Lk hLk
  obtain ⟨hne, hr, -, -, -, hdir, -, -⟩ := hgeo
  obtain ⟨jd, hjd⟩ := hjd
  refine ⟨hid.symm, hdLk.symm, rfl, hsl, hdd.trans hdd0.symm, hdir.trans (by rw [hdd, hdd0]), hr, ⟨jd, ?_, ?_⟩,
    ?_, hgb, hgp, fun j D => hImg ⟨fl, lc, nh, gs, th, cr⟩ j D⟩
  · rw [← hR, hdd0, ← hdd]; exact hjd
  · rw [hdd0, ← hdd]; exact hne
  · exact n.a.has.sem_eq.symm.trans etcdNetExts_hasFs.sem_eq

/-- **M5: `I_comp`'s laws at `P := compPK`** (item 3 of the 12-09 handoff): `I_comp_laws` at the member's parameters
with the custody `compK`, at member `i`'s id and data directory. The three laws on `P` that the glues discharge are no
longer hypotheses: `newServerR.law` (`newServerR_of_specCaseComp`, from `hSC`, `hBt`), `newServerF.law`
(`newServerF_of_specCaseComp`, from `hSCF`, `hBtF`) and `memBootFK.law` (`memBootFK_compPK`, from `hSWA`). The
deployment's facts the glues need are theorem A's own, as `I_slot_laws` takes them: `Hd`, `Hcls` (whose first
conjunct is `I_comp_laws`' `Hauth`), `Henv` (A's `Hp`), `Hfips`, `hb` (`I_comp_laws`' `Hrb`); `memberClOk`, raft's
boot names and `BootFacts` from `hok`. The other laws stay hypotheses, now at `compPK` (owners in `SCAFFOLD.md`). -/
theorem I_comp_lawsPK (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (cl : DataClF etcdDistGF) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 S2) the restart image's directory row, what a (lent) restart's stop keeps (`compK`'s `RDr`)
    (RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    -- (#92 F12) the first start's lent rows (`compPK`'s `Ln`), at the member's id and data directory
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF))
    (hLn : ∀ L Lk, Lk ∈ Ln L → Lk.id = memberIdD d i ∧ Lk.dd = (memberCfgD d i).DataDir')
    -- (#92 F13 (c), P25) the client's image certificate is the member's network one (M5's `cl.imgC`)
    (hImg : ∀ (L : GooseLocalGS etcdDistGF) j D,
      cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) (memberClD c d boot).γ j D)
    (hW : walBootR.law (compRP Wc Dc))
    (hD : dataBootR.law (compRP Wc Dc)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L) (SW' L) (RDr L) none) (.crashed w))
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L) (SW' L) (RDr L) (Ln L)) (.fresh cs))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L))
    (hSWA : compSWAlloc.law (memberClD c d boot) (memberIdD d i) srvK SW Ln)
    -- (#92 7607355847, P1) the slot is persistent (`memBootFK_compPK`'s `hSKp`)
    (hSKp : ∀ L N n, Persistent (srvK L N n))
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hWA : compWalA_crash.law
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWAF : compWalA_first.law (memberCfgD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hm : compBootMarshal.law (memberClD c d boot))
    -- (#92 item 4, E's OK #84 7576504844) `I_comp_laws`' two hypotheses for the first start's boot: `cl`'s pre-birth
    -- class (M5 instantiates `cl.C.preCreate := bkPreImage`) and mvcc's names law (linked: `mvccApi_names_nonempty_law_holds`)
    (hPC : compPreCreate.law (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    (hnn : mvcc.api.names_nonempty.law)
    -- (T6 premise, coordinator-E #84 7583160309) the data rows before `newRaftNode` (owner M5)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    -- (S0 lazy tie, coordinator-E #84 7587415329) raft's boot law, crash form (owner d4 law3 lead: `raftBootFixC_law`)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    -- (finding 9 (a), coordinator-E #84 7584437000) a not-born member's crash after `newRaftNode` (owner F12 lead, M5)
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
    -- (#92 P10 swap T5) `Start` at every start mode (the component's laws build at any: `newServerR.law`/
    -- `newServerF.law` at `Pm := True`); the linking module passes `EtcdServer.wp_Start` at `none` and, until
    -- `wp_StartL` (`StartLentLinked.lean`), its TEMPORARY `hStartL_tmp` at `some _` (`I_comp_lawsPK1`)
    (hStart : ∀ (L : GooseLocalGS etcdDistGF) (lent : Option (SrvLent etcdDistGF)),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.Start.spec (GF := etcdDistGF) lent srvStopLeft) :
    MemberDiskI.Laws
      (I_compD c d boot i (compPK (memberClD c d boot) cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln))
      c d boot i :=
  I_comp_laws Wc Dc c d boot i _ hW hD hM
    (newServerR_of_specCaseComp (compRP Wc Dc) c d boot i cl walA rows Bt BtF srvK SW SW' RDr Ln hok.1 hok.2.1 Hd Hcls
      hok.2.2 Henv Hfips hb hSC hBt)
    (newServerF_of_specCaseComp c d boot i cl walA rows Bt BtF srvK SW SW' RDr Ln hok.1 hok.2.1 Hd Hcls hok.2.2 Henv Hfips
      hb hSCF hBtF)
    hS hKB hR hSB hPR hWA hok Hd Hcls.1 hb hWAF hm
    (memBootFK_compPK (memberClD c d boot) (memberCfgD d i) (memberIdD d i) cl walA (memberCfgD d i).DataDir' rows
      Bt BtF srvK SW SW' Ln hSWA hSKp hLn rfl hImg) hPC hnn hKP hBF hCL hStart

end nsK

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
