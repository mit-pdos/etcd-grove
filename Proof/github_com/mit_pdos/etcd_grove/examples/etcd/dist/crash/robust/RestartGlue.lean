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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows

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

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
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
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.crashed w))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L))
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    : newServerR.law RP c d boot i
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW') := by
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
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  iunfold compCodeX at Hcode
  icases Hcode with ⟨%N, %n, %γt, %γtw, %r, %dsd, %ρ, %E₀, %hpure, #Hdst, #Hwst, #Hai0, Hdir, #Hsrl, Hids, Hkv⟩
  iunfold MemberDir.kvMember at Hkv
  icases Hkv with ⟨%hkvp, Hkv⟩
  obtain ⟨hNdd, hsd, hnm, hmode, hraft, hrau⟩ := hpure
  cases dsd with
  | fresh cs => exact absurd hsd (by simp [slotDirOf])
  | stopped w' => exact absurd hsd (by simp [slotDirOf])
  | crashed w' =>
  iunfold compPK at Hdir
  iunfold compK at Hdir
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
  have Hγn0 : (memberNet (hG := hG) c.net (dirD d) c.γ c.γk).N = srvNet ρ.rd.raft.raft ∧
      (memberNet (hG := hG) c.net (dirD d) c.γ c.γk).dir = dirD d := ⟨by rw [hγ]; rfl, rfl⟩
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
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
  have wpNS2 := hSC ⟨fl, lctx, nh, gs, th, cr⟩ N.c n w' (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      ρ.rd.raft.raft (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) .none γl γa iprop(emp) hmode
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
            CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
            InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery', Auth' := false } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  iapply (wpNS2 Φe) $$ [Htok Hdr Hids Hkv Hlh Hls Hγa]
  · subst hcfgv
    isplitr
    · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ ρ.rd.raft.raft
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hnm.1 (memberClOk.lt Hcok)).1
          (etcdstart.memberLtOk_of_kvCongr hnm.1 (memberClOk.lt Hcok)).2)
        ((bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg)
        hraft' hrule hbootl
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm)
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
    · iunfold MemberDir.kvMember
      iframe Hkv
      ipureintro; exact hkvp
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) _ _ (memberIdD d i) (dirD d)
        Hγn0.1 Hγn0.2 Hdok hvs)
      isplitr
      · iexact Hnet
      iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  -- (#99 walx, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` answered `rb` (`specCaseCompE`); then `NewServer`
  iintro %rb Hwp
  iapply HΦe
  iintro %Φ' HΦ'
  iapply wp_wand $$ Hwp
  iintro %v ⟨%srv, %err, %hv, Hres⟩
  subst hv
  -- the post (as `member_crash_boot`'s restart arm): the error arm as is; on success, `isServerBuiltC` and the
  -- stop's slot into `memberBuiltLK true`; `K.run` (the WAL handle shot) dropped
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk', %τ,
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
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, #Hli⟩, -⟩
  ihave #Hprt : srvPeerRt srv $$ []
  · iapply lease.srvInvAt_peerRt $$ Hli
  ihave Hlr : srvLeaseRd srv E .none $$ []
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  iunfold MemberDir.srvBuiltS at Hbuilt
  icases CorruptionCheck.srvBuiltRC_storage (by rw [hkvp.2.1]; rfl) $$ Hbuilt with ⟨Hbuilt, #Hai, #Hsi⟩
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  -- (#99 walx, 2026-12-19) the corruption checks' resources, from the post's raw materials and the stop's keep
  -- (`srvCorruptRes_initCheckOpt`): the running monitors' for the row, and the initial check at a restart
  have hmemOf : v3rpc.memberOf ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv ρ.rd := by
    refine ⟨?_, hnm.1.2.1, hnm.1.2.2.1, hnm.1.2.2.2.1⟩
    rw [hraft', hγ]
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv
      ρ.rd $$ []
  · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
    -- (#99 boot9) at the start's names (`memberClD`'s raft names and the view's KV names are `c`'s)
    rw [show (memberClD c d boot).γ = c.γ from rfl, show (c.view false).kv = c.γk from rfl]
    iapply (CorruptionCheck.srvCheckFacts_of_dir (memberNet (hG := hG) c.net (dirD d) c.γ c.γk)
        (CorruptionCheck.hkvProtoLen_net _) srv E (dirD d) _ _ ρ.rd
        (etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs _ (dirD d) rfl Hdok)
    iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
    isplitr
    · iexact Hpaf
    iexact Hnp
  icases CorruptionCheck.srvCorruptRes_initCheckOpt (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv ρ.rd hmemOf
      (srvStop.keep_borrow (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _)
      $$ [HCR] Hkeep with ⟨Hcres, Hkeep, Hinit⟩
  · iframe Hcf HCR
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨⟨hnm.1, hmemOf⟩, trivial⟩
  -- (#99 walx) `Exist`'s answer: `false`, the row as is; `true`, the initial check, the row given back
  iapply (CorruptionCheck.initCheck_post rb srv _ _)
  isplitl [Hkeep]
  · iexact Hkeep
  isplitl [Hinit]
  · iexact Hinit
  iintro Hkeep
  ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
        (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) γk') (srvTrStopK γk'))
      γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv A') (2 ^ 48 - 1)
      (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
  · iunfold isServerBuiltC
    isplitl [Hbuilt]
    · iExactEq Hbuilt; rfl
    iapply (srvStop.slot_intro srv _ E γrn γk' _ rfl) $$ Hkeep
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
      rfl rfl (by exact Hct) rfl hLv)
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
    (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
      (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) γk') (srvTrStopK γk')), at₀, (W64 0),
    MemberDir.startKV ρ.rd.kv A', γa, k0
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
    (Hcok : memberClOk (memberClD c d boot))
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.fresh cs))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L))
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    : newServerF.law c d boot i
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW') := by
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
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  iunfold compCode at Hcode
  icases Hcode with ⟨%N, %n, %γt, %γtw, %r, %dsd, %ρ, %E₀, %hpure, #Hdst, #Hwst, #Hai0, Hdir, #Hsrl, Hids, Hkv⟩
  iunfold MemberDir.kvMember at Hkv
  icases Hkv with ⟨%hkvp, Hkv⟩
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
  have Hγn0 : (memberNet (hG := hG) c.net (dirD d) c.γ c.γk).N = srvNet ρ.rd.raft.raft ∧
      (memberNet (hG := hG) c.net (dirD d) c.γ c.γk).dir = dirD d := ⟨by rw [hγ]; rfl, rfl⟩
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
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
  -- `NewServer` by `specCaseComp` at `compK n` and the first start's contexts `cs` (the frame `R := emp`), at raft's names
  -- `ρ.rd.raft.raft`, as `member_crash_boot`'s use of `hNSC` (the configuration explicit, then `generalize`)
  have wpNS2 := hSCF ⟨fl, lctx, nh, gs, th, cr⟩ N.c n cs (memberCfg
        { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
          Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
          Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
          Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
          CatchUp' := (configOf d m cl).CatchUp', CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
          CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
          InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery', Auth' := false } lg cluster pu cu
        (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      ρ.rd.raft.raft (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
      (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) .none γl γa iprop(emp) hmode
  generalize hcfgv : memberCfg
          { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
            Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
            Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
            Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
            CatchUp' := (configOf d m cl).CatchUp', CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
            CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
            InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag', Quota' := (configOf d m cl).Quota', StopAfter' := (configOf d m cl).StopAfter', Discovery' := (configOf d m cl).Discovery', Auth' := false } lg cluster pu cu
          (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
  iapply (wpNS2 Φe) $$ [Htok Hdir Hids Hkv Hlh Hls Hγa]
  · subst hcfgv
    isplitr
    · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.disk)
      isplitr
      · iexact Pesrv
      iexact Hcci
    isplitr
    · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ ρ.rd.raft.raft
        (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
        (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
        ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
        (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
        (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
        v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hnm.1 (memberClOk.lt Hcok)).1
          (etcdstart.memberLtOk_of_kvCongr hnm.1 (memberClOk.lt Hcok)).2)
        ((bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1)
        rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
        (v3compactor.bootCfg_off _ _ _ Hret)
        (memberCfg_tokenOk _ _ _ _ _ _)
        (lease.bootCfg_of_run hslg)
        hraft' hrule hbootl
        (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm)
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
    · -- `bootstrap`'s first-start branch (`compK`'s `boot` at `.fresh cs`), from `bootFirstK.law`
      simp only [compK]
      iapply (hBtF ⟨fl, lctx, nh, gs, th, cr⟩)
      iexact Pesrv
    isplitl [Htok]
    · iexact Htok
    isplitl [Hdir]
    · -- the stores' first-start custody (`compK`'s `dir` at `.fresh cs`), whole
      iexact Hdir
    isplitr
    · iexact Hsrl
    isplitl [Hids]
    · iexact Hids
    isplitl [Hkv]
    · iunfold MemberDir.kvMember
      iframe Hkv
      ipureintro; exact hkvp
    isplitl [Hlh Hls]
    · iapply (lease.lessorFresh_intro γl)
      isplitl [Hlh]
      · iexact Hlh
      iexact Hls
    isplitl [Hγa]
    · iexact Hγa
    isplitr
    · iapply (rafthttp.memberNet_intro (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) _ _ (memberIdD d i) (dirD d)
        Hγn0.1 Hγn0.2 Hdok hvs)
      isplitr
      · iexact Hnet
      iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
      isplitr
      · iexact Hpaf
      iexact Hnp
    iempintro
  subst hcfgv
  -- (#99 walx, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` answered `rb` (`specCaseCompE`); then `NewServer`
  iintro %rb Hwp
  iapply HΦe
  iintro %Φ' HΦ'
  iapply wp_wand $$ Hwp
  iintro %v ⟨%srv, %err, %hv, Hres⟩
  subst hv
  -- the post (as the image arm's): the error arm as is; on success, `isServerBuiltC` and the
  -- stop's slot into `memberBuiltLK true`; `K.run` (the WAL handle shot) dropped
  icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk', %τ,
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
  icases Hlrun with ⟨⟨%recs, %ls, %mt, -, #Hli⟩, -⟩
  ihave #Hprt : srvPeerRt srv $$ []
  · iapply lease.srvInvAt_peerRt $$ Hli
  ihave Hlr : srvLeaseRd srv E .none $$ []
  · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
  iunfold MemberDir.srvBuiltS at Hbuilt
  icases CorruptionCheck.srvBuiltRC_storage (by rw [hkvp.2.1]; rfl) $$ Hbuilt with ⟨Hbuilt, #Hai, #Hsi⟩
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  -- (#99 walx, 2026-12-19) the corruption checks' resources, from the post's raw materials and the stop's keep
  -- (`srvCorruptRes_initCheckOpt`): the running monitors' for the row, and the initial check at a restart
  have hmemOf : v3rpc.memberOf ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv ρ.rd := by
    refine ⟨?_, hnm.1.2.1, hnm.1.2.2.1, hnm.1.2.2.2.1⟩
    rw [hraft', hγ]
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv
      ρ.rd $$ []
  · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
    -- (#99 boot9) at the start's names (`memberClD`'s raft names and the view's KV names are `c`'s)
    rw [show (memberClD c d boot).γ = c.γ from rfl, show (c.view false).kv = c.γk from rfl]
    iapply (CorruptionCheck.srvCheckFacts_of_dir (memberNet (hG := hG) c.net (dirD d) c.γ c.γk)
        (CorruptionCheck.hkvProtoLen_net _) srv E (dirD d) _ _ ρ.rd
        (etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs _ (dirD d) rfl Hdok)
    iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
    isplitr
    · iexact Hpaf
    iexact Hnp
  icases CorruptionCheck.srvCorruptRes_initCheckOpt (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv ρ.rd hmemOf
      (srvStop.keep_borrow (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _)
      $$ [HCR] Hkeep with ⟨Hcres, Hkeep, Hinit⟩
  · iframe Hcf HCR
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; rfl
  isplitl [Htok]
  · iexact Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨⟨hnm.1, hmemOf⟩, trivial⟩
  -- (#99 walx) `Exist`'s answer: `false`, the row as is; `true`, the initial check, the row given back
  iapply (CorruptionCheck.initCheck_post rb srv _ _)
  isplitl [Hkeep]
  · iexact Hkeep
  isplitl [Hinit]
  · iexact Hinit
  iintro Hkeep
  ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
        (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) γk') (srvTrStopK γk'))
      γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv A') (2 ^ 48 - 1)
      (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
  · iunfold isServerBuiltC
    isplitl [Hbuilt]
    · iExactEq Hbuilt; rfl
    iapply (srvStop.slot_intro srv _ E γrn γk' _ rfl) $$ Hkeep
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
      rfl rfl (by exact Hct) rfl hLv)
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
    (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i)
      (srvTrKey (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) γk') (srvTrStopK γk')), at₀, (W64 0),
    MemberDir.startKV ρ.rd.kv A', γa, k0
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
    (hSWA : compSWAlloc.law C id srvK SW) :
    memBootFK.law C cfg id (compPK cl walA id dd rows Bt BtF srvK SW SW') := by
  intro L N n ρ r w d hdd hnm hraft hau hpend
  -- (the kernel note above) the generation split into its fields before the update
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  iintro Htie Hrows Hnb Hnv Hreg Hwf Hdc Hub Hhq Hrl Hlc
  -- (S0 reshape R4) the vacancy armed: its crash token to the slot, the armed vacancy to the custody's dir
  imod (nodeVacant_arm (GF := etcdDistGF) C.γ.cl id (⊤ \ ↑memberRobustN)) $$ Hnv with ⟨%x, Hnv, Hct⟩
  imod (hSWA ⟨fl, lc, nh, gs, th, cr⟩ N n x) $$ Hct Hub Hhq Hrl Hlc with ⟨%γs, Hk, Ht, Hsw⟩
  imodintro
  iexists γs
  simp only [compPK, compK]
  rw [hraft]
  iframe Hk Ht
  iframe Hrows Hnb Hsw
  isplitl [Hnv]
  · iexists x; iexact Hnv
  isplitl [Hreg]
  · unfold memStorRegAuth
    iexact Hreg
  isplitl [Hwf]
  · iexists w
    iexact Hwf
  iexists d
  iframe Hdc Htie
  ipureintro; exact hpend

/-- **M5: `I_comp`'s laws at `P := compPK`** (item 3 of the 12-09 handoff): `I_comp_laws` at the member's parameters
with the custody `compK`, at member `i`'s id and data directory. The three laws on `P` that the glues discharge are no
longer hypotheses: `newServerR.law` (`newServerR_of_specCaseComp`, from `hSC`, `hBt`), `newServerF.law`
(`newServerF_of_specCaseComp`, from `hSCF`, `hBtF`) and `memBootFK.law` (`memBootFK_compPK`, from `hSWA`). The
deployment's facts the glues need are theorem A's own, as `I_slot_laws` takes them: `Hd`, `Hcls` (whose first
conjunct is `I_comp_laws`' `Hauth`), `Henv` (A's `Hp`), `Hfips`, `hb` (`I_comp_laws`' `Hrb`); `memberClOk`, raft's
boot names and `BootFacts` from `hok`. The other laws stay hypotheses, now at `compPK` (owners in `SCAFFOLD.md`). -/
theorem I_comp_lawsPK (Wc : WalA etcdDistGF → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs → IProp etcdDistGF)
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
    (hW : walBootR.law (compRP Wc Dc))
    (hD : dataBootR.law (compRP Wc Dc)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.crashed w))
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.fresh cs))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L))
    (hSWA : compSWAlloc.law (memberClD c d boot) (memberIdD d i) srvK SW)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hR : ∀ L : GooseLocalGS etcdDistGF, rnDurK_crash.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hWA : compWalA_crash.law
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWAF : compWalA_first.law (memberCfgD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hm : compBootMarshal.law (memberClD c d boot))
    -- (#92 item 4, E's OK #84 7576504844) `I_comp_laws`' two hypotheses for the first start's boot: `cl`'s pre-birth
    -- class (M5 instantiates `cl.C.preCreate := bkPreImage`) and mvcc's names law (linked: `mvccApi_names_nonempty_law_holds`)
    (hPC : compPreCreate.law (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    (hnn : mvcc.api.names_nonempty.law)
    -- (T6 premise, coordinator-E #84 7583160309) the data rows before `newRaftNode` (owner M5)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
    -- (S0 lazy tie, coordinator-E #84 7587415329) raft's boot law, crash form (owner d4 law3 lead: `raftBootFixC_law`)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    -- (finding 9 (a), coordinator-E #84 7584437000) a not-born member's crash after `newRaftNode` (owner F12 lead, M5)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW')) :
    MemberDiskI.Laws
      (I_compD c d boot i (compPK cl walA (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW'))
      c d boot i (wt := true) :=
  I_comp_laws Wc Dc c d boot i _ hW hD hM
    (newServerR_of_specCaseComp (compRP Wc Dc) c d boot i cl walA rows Bt BtF srvK SW SW' hok.1 hok.2.1 Hd Hcls
      hok.2.2 Henv Hfips hb hSC hBt hCK)
    (newServerF_of_specCaseComp c d boot i cl walA rows Bt BtF srvK SW SW' hok.1 hok.2.1 Hd Hcls hok.2.2 Henv Hfips
      hb hSCF hBtF hCK)
    hS hKB hR hSB hPR hWA hok Hd Hcls.1 hb hWAF hm
    (memBootFK_compPK (memberClD c d boot) (memberCfgD d i) (memberIdD d i) cl walA (memberCfgD d i).DataDir' rows
      Bt BtF srvK SW SW' hSWA) hPC hnn hKP hBF hCL

end nsK

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
