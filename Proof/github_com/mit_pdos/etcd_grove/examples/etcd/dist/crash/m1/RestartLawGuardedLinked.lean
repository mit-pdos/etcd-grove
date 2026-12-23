module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCoreGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartImagePreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRestartPublishLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStartBuiltLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshStartBuiltLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

/-- Present the global image update using the local WP's invariant instance. -/
private theorem imageUpdateAt (L : GooseLocalGS etcdDistGF) {P Q : IProp etcdDistGF}
    (h : letI : InvGS_gen .hasLC etcdDistGF := G.gooseInvGS; P ⊢ |={⊤}=> Q) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    P ⊢ |={⊤}=> Q := h

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- The facade forgets the disk state when it hands a server to Start.
Keep the full constructor row and let Start dispatch on the witness. -/
def builtPinned (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (srv : Loc)
    (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF) (lg : Loc) (γn : NetNames etcdDistGF)
    (idm : w64) (lm : lease.Mode) (γl : GName) : IProp etcdDistGF :=
  iprop(builtRFFreshPinned L c d bl i π a srv ρ E₀ lg γn idm lm γl ∨
    builtRFRestartPinned L c d bl i π a srv ρ E₀ lg γn idm lm γl)

def memberGuarded (π : NetProtoGS) (a : Inputs) : ImgR etcdDistGF :=
  { member c d bl i (pinInputs a) with BuiltR := builtPinned c d bl i π a }

theorem memberGuarded_built (π : NetProtoGS) (a : Inputs) :
    (memberGuarded c d bl i π a).BuiltR = builtPinned c d bl i π a := rfl

variable [π : NetProtoGS]

/-- The Snapshot service needs the defragmentation reader and the pool
for the backend opened by this generation of the member. -/
def backupAt (c : ClusterNames) (L : GooseLocalGS etcdDistGF)
    (s : Loc) (E : apply.AEnv etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcd_dist.server.srvLiveDf s E ∗ backend.SnapshotPipe.snapshotReady c.γ E)

/-- Law (6) for both constructors at the same member. -/
theorem start_guarded (a : Inputs) (lm : lease.Mode)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`Start` with the pool takes `CompactHashCheck`'s spec)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) (enabled : Bool := false)
    (pub : Bool := decide (lm ≠ .none)) (backup : Bool := false) :
    Robust.MemberDiskI.start.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i d.cfg.auth lm
      (df := if enabled then some (if backup then backupAt c else etcd_dist.server.liveDfAt) else none) (pub := pub) (wt := false) := by
  intro L γm ds lg _ _ _ hrb high
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hmode : (if enabled then some (if backup then backupAt c else etcd_dist.server.liveDfAt) else none).map (fun f => f L) =
      (if enabled && backup then some (fun s E =>
        iprop(etcd_dist.server.srvLiveDf s E ∗ backend.SnapshotPipe.snapshotReady c.γ E))
       else if enabled then some etcd_dist.server.srvLiveDf else none) := by
    cases enabled <;> cases backup <;> rfl
  rw [hmode]
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Hpkg, ⟨Hb, #Hhigh, #Hcap⟩, Htok⟩ HΦ
  simp only [Robust.MemberDiskI.built, ImgR.IB, builtI, memberGuarded_built]
  iunfold builtPinned at Hb
  icases Hb with (Hb | Hb)
  · iapply (startB_builtRFFreshPinned L c d bl i π a lg (memberNet c.net (dirD d) c.γ c.γk)
      (memberIdD d i) lm ((hCK L).2) hrb high enabled pub (enabled && backup) srv ρ E₀ γl) $$ [Hb Htok] HΦ
    iframe Hpkg Htok; isplitl [Hb]
    · iexact Hb
    iframe Hhigh Hcap
  have hStart := (startB_builtRFRestartPinned L c d bl i π a lg (memberNet c.net (dirD d) c.γ c.γk)
    (memberIdD d i) lm ((hCK L).2) hrb high enabled pub (enabled && backup) srv ρ E₀ γl)
  iapply hStart $$ [Hb Htok] HΦ
  iframe Hpkg Htok; isplitl [Hb]
  · iexact Hb
  iframe Hhigh Hcap

/-- The cluster allocation fixes the abstract retention. A fresh member and a
restarted member agree with that cluster through the same KV names relation. -/
theorem bootCfg_of_kvCongr {d : Deployment} {k k' : KVNames} (hd : d.WellFormed)
    (hcret : k'.cret = cretOf d) (hcg : kvCongr k k') :
    v3compactor.bootCfg (if d.cfg.retention = W64 0 then go!"" else d.cfg.compactorMode)
      d.cfg.retention k.cret := by
  by_cases h : d.cfg.retention = W64 0
  · exact v3compactor.bootCfg_off _ _ _ h
  rw [ite_eq_right h, hcg.2.2.2.2.2.2.2.1, hcret]
  exact cretOf_bootCfg hd

/-- Law (4) on disk images. The fresh constructor supplies the other case. -/
theorem newServer_law_imageGuarded_lx (a : Inputs)
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (withRaft : Bool := false)
    (hFresh : newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft := by
  let KS := seams G π bl c d i
  have hImgSelRt : imgRestartPreH.law (memberGuarded c d bl i π a) KS c d i
      (fun γA ρw L γw γd γf => memberRestartSeam c d bl i π a L γw γd γf γA ρw)
      (memberRestartInst c d bl i) lm :=
    restart_linkedPreH_lx c d bl i a Hd hSO hlx hprefix hb Henv.disk.2
  have hCfg : cfgOk.law (memberGuarded c d bl i π a) d i :=
    facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
      (extra c d bl i (pinInputs a))
  have hnn : mvcc.api.names_nonempty.law := mvcc.api.mvccApi_names_nonempty_law_holds
  intro L γm ds cv lg hL h3
  cases ds with
  | fresh => exact hFresh L γm cv lg hL h3
  | image x =>
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg Hdf #Hcf
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI]
  iintro Hcode
  ihave ⟨Hcode, Hsp⟩ := spenderRun_split _ ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))
    lm hklg $$ Hcode
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, -, #Hnbg⟩
  simp only [memberClD, memberClOf]
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidnz : memberIdD d i ≠ W64 0 := by
    intro he
    apply Hd.idsNodup.2
    rw [← he, memberIdD, ids_getD d i m hm]
    exact List.mem_of_getElem? (ids_getElem? d i m hm)
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  generalize hcl' : cv.Cluster' = cl at Hcv
  subst Hcv
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  have hCfgOk := hCfg m cl lg cluster pu cu
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) hm
  rw [← Hcfgeq] at hCfgOk
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- (#99 walx, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` before `NewServer` (`server.go` `MainLogger`): the
  -- image's WAL keep, code's handle (`R.CodeW`), read by `restart_wal_exist` (the same step `bootstrap.go:77` makes,
  -- `walR.Exist.spec`), answers `true` and is given back; then the old `NewServer` proof
  simp only [codeImg]
  icases Hcode with ⟨%γw0, %γd0, %γf0, HW0, HD0, HR0, Hrc0⟩
  wp_apply (restart_wal_exist c d bl i (pinInputs a) ⟨fl, lctx, nh, gs, th, cr⟩ _ hCfgOk γw0 γf0) $$ [HW0]
    as %rb ⟨%hrb, HW0⟩
  · iExactEq HW0; rfl
  subst hrb
  iapply HΦe
  iintro %Φ' HΦ'
  ihave Hcode : codeImg (memberGuarded c d bl i π a) ⟨fl, lctx, nh, gs, th, cr⟩ (.image x) $$ [HW0 HD0 HR0 Hrc0]
  · simp only [codeImg]
    iexists γw0, γd0, γf0
    iframe HD0 HR0 Hrc0
    iExactEq HW0; rfl
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨Hidr, HU⟩ := (BootGoD.of_wf Hd).go (gmOf m) (memberIdD d i)
    (by rw [hidm']; exact gms_zip_mem d i m hm)
  obtain ⟨-, hps, -, -, hid, -⟩ := HU _ Hurls
  have hwcfg : restartWalkCfg c.γ (memberIdD d i)
      (memberCfg (configOf d m cl) lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
    refine ⟨?_, hid.symm, ?_, bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl, rfl, rfl, hwd, ?_⟩
    · exact hvs.trans hps.symm
    · have hId : memberIdD d i = bootGo.id
          (memberCfg (configOf d m cl) lg cluster pu cu
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
          ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := hid.symm
      unfold bootGo.idRaftOk
      rw [← hId]
      exact Hidr
    · have hn : m.name.length ≤ 200 := Hd.members.2.2.2.2 m (List.mem_of_getElem? hm)
      change (go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd").length < 2 ^ 60
      simp only [List.length_append]
      have h1 : (go!"/tmp/etcd-grove-data/").length = 21 := by decide
      have h2 : (go!".etcd").length = 5 := by decide
      omega
  ihave #HpkgR : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  have hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
    have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
      rw [ids_getD d i m hm]
      exact List.mem_of_getElem? (ids_getElem? d i m hm)
    obtain ⟨-, hok, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
    exact hok _ (by unfold idPfxsOf; exact List.mem_map_of_mem hidmem)
  imod (imageUpdateAt ⟨fl, lctx, nh, gs, th, cr⟩
      (hImgSelRt ⟨fl, lctx, nh, gs, th, cr⟩ x _ _ ⊤ rfl h3
        CoPset.subseteq_top CoPset.subseteq_top hpok hCfgOk hwcfg))
    $$ [$HpkgR $Hcf $Hcode] with ⟨%γw, %γd, %γf, %r, %ρo, %Rf, %Hρo, #Hrf, Hrauth, #Hboot, HRf, HPb, Hfacts⟩
  obtain ⟨hcgo, hgeno, hhisto, hok, hbind, hcbl, hhnl, hmem⟩ := Hρo
  imod (Robust.lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  imod (etcdstart.memberRestartFacts_alloc_hist hnn { c.γ with reg := r } ρo (memberIdD d i) (au := d.cfg.auth) (lm := lm)) $$ Hrf
    with ⟨%ρ, %E₀, %Φs, %Hρr, Hrb⟩
  obtain ⟨Hrn, -, hhistR⟩ := Hρr
  have hhist := hhistR.trans hhisto
  iunfold etcdstart.memberRestartBoot at Hrb
  icases Hrb with ⟨%Hρ, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hsh, Hwt, Hkvs, Hcok',
    Hrev, Hrdn, Hlw, #Hkvρ⟩
  obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hrun, hau', -⟩ := Hρ
  have hcg : kvCongr ρ.rd.kv c.γk := kvCongr_trans (kvCongr_symmR Hrn.2.1) hcgo
  imod server.kvInv_startLog ρ.rd.raft ρ.rd.kv $$ Hkvρ with %hrlog
  have hlmρ : ρ.rd.kv.lm = lm := hcg.2.2.2.2.2.2.2.2.1.trans hklg
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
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
  have hblen : bl.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries bl 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hcmp := bootCfg_of_kvCongr Hd hcret hcg
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have hvsγ : ({ c.γ with reg := r } : SrvRaft).vs = distPs d := hvs
  have hbootLease : lease.bootCfg (GF := etcdDistGF) ρ.rd.kv.lm lm ρ.rd.kv.au := by
    exact leaseBootCfg_at_lx (GF := etcdDistGF) Hd hlx hlmρ hau' h3
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpao : peerAddrsOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) $$ []
  · iapply peerAddrsOk_of_facts c.net c.γ c.γk d
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave Hγa' : srvAuthNamesFresh γa $$ [Hγa]
  · iapply (MemberDir.namesFresh_true_iff_srv γa).1; iexact Hγa
  ihave #Hro : bootCfgRO (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iunfold bootCfgRO
    isplitr
    · iExactEq Hpu; rfl
    isplitr
    · iExactEq Hcu; rfl
    isplitr
    · iExactEq Hclm; rfl
    isplitr
    · iExactEq Hsls'; rfl
    ipureintro; exact fun _ => etcd_dist.advOk_iuOf Hd m (List.mem_of_getElem? hm)
  ihave Hspn := spenderRun_open (γ := c.γ) ρ (memberIdD d i) (memberDataNU c d bl i).γr r hcg hraft $$ [Hsp]
  · iExactEq Hsp; rfl
  letI : MemStorReg etcdDistGF := ⟨r⟩
  iapply (coreGuarded ⟨fl, lctx, nh, gs, th, cr⟩
      (memberCfg (configOf d m cl) lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := r } (memberIdD d i)
      ρ ρo E₀ (2 ^ 48 - 1) Φs (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) lm γl γa Rf
      (KS ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
      (fun γA ρw => memberRestartSeam c d bl i π a ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf γA ρw)
      (fun γA ρw p key => memberPinSeamFor c d bl i π a ⟨fl, lctx, nh, gs, th, cr⟩
        γw γd γf (some ρw) γA p (some key))
      (memberDataNU c d bl i).γr
      (bootDf ⟨fl, lctx, nh, gs, th, cr⟩ γf (memberDataNU c d bl i).dd)
      (pinSlot ⟨fl, lctx, nh, gs, th, cr⟩ c d bl i γd γf)
      (memberRestart_publishMode c d bl i π a ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf _ hCfgOk.1)
      (memberRestart_spender_at c d bl i π a ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf ρ.rd.raft ρ.rd.kv (memberIdD d i))
      (fun _ _ _ _ => ⟨rfl, rfl⟩) (floorNz_persistent γf)
      (memberRestart_floorNz c d bl i π a ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
      hidnz hraft Hrn (by show c.γ.rule = _; exact Hγb.2) Hnsn hc0' hch'
      hlog'
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default Hcmp hNx Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx hΦs ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name (Hnlen m (List.mem_of_getElem? hm))) (raftNode.bootCfg_of _ rfl)
      (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      hbootLease
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) rfl hwd HwbN hbind hcbl hhnl
      (lawSeam c d bl i π ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf r))
    $$ [Hγa' Hspn Hlh Hls Htok HRf HPb Hrauth Hfacts Hsh Hwt Hkvs Hcok' Hrev Hrdn Hlw]
  · iframe Hγa' Hspn Htok Hro HRf HPb Hrauth Hfacts Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint Hrdctx Hsh Hwt Hkvs Hcok' Hrev
      Hrdn Hlw Hkvρ Hnet Hpao Hcci
    isplitl [Hlh Hls]
    · ihave Hlsl : iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
          lease.lessorSlot (Gg := hG.goose_globalGS) γl) $$ [Hlh Hls]
      · iframe Hlh Hls
      iExactEq Hlsl; rfl
    isplitr
    · iPkgInit
    isplitr
    · iExactEq Hfg; rfl
    isplitr
    · iExactEq Hflc; rfl
    isplitr
    · iExactEq Hboot; rfl
    isplitr
    · iExactEq Hzlg; rfl
    isplitr
    · ipureintro; exact HEnvOff
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; exact Henv.underQuota
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  iintro !> %srv %err ⟨-, Hres⟩
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %gBoot, %tag, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h,
    %k0, %γil, %ρw, %p, %key, %HE, #Hil, #Hseal, #HcatR, HQo, HQs, Hstk, Hwb, #Hlive, #HreadySnap, Hbg, Hserve, Hsv, Hmon, Hraw, Hrc, Hnm, Htokp, Hslots, #Hli, Htag, Hcca, #Hauth, #HtokReg, #Hroot, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  -- (#99 walx, 2026-12-19) the corruption checks' resources, from the post's raw materials and serving stock
  -- (`srvCorruptRes_initCheck`): the running monitors' for the row, and the initial check, which borrows a store
  -- token from the stock and gives it back before the row is built
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd := by
    refine ⟨?_, hcg.2.1, hcg.2.2.1, hcg.2.2.2.1⟩
    rw [hraft]
  ihave #Hprt : srvPeerRt srv $$ []
  · icases Hli with ⟨%recs, %ls, %mt, -, #Hinv⟩
    iapply lease.srvInvAt_peerRt $$ Hinv
  icases CorruptionCheck.srvBuiltRCL_storage (by rw [hch']; rfl) $$ Hbg with ⟨Hbg, #Hai, #Hsi⟩
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
    iapply (CorruptionCheck.srvCheckFacts_of_dir (memberNet (hG := hG) c.net (dirD d) c.γ c.γk)
        (CorruptionCheck.hkvProtoLen_net _) srv E (dirD d) _ _ ρ.rd
        (etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs _ (dirD d) rfl Hdok)
    iexact Hpao
  icases CorruptionCheck.srvCorruptRes_initCheck (hCK ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf (1 : Qp).half.half $$ [Hraw Hstk] with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw Hstk
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro
    refine ⟨⟨Robust.serveCongrAt.of_reg c d.cfg.auth withRaft ρ ?_ (by rw [hraft]), hmemOf⟩, trivial⟩
    exact server.kvServeCongr.of_hist d.cfg.auth ρ (c.view d.cfg.auth) hcg hhist
      (by rw [hraft]; rfl) (hcg.2.2.2.2.2.2.1.symm.trans hrlog) (by rw [hraft, hc0']; exact Int.le_refl _)
      (by rw [hraft]; rfl)
  -- (#99) the initial check's checker at a restart (`rb = true`), with the row given back (`srvInitCheckOk srv ROW`):
  -- from `NewServer`'s post once the restart's spec posts `srvCorruptRaw` (WIP marker, never lands)
  iright
  iapply Hic
  iintro Hstk
  simp only [Robust.MemberDiskI.built, builtI, memberGuarded_built]
  iunfold builtPinned
  iright
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res_pooled srv E ρ.rd
      (memberCfg (configOf d m cl) lg cluster pu cu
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
  iunfold builtRFRestartPinned
  iexists γw, γd, γf, (memberCfg (configOf d m cl) lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)),
    γa, gBoot, tag, γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D', i0, h, k0, γil, ρw, p, key
  isplitr
  · ipureintro
    refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, ?_, ⟨trivial, hau'⟩⟩
    rw [HE.2.2.2.2.1]
    exact hmem srv ρ.rd γrn.commit0 (by rw [hraft])
  iframe Hil Hauth HtokReg Hroot HmonR
  have hraftR : ρ.rd.raft.raft = { c.γ with reg := r } := by rw [hraft]
  iframe Hwb Hlive Hserve Hsv Hrc Hnm Htokp Hslots Hli Htag Hcca
  isplitl [HQo]
  · iExactEq HQo; rfl
  isplitl [HQs]
  · iExactEq HQs; rfl
  isplitr; · iExactEq HreadySnap; rfl
  isplitl [Hbg]
  · rw [hraftR]
    iExactEq Hbg; rfl
  isplitl [Hlgm]
  · iunfold srvMonitorCfg
    iframe Hmc Hmd Hmf Hlgm Hmw
  iExactEq Hkeep; rfl

/-- `newServer_law_imageGuarded_lx` at the deployment's own lease mode. -/
theorem newServer_law_imageGuarded (a : Inputs)
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlm : lmOf d = lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hFresh : newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth :=
  newServer_law_imageGuarded_lx c d bl i a Hd hcret hb Henv (Or.inr hlm) hprefix hSO hCK (hFresh := hFresh)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
