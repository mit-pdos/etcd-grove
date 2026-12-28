module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberStop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublishModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapSelectedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStartLiveLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ExpiryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPublicStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryEntryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartStartBridgeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.StartImageRow

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR

open mvcc.api (mvccLeases)
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
variable (L : GooseLocalGS etcdDistGF)

open Perennial.EtcdGrove.Robust
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The member built by a successful restart. The same pin selects the
snapshot ticket and backend, and the same boot name selects the CI and
the run seed. The caller keeps its thread token separately. -/
def builtRFRestartPinned (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (π : NetProtoGS) (a : Inputs) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF)
    (lg : Loc) (γn : NetNames etcdDistGF) (idm : w64) (lm : lease.Mode) (γl : GName) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let K := memberRestartPinnedSeam cn dep bl i π a L
  let IrB : Option Nat → backend.BNames → IProp etcdDistGF := fun _ _ => iprop(True)
  let QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF := fun _ _ _ => iprop(True)
  iprop(∃ (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γa : auth.AuthNames) (gBoot : GName) (tag : Option Nat) (γA : ApplyNames)
      (ci : Loc) (TM : MetaCI → IProp etcdDistGF) (E : apply.AEnv etcdDistGF)
      (γrn : RNNames etcdDistGF) (b : GoInterface) (γk : GName) (τ : SrvTr etcdDistGF) (at₀ : w64)
      (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH etcdDistGF) (k0 : Nat)
      (γil ρw p key : GName),
    ⌜startCfgOk cfg ∧ cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧
      mvcc.api.mvccLeases E.γ = γl ∧ γrn.wal.h = h ∧
      (K γw γd γf γA ρw p).Mem srv ρ.rd γrn.id γrn.commit0 ∧ crApplyNames ρ.rd ∧ ρ.kv.au = dep.cfg.auth ∧
      -- (#102 item 6, 2026-12-24) the WAL directory is the data directory's, for a stop request (`srvDataDir`)
      cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    dghostVar γil DFrac.discard true ∗
    (K γw γd γf γA ρw p).Qo γrn ∗ (K γw γd γf γA ρw p).Qs i0 h ∗
    srvWatchBuilt srv E ∗ etcd_dist.server.srvLiveDf srv E ∗
    backend.SnapshotPipe.snapshotReady cn.γ E ∗
    srvBuiltRCLRt (some (memberPinModeFor cn dep bl i π a L γw γd γf (some ρw) γA p srv γrn.commit0 key
      (pinSlot L cn dep bl i γd γf key))) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true)
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLK γrn (srvRAddr srv))
      (crLink ρ.rd ρ.lw ρ.rd.raft.raft.boot.length γil)
      (savedWriterPr.P ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
      (crRestartTMt ρ.lw IrB QB ρ.rd.raft.raft.cl tag)
      (hookWithNames γA (crHookAt srvCITriple (1 : Qp).half.half)) (ciSavedAt gBoot ρ.rd.raft.raft.cl)
      (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (restartBootSeed gBoot)
        ρ.rd.raft.raft.cl γA γrn)
      crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
      (crRestartTMht ρ.lw IrB QB ρ.rd.raft.raft.cl tag) ∗
    srvServeBuilt srv E cfg ∗
    srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗
    -- (#99 walx, 2026-12-19) the monitors' run configuration with the pool (`Start` builds the gRPC run pool from
    -- the serving stock inside it; until then `srvServeStock srv E` beside `srvMonitorsOff srv`)
    srvMonitorsRun srv E ρ.rd true ∗
    srvReadyCloser srv E ∗
    srvNetMember γn srv idm τ ∗ srvTrTok γn τ ∗
    srvServeSlots γn τ ∗
    (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
      ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
        ls.length = recs.length⌝ ∗
      lease.srvInvAt srv E lm (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
    □ (⌜lm = .revocable⌝ -∗ etcd_dist.server.memberTag E ρ.rd) ∗
    srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
    □ srvAuthStoreOn srv E.authMode E.RD ∗ tokRegistry ρ.rd.raft γa.tok ∗
    srvRootAuth srv γa ∗
    srvStop.keepL srv cfg E γrn γk (K γw γd γf γA ρw p).RD)

/-- Public Start consumes the constructor row at the restored tag and
returns the serving member and stop right in keep mode. -/
theorem startB_builtRFRestartPinned (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (π : NetProtoGS) (a : Inputs) (lg : Loc) (γn : NetNames etcdDistGF) (idm : w64) (lm : lease.Mode)
    -- (#99 walx, 2026-12-19) `CompactHashCheck`'s spec: `Start` with the pool runs `monitorCompactHash`'s checks
    (hCHC : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF))
    (Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48) (high : List EntryModel) (enabled : Bool)
    (pub : Bool) (backup : Bool)
    -- (2026-12-24, 12-27) at any `stop`: whether the started member keeps its stop right
    (stop : Bool := false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    etcd_dist.server.MainLogger.startBAt dep.cfg.auth (fun srv ρ E₀ γl =>
      iprop(builtRFRestartPinned L cn dep bl i π a srv ρ E₀ lg γn idm lm γl ∗
        monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap dep.cfg.auth ρ.kv))
      true lg γn idm lm high (df := if backup then some (fun s E =>
        iprop(etcd_dist.server.srvLiveDf s E ∗ backend.SnapshotPipe.snapshotReady cn.γ E))
        else if enabled then some etcd_dist.server.srvLiveDf else none)
      -- (#102 item 6, 2026-12-22) the stop right at exactly `srvStopReq`, what `HardStop` sends
      (pub := pub) (wt := false) (stop := stop) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, ⟨Hb, #Hhigh, #Hcap⟩, Htok⟩ HΦ
  iunfold builtRFRestartPinned at Hb
  icases Hb with ⟨%γw0, %γd, %γf, %cfg, %γa, %gBoot, %tag, %γA, %ci, %TM, %E, %γrn, %b,
    %γk, %τ, %at₀, %A', %D', %i0, %h, %k0, %γil, %ρw, %p, %key, %HE, -, -, -, #Hwb, #Hdf, #Hbackup, Hsb,
    Hserve, Hsv, Hmc, HmonR, Hrc, #Hnm, Htr, Hslots, Hlease, #Htag, #Hcca, #Hauth, #HtokReg, #Hroot, Hkeep⟩
  obtain ⟨⟨hct, hcw, hmto, hcca, -⟩, hcl, hagree, hγa, hγl, -, hMem, hstage⟩ := HE
  have hau := hstage.2.1
  let K := memberRestartPinnedSeam cn dep bl i π a L γw0 γd γf γA ρw p
  let slot := pinSlot L cn dep bl i γd γf key
  let Mpin := memberPinModeFor cn dep bl i π a L γw0 γd γf (some ρw) γA p srv γrn.commit0 key slot
  let IrB : Option Nat → backend.BNames → IProp etcdDistGF := fun _ _ => iprop(True)
  let QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF := fun _ _ _ => iprop(True)
  let Er := srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  iunfold srvMonitorCfg at Hmc
  icases Hmc with ⟨-, -, -, Hmres, -⟩
  -- the ready channel's receiver share (`memberBuiltLK_split`'s)
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv srv $$ Hrch with ⟨Hrch, #Hrr⟩
  have hslot : srvStop.keepL srv cfg E γrn γk K.RD ⊢ srvStop.slotL (some Mpin) srv E γrn Er :=
    srvStop.slot_introL Mpin srv cfg E γrn γk Er rfl rfl ⟨rfl, rfl, hMem⟩
  icases etcd_dist.server.keepL_dataDir srv cfg E γrn γk K.RD hstage.2.2 $$ Hkeep with ⟨#Hdir, Hkeep⟩
  ihave Hslot := hslot $$ Hkeep
  ihave Hsb : isServerBuiltCL (some Mpin) (.on γa) srv γA ci TM E ρ ρ.rd k0 Er
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
      (selCrLink γil ρ.rd k0 ρ.lw)
      (savedWriterPr.P ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
      (crRestartTMt ρ.lw IrB QB ρ.rd.raft.raft.cl tag)
      (hookWithNames γA (crHookAt srvCITriple (1 : Qp).half.half)) (ciSavedAt gBoot ρ.rd.raft.raft.cl)
      (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (restartBootSeed gBoot)
        ρ.rd.raft.raft.cl γA γrn)
      crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
      (crRestartTMht ρ.lw IrB QB ρ.rd.raft.raft.cl tag) $$ [Hsb Hslot]
  · iunfold isServerBuiltCL
    simp only [rnWalTokLM, Bool.cond_true, selCrLink_on γil ρ.rd k0 ρ.lw hstage.1]
    isplitl [Hsb]
    · iExactEq Hsb; rfl
    iexact Hslot
  icases isServerBuiltCL_startFactsF (some Mpin) (.on γa) srv γA ci TM E ρ ρ.rd (k0 := k0) Er
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
    (selCrLink γil ρ.rd k0 ρ.lw)
    (savedWriterPr.P ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) (some (1 : Qp).half.half)
    (crRestartTMt ρ.lw IrB QB ρ.rd.raft.raft.cl tag)
    (hookWithNames γA (crHookAt srvCITriple (1 : Qp).half.half)) (ciSavedAt gBoot ρ.rd.raft.raft.cl)
    (crRestartMSt gBoot ρ.rd ρ.lw γil ρ.rd.raft.raft.boot.length (restartBootSeed gBoot)
      ρ.rd.raft.raft.cl γA γrn)
    crRestartChan (crRestartRow p ρ.lw backend.backend.wp_Snapshot).be
    (crRestartTMht ρ.lw IrB QB ρ.rd.raft.raft.cl tag) $$ Hsb with ⟨Hsb, -, -, -, -, #Hkv, #Hcvo, -⟩
  -- (#99 walx) `Start` with the pool (`srvMonitorsRun srv E ρ.rd true`, the row's): no `srvRunPool_init` after
  have h' := wp_StartRestartPinnedLive L cn dep bl i π a γw0 γd γf p γil gBoot ρw γA srv γrn.commit0
    key slot ρ tag true (some high) true (fun _ => hCHC)
    (applyAll_snapRestartPinnedLive L cn dep bl i π a γw0 γd γf p γil gBoot ρw γA srv γrn.commit0 key
      backend.backend.wp_Snapshot ρ.lw IrB QB (fun _ => rfl) (fun _ => rfl))
    true (!stop) srv γA ci TM γa E ρ ρ.rd k0 Er γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1)
  simp only [readyCloserFrom, readyPrefix, Option.isNone_some, Bool.false_and] at h'
  iapply wp_fupd
  imod etcd_dist.server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hrl
  ihave #HreqHigh : srvReqLogLb ρ.raft high $$ []
  · iunfold srvReqLogLb; rw [← hrl]; iexact Hhigh
  ihave #HexReady := srvExpiryReady_linked srv E ρ γa dep.cfg.auth hγa hau $$ [$Psrv $Hroot $Hcap]
  wp_apply h' $$ [Hsb Htok Hlg1 Hlg2 Hsv HmonR Hmres Hrch Hrc]
    as ⟨%γw, #Hreq, #Hrd, Hlb0, Hgo, Hlg3, Hsr, -, Hright⟩
  · try iframe Psrv
    isplitr
    · ipureintro; exact ⟨hγa, Hrb48, by omega, trivial⟩
    iframe HexReady Hsb Htok Hlg1 Hlg2 Hsv HmonR Hmres HreqHigh
    iunfold srvReadyCloser
    iframe Hrch Hrc
  simp only [Bool.cond_true]
  icases Hlb0 with ⟨#Hlb, #Hready⟩
  icases srvStartReaders_onM srv E ρ.rd $$ Hsr with ⟨Hrslots, ⟨#Hpools, #Hrvb⟩, -⟩
  ihave Hlr : etcd_dist.server.memberLeaseAt srv E lm $$ [Hlease]
  · icases Hlease with ⟨%recs, %ls, %mt, -, Hinv⟩
    iapply etcd_dist.server.memberLeaseAt_of_snapshot $$ Hinv
  ihave Hlr : etcd_dist.server.memberLeaseReady srv E ρ.rd lm $$ [Hlr]
  · iunfold etcd_dist.server.memberLeaseReady
    split
    · rename_i hm
      iframe Hlr; iapply Htag $$ %hm
    · iexact Hlr
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · rw [← hcca]; iexact Hcca
  imodintro
  iapply HΦ
  isplitl [Hpools Hrvb Hcvo Hreq Hrd Hlb Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hnm Htr Hlr Hright Hdf Hcca']
  · iunfold etcd_dist.server.memberUpAt
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hγl, hmto⟩
    ihave #HrToken := etcd_dist.server.memberRegistry_intro E ρ.rd.raft γa hγa $$ HtokReg
    ihave #HrootAt := srvRootAuthAt_intro srv E.authMode γa hγa $$ Hroot
    ihave Hlogin : (bif dep.cfg.auth then iprop(srvAuthLb srv E ∗ srvAuthStoreOn srv E.authMode E.RD ∗ etcd_dist.server.memberRegistry E ρ.rd.raft ∗ srvRootAuthAt srv E.authMode ∗ srvReadyRecvAt srv (readyPublished E ρ high)) else
          bif pub then iprop(srvAuthLb srv E ∗ srvReadyRecvAt srv (readyPublished E ρ high)) else srvAuthLb srv E) $$ []
    · cases dep.cfg.auth
      · cases pub <;> simp only [Bool.cond_false, Bool.cond_true]
        · iexact Hlb
        · iframe Hlb Hready
      · simp only [Bool.cond_true]; iframe Hlb Hauth HrToken HrootAt Hready
    simp only [Bool.cond_false]
    iframe Hpools Hrvb Hcvo Hreq Hrd Hlogin Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hlr
    isplitl [Htr]
    · iunfold srvPeerCtl
      iexists τ
      iframe Hnm Htr
    isplitl [Hright]
    · ihave Hr := etcd_dist.server.memberStopRow_of srv ρ E idm (fun dd w => srvStopReqK false srv E ρ dd w) stop
        cfg.DataDir' γrn.wal.stop (fun dd => srvStopImgL srvStopLeft (some Mpin) ρ γrn dd) $$ [Hright]
      · iframe Hdir
        iExactEq Hright; rfl
      iExactEq Hr; rfl
    cases backup
    · cases enabled
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hcca'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hdf Hcca'
    · simp only [↓reduceIte]
      iframe Hdf Hbackup Hcca'
  isplitr
  · iframe Hrr
    iapply srvReadyBoot_intro srv ρ (readyPublished E ρ high) (readyPublished_boot E ρ high) $$ Hready
  iexists τ
  iframe Hnm Hslots

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
